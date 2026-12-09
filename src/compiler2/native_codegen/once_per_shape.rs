//! Each distinct function shape is compiled once.
//!
//! Cranelift keeps a function in two parts. The stencil is everything that
//! decides its machine code. The parameters are the names its outside
//! references stand for and the place its source begins. Two functions with
//! equal stencils compile to the same bytes, so the later one is defined from
//! the earlier one's bytes, with its relocations naming its own references.

use std::hash::BuildHasher;

use crate::fast_hash::HashMap;
use cranelift_codegen::control::ControlPlane;
use cranelift_codegen::ir::function::FunctionStencil;
use cranelift_codegen::ir::{self, Signature};
use cranelift_codegen::isa::TargetIsa;
use cranelift_codegen::{Context, MachReloc};
use cranelift_module::{
    DataDescription, DataId, FuncId, Linkage, Module, ModuleDeclarations, ModuleError, ModuleReloc, ModuleResult,
};

/// A module that compiles a function only when none of its shape has been
/// defined in it before. It is a `Module`, so every definition made through
/// it shares, whoever makes it.
pub(crate) struct OncePerShape<M> {
    module: M,
    by_hash: HashMap<u64, Vec<(FunctionStencil, ShapeCode)>>,
}

/// One shape's machine code. Its relocations name outside references by their
/// position in the function, so they fit every function of the shape.
struct ShapeCode {
    alignment: u64,
    bytes: Vec<u8>,
    relocs: Vec<MachReloc>,
}

/// How a function came by its machine code.
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub(crate) enum MachineCode {
    Compiled,
    Reused,
}

/// What defining one function produced.
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub(crate) struct Defined {
    pub(crate) machine_code: MachineCode,
    pub(crate) code_bytes: usize,
}

impl<M: Module> OncePerShape<M> {
    pub(crate) fn new(module: M) -> Self {
        Self {
            module,
            by_hash: HashMap::default(),
        }
    }

    /// Defines `id` as the function in `ctx` and says how.
    pub(crate) fn define(&mut self, id: FuncId, ctx: &mut Context) -> Result<Defined, Box<ModuleError>> {
        self.define_under(id, ctx, &mut ControlPlane::default())
    }

    fn define_under(
        &mut self,
        id: FuncId,
        ctx: &mut Context,
        ctrl_plane: &mut ControlPlane,
    ) -> Result<Defined, Box<ModuleError>> {
        let hash = self.by_hash.hasher().hash_one(&ctx.func.stencil);
        let same_hash = self.by_hash.entry(hash).or_default();
        if let Some((_, code)) = same_hash.iter().find(|(shape, _)| *shape == ctx.func.stencil) {
            return code.define(&mut self.module, id, &ctx.func);
        }
        let shape = ctx.func.stencil.clone();
        self.module.define_function_with_control_plane(id, ctx, ctrl_plane)?;
        let code = ShapeCode::of(ctx);
        let code_bytes = code.bytes.len();
        same_hash.push((shape, code));
        Ok(Defined {
            machine_code: MachineCode::Compiled,
            code_bytes,
        })
    }
}

impl ShapeCode {
    fn of(defined: &Context) -> Self {
        let code = defined
            .compiled_code()
            .expect("a defined function holds its compiled code");
        Self {
            alignment: u64::from(code.buffer.min_alignment),
            bytes: code.code_buffer().to_vec(),
            relocs: code.buffer.relocs().to_vec(),
        }
    }

    fn define<M: Module>(
        &self,
        module: &mut M,
        id: FuncId,
        function: &ir::Function,
    ) -> Result<Defined, Box<ModuleError>> {
        let relocs: Vec<ModuleReloc> = self
            .relocs
            .iter()
            .map(|reloc| ModuleReloc::from_mach_reloc(reloc, function, id))
            .collect();
        module.define_function_bytes(id, self.alignment, &self.bytes, &relocs)?;
        Ok(Defined {
            machine_code: MachineCode::Reused,
            code_bytes: self.bytes.len(),
        })
    }
}

impl<M: Module> Module for OncePerShape<M> {
    fn isa(&self) -> &dyn TargetIsa {
        self.module.isa()
    }

    fn declarations(&self) -> &ModuleDeclarations {
        self.module.declarations()
    }

    fn declare_function(&mut self, name: &str, linkage: Linkage, signature: &Signature) -> ModuleResult<FuncId> {
        self.module.declare_function(name, linkage, signature)
    }

    fn declare_anonymous_function(&mut self, signature: &Signature) -> ModuleResult<FuncId> {
        self.module.declare_anonymous_function(signature)
    }

    fn declare_data(&mut self, name: &str, linkage: Linkage, writable: bool, tls: bool) -> ModuleResult<DataId> {
        self.module.declare_data(name, linkage, writable, tls)
    }

    fn declare_anonymous_data(&mut self, writable: bool, tls: bool) -> ModuleResult<DataId> {
        self.module.declare_anonymous_data(writable, tls)
    }

    fn define_function_with_control_plane(
        &mut self,
        id: FuncId,
        ctx: &mut Context,
        ctrl_plane: &mut ControlPlane,
    ) -> ModuleResult<()> {
        self.define_under(id, ctx, ctrl_plane).map(drop).map_err(|error| *error)
    }

    fn define_function_bytes(
        &mut self,
        id: FuncId,
        alignment: u64,
        bytes: &[u8],
        relocs: &[ModuleReloc],
    ) -> ModuleResult<()> {
        self.module.define_function_bytes(id, alignment, bytes, relocs)
    }

    fn define_data(&mut self, id: DataId, data: &DataDescription) -> ModuleResult<()> {
        self.module.define_data(id, data)
    }
}

#[cfg(test)]
#[path = "once_per_shape_test.rs"]
mod once_per_shape_test;
