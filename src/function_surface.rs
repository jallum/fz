use crate::ast::{FnClause, SpecDecl, TypeExprBody};
use crate::diag::codes::DiagCode;
use crate::source::Span;
use fz_types::MAX_ARITY;

/// Why a function written with `arity` arguments cannot exist: a function
/// takes at most [`MAX_ARITY`], as on the BEAM. `form` names what was written
/// (`def f/256`, a closure, a capture), for the message.
pub(crate) fn arity_refusal(form: impl std::fmt::Display, arity: usize) -> Option<(DiagCode, String)> {
    (arity > MAX_ARITY).then(|| {
        (
            crate::diag::codes::PARSE_TOO_MANY_ARGUMENTS,
            format!("{form} takes {arity} arguments; a function takes at most {MAX_ARITY}"),
        )
    })
}

pub(crate) trait CallableSurface {
    fn name(&self) -> &str;
    fn clauses(&self) -> &[FnClause];
    fn extern_abi(&self) -> Option<&str>;
    fn extern_param_tokens(&self) -> &[TypeExprBody];
    fn extern_ret_tokens(&self) -> &TypeExprBody;
    fn extern_constraints(&self) -> &[(String, TypeExprBody)];

    fn arity(&self) -> usize {
        if self.extern_abi().is_some() {
            self.extern_param_tokens().len()
        } else {
            self.clauses()
                .first()
                .map(|clause| clause.params.len())
                .expect("functions should have at least one clause")
        }
    }

    fn extern_contract_decl(&self) -> Option<SpecDecl> {
        self.extern_abi()?;
        Some(SpecDecl {
            name: self.name().to_string(),
            item: 0,
            param_body_tokens: self.extern_param_tokens().to_vec(),
            result_body_tokens: self.extern_ret_tokens().clone(),
            constraints: self.extern_constraints().to_vec(),
        })
    }
}

#[derive(Debug, Clone)]
pub struct FunctionSurface {
    pub name: String,
    pub name_span: Span,
    pub clauses: Vec<FnClause>,
    pub is_macro: bool,
    pub extern_abi: Option<String>,
    pub extern_param_tokens: Vec<TypeExprBody>,
    pub extern_ret_tokens: TypeExprBody,
    pub extern_constraints: Vec<(String, TypeExprBody)>,
    pub variadic: bool,
    /// What the extern's `raises:` tail declares, when its result can fail.
    pub extern_raises: Option<ExternRaises>,
    /// The kind an extern's `delivers:` tail declares, when calling it hands
    /// its first argument to the nearest handler.
    pub extern_delivers: Option<fz_runtime::failure::RaiseKind>,
    /// Whether an extern's `borrows: true` tail promises that what it is given
    /// comes back at most in its result.
    pub extern_borrows: bool,
    /// The property an extern's `projects:` tail declares it reads of its one
    /// argument and nothing else.
    pub(crate) extern_projects: Option<crate::dispatch_matrix::ProjectedProperty>,
    /// What an extern's `reads:` tail declares its result is, as a function of
    /// its argument types.
    pub(crate) extern_reads: Option<ExternReads>,
    /// Every `@spec` written for the function.
    pub specs: Vec<SpecDecl>,
    pub span: Span,
}

impl FunctionSurface {
    /// Whether an extern lets nothing it is given reach other code: it says so,
    /// or says it only reads or measures its argument.
    pub(crate) fn extern_only_borrows(&self) -> bool {
        self.extern_borrows || self.extern_projects.is_some() || self.extern_reads.is_some()
    }
}

/// What an extern's result is, as a function of its argument types.
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub(crate) enum ExternReads {
    /// A field of the tuple in argument 0: the union of its fields.
    TupleField,
    /// The list of one part of the map in argument 0: its keys, its values or
    /// its entries.
    Map(crate::types::MapReading),
}

impl ExternReads {
    pub(crate) fn from_name(name: &str) -> Option<Self> {
        match name {
            "field" => Some(Self::TupleField),
            other => crate::types::MapReading::from_name(other).map(Self::Map),
        }
    }
}

/// The failure an extern declares: the exception a body raises, as written
/// (an alias, resolved in the extern's own module), the message it carries,
/// and the Erlang reason a `catch` binds for it. A `C` extern carries fixed
/// text; an `fz` extern raises from the runtime, which words its own message,
/// so it declares none.
#[derive(Debug, Clone)]
pub struct ExternRaises {
    pub exception: crate::modules::identity::ModuleName,
    /// Where the declaration writes the exception's name.
    pub span: Span,
    pub message: Option<String>,
    /// The atom of the Erlang reason (`:badarith`), when the declaration names one.
    pub reason: Option<String>,
}

impl FunctionSurface {
    pub(crate) fn arity(&self) -> usize {
        CallableSurface::arity(self)
    }

    pub(crate) fn extern_contract_decl(&self) -> Option<SpecDecl> {
        CallableSurface::extern_contract_decl(self)
    }
}

impl CallableSurface for FunctionSurface {
    fn name(&self) -> &str {
        &self.name
    }

    fn clauses(&self) -> &[FnClause] {
        &self.clauses
    }

    fn extern_abi(&self) -> Option<&str> {
        self.extern_abi.as_deref()
    }

    fn extern_param_tokens(&self) -> &[TypeExprBody] {
        &self.extern_param_tokens
    }

    fn extern_ret_tokens(&self) -> &TypeExprBody {
        &self.extern_ret_tokens
    }

    fn extern_constraints(&self) -> &[(String, TypeExprBody)] {
        &self.extern_constraints
    }
}
