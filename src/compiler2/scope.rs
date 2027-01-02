use super::identity::{FunctionId, ModuleId};
use super::namespace::Namespace;

/// One immutable compiler2 scope snapshot.
///
/// `Namespace` answers ordinary name resolution. `ScopeSnapshot` wraps that
/// resolution head with the current module/function identity so compiler
/// variables and lexical metadata can be projected without inventing a second
/// mutable env authority.
#[derive(Debug, Clone, Copy, PartialEq, Eq, Hash)]
pub struct ScopeSnapshot {
    module: ModuleId,
    namespace: Namespace,
    function: Option<FunctionId>,
    /// The namespace the definition captured, the only one lowering reads. A
    /// later clause's scope and a body's own `alias`, `import` and `require`
    /// move forward from it.
    captured: Namespace,
    in_body: bool,
}

impl ScopeSnapshot {
    pub fn module(module: ModuleId, namespace: Namespace) -> Self {
        Self {
            module,
            namespace,
            function: None,
            captured: namespace,
            in_body: false,
        }
    }

    pub fn function(module: ModuleId, namespace: Namespace, function: FunctionId) -> Self {
        Self {
            module,
            namespace,
            function: Some(function),
            captured: namespace,
            in_body: false,
        }
    }

    pub fn module_id(self) -> ModuleId {
        self.module
    }

    pub fn namespace(self) -> Namespace {
        self.namespace
    }

    pub fn function_id(self) -> Option<FunctionId> {
        self.function
    }

    pub fn with_namespace(self, namespace: Namespace) -> Self {
        Self { namespace, ..self }
    }

    /// This scope inside a function body, where `alias`, `import` and
    /// `require` are statements.
    pub fn in_body(self) -> Self {
        Self { in_body: true, ..self }
    }

    pub fn is_body(self) -> bool {
        self.in_body
    }

    /// The namespace the definition captured.
    pub fn captured(self) -> Namespace {
        self.captured
    }

    /// Whether this scope has moved past the one the definition captured, so
    /// that a name may mean here what lowering cannot read.
    pub fn is_rebound(self) -> bool {
        self.captured != self.namespace
    }
}
