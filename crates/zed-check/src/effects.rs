//! Compiler-inferred transitive external-effect facts (`::readsExternal` and
//! `::writesExternal`) over expressions, blocks, functions, methods, and closures
//! (`design/03-06 §6.1`, `design/04-03 §1.3`).
//!
//! Computed in strictly `O(|AST| + V + E)` time via iterative Tarjan SCC
//! (`zed_ds::tarjan_scc`), unified with [`crate::ports::PortDirection`] and
//! `extract_port_spec_from_facets`.

#![forbid(unsafe_code)]

mod annotate;
mod collect;
mod direct;
mod graph;
mod params;
mod walk;

use std::ops::{BitOr, BitOrAssign};

use zed_ds::DenseMap;
use zed_intern::Interner;
use zed_resolve::{DefId, ResolvedUnit};
use zed_syntax::ast::{AstArena, DeclId, ExprId};

use crate::env::{TypeEnv, TypedUnit};
use crate::ports::PortDirection;

pub(crate) use self::direct::{is_builtin_or_unresolved_callee, is_builtin_write_sink_name};
pub(crate) use self::graph::infer_unit_effects;
pub(crate) use self::walk::{push_non_block_children, push_stmt_body_exprs};

/// Monotone two-bit lattice of implicit external-effect facts inferred on every
/// expression, block, function, method, and closure (`design/03-06 §6.1`).
#[derive(Clone, Copy, Debug, Default, PartialEq, Eq, PartialOrd, Ord, Hash)]
pub struct ExternalEffects {
    /// `true` iff this node directly reads from an external push/pull port or
    /// transitively invokes code carrying `readsExternal`.
    pub reads_external: bool,
    /// `true` iff this node directly writes to or mutates external state via a
    /// port/store/process/foreign call or transitively invokes code carrying
    /// `writesExternal`.
    pub writes_external: bool,
}

impl ExternalEffects {
    /// Structurally pure (`!readsExternal && !writesExternal`).
    pub const PURE: Self = Self {
        reads_external: false,
        writes_external: false,
    };

    /// Directly or transitively reads external state only.
    pub const READS: Self = Self {
        reads_external: true,
        writes_external: false,
    };

    /// Directly or transitively writes external state only.
    pub const WRITES: Self = Self {
        reads_external: false,
        writes_external: true,
    };

    /// Directly or transitively both reads and writes external state.
    pub const READ_WRITE: Self = Self {
        reads_external: true,
        writes_external: true,
    };

    /// Lattice join (`self | other`).
    #[must_use]
    pub const fn join(self, other: Self) -> Self {
        Self {
            reads_external: self.reads_external || other.reads_external,
            writes_external: self.writes_external || other.writes_external,
        }
    }

    /// Returns `true` iff `!readsExternal && !writesExternal` (`design/03-06 §6.1`).
    #[must_use]
    pub const fn is_pure(self) -> bool {
        !self.reads_external && !self.writes_external
    }

    /// Maps a [`PortDirection`] interaction into [`ExternalEffects`], unifying
    /// effect inference directly with [`crate::ports`].
    #[must_use]
    pub const fn from_port_direction(direction: PortDirection, is_write: bool) -> Self {
        match direction {
            PortDirection::InStream | PortDirection::Pull => Self::READS,
            PortDirection::OutStream => Self::WRITES,
            PortDirection::Store => {
                if is_write {
                    Self::WRITES
                } else {
                    Self::READS
                }
            }
        }
    }
}

impl BitOr for ExternalEffects {
    type Output = Self;

    #[inline]
    fn bitor(self, rhs: Self) -> Self {
        self.join(rhs)
    }
}

impl BitOrAssign for ExternalEffects {
    #[inline]
    fn bitor_assign(&mut self, rhs: Self) {
        *self = self.join(rhs);
    }
}

/// Dense unit-wide table of inferred [`ExternalEffects`] per expression,
/// callable definition, and lambda body.
#[derive(Clone, Debug, Default)]
pub struct EffectTable {
    /// Evaluation effects of every expression (`ExprId.0 -> ExternalEffects`).
    pub expr_effects: DenseMap<u32, ExternalEffects>,
    /// Callable or binding effects of every definition (`DefId -> ExternalEffects`).
    pub def_effects: DenseMap<DefId, ExternalEffects>,
    /// Invocation effects of every `Expr::Lambda` (`ExprId.0 -> ExternalEffects`).
    pub lambda_effects: DenseMap<u32, ExternalEffects>,
}

impl EffectTable {
    /// Creates an empty effect table.
    #[must_use]
    pub fn new() -> Self {
        Self::default()
    }

    /// Returns inferred evaluation effects for `expr` (`PURE` if absent).
    #[must_use]
    pub fn expr_effects(&self, expr: ExprId) -> ExternalEffects {
        self.expr_effects
            .get(expr.0)
            .copied()
            .unwrap_or(ExternalEffects::PURE)
    }

    /// Returns inferred callable/binding effects for `def` (`PURE` if absent).
    #[must_use]
    pub fn def_effects(&self, def: DefId) -> ExternalEffects {
        self.def_effects
            .get(def)
            .copied()
            .unwrap_or(ExternalEffects::PURE)
    }

    /// Returns inferred invocation effects for lambda expression `lambda_expr`.
    #[must_use]
    pub fn lambda_effects(&self, lambda_expr: ExprId) -> ExternalEffects {
        self.lambda_effects
            .get(lambda_expr.0)
            .copied()
            .unwrap_or(ExternalEffects::PURE)
    }

    /// Returns `expr::readsExternal`.
    #[must_use]
    pub fn expr_reads_external(&self, expr: ExprId) -> bool {
        self.expr_effects(expr).reads_external
    }

    /// Returns `expr::writesExternal`.
    #[must_use]
    pub fn expr_writes_external(&self, expr: ExprId) -> bool {
        self.expr_effects(expr).writes_external
    }

    /// Returns `def::readsExternal`.
    #[must_use]
    pub fn def_reads_external(&self, def: DefId) -> bool {
        self.def_effects(def).reads_external
    }

    /// Returns `def::writesExternal`.
    #[must_use]
    pub fn def_writes_external(&self, def: DefId) -> bool {
        self.def_effects(def).writes_external
    }
}

impl TypedUnit {
    /// Returns the compiler-inferred [`ExternalEffects`] for expression `expr`.
    #[must_use]
    pub fn expr_effects(&self, expr: ExprId) -> ExternalEffects {
        self.effects.expr_effects(expr)
    }

    /// Returns the compiler-inferred [`ExternalEffects`] for definition `def`.
    #[must_use]
    pub fn def_effects(&self, def: DefId) -> ExternalEffects {
        self.effects.def_effects(def)
    }

    /// Returns the compiler-inferred invocation [`ExternalEffects`] for lambda `expr`.
    #[must_use]
    pub fn lambda_effects(&self, expr: ExprId) -> ExternalEffects {
        self.effects.lambda_effects(expr)
    }

    /// Queries the implicit `expr::readsExternal` fact (`design/03-06 §6.1`).
    #[must_use]
    pub fn expr_reads_external(&self, expr: ExprId) -> bool {
        self.effects.expr_reads_external(expr)
    }

    /// Queries the implicit `expr::writesExternal` fact (`design/03-06 §6.1`).
    #[must_use]
    pub fn expr_writes_external(&self, expr: ExprId) -> bool {
        self.effects.expr_writes_external(expr)
    }

    /// Queries the implicit `def::readsExternal` fact (`design/03-06 §6.1`).
    #[must_use]
    pub fn def_reads_external(&self, def: DefId) -> bool {
        self.effects.def_reads_external(def)
    }

    /// Queries the implicit `def::writesExternal` fact (`design/03-06 §6.1`).
    #[must_use]
    pub fn def_writes_external(&self, def: DefId) -> bool {
        self.effects.def_writes_external(def)
    }
}

/// Runs standalone `O(|AST| + V + E)` external-effect inference on a parsed and
/// resolved unit (reused by both `check_unit` and unit scaling benchmarks).
#[must_use]
pub fn analyze_unit_effects(
    ast: &AstArena,
    top_decls: &[DeclId],
    resolved: &ResolvedUnit,
    interner: &mut Interner,
) -> EffectTable {
    let mut env = TypeEnv::new(resolved, interner);
    infer_unit_effects(&mut env, ast, top_decls, resolved, interner);
    env.effects
}
