//! Compiler-inferred transitive external-effect facts (`::readsExternal` and
//! `::writesExternal`) over expressions, blocks, functions, methods, and closures
//! (`design/03-06 §6.1`, `design/04-03 §1.3`).
//!
//! Computed in strictly `O(|AST| + V + E)` time via iterative Tarjan SCC
//! (`zed_ds::tarjan_scc`), unified with [`crate::ports::PortDirection`] and
//! `extract_port_spec_from_facets`.

#![forbid(unsafe_code)]

mod annotate;
mod coll_quant_effects;
mod collect;
mod cryptosafe;
mod cryptosafe_bind;
mod dead_branch;
mod demand_cone;
mod demand_cone_collect;
mod demand_cone_eval;
mod demand_cone_keys;
mod demand_cone_own;
mod demand_cone_par;
mod demand_cone_state;
mod direct;
mod facts;
mod graph;
pub mod idempotent;
pub mod idempotent_ast;
pub mod idempotent_ops;
pub mod idempotent_plan;
pub mod idempotent_wire;
mod memoized;
mod par_bool_diag;
mod params;
mod port_policy;
mod pruned_writes;
pub(crate) mod walk;

use std::ops::{BitOr, BitOrAssign};

use zed_ds::DenseMap;
use zed_hash::{FastHashMap, FastHashSet};
use zed_intern::{Interner, SymId};
use zed_resolve::{DefId, ResolvedUnit};
use zed_syntax::ast::{AstArena, DeclId, ExprId};

use crate::env::{TypeEnv, TypedUnit};
use crate::ports::PortDirection;

pub use self::cryptosafe::{
    E_CRYPTOSAFE_SECRET_ALLOC, E_CRYPTOSAFE_SECRET_DIV, E_CRYPTOSAFE_SECRET_FLOAT,
    E_CRYPTOSAFE_SECRET_FOREIGN, E_CRYPTOSAFE_SECRET_INDEX, E_CRYPTOSAFE_SECRET_LOOP,
    E_CRYPTOSAFE_SECRET_PORT, E_CRYPTOSAFE_UNBOUNDED_INT,
};
pub use self::dead_branch::{DeadBranchEntry, DeadBranchReason, DeadBranchTable};
pub use self::facts::{EffectFact, FactSummary};
pub use self::graph::analyze_unit_effects;
pub use self::idempotent::{
    IdempotencyReason, IdempotentWriteSummary, WriteIdempotency, compose_effect_sequence,
};
pub use self::idempotent_ast::analyze_unit_idempotent_writes;
pub use self::memoized::{E_MEMOIZED_CRYPTOSAFE, E_MEMOIZED_IMPURE, decl_has_memoized_annot};

pub(crate) use self::dead_branch::{
    expr_type_contradicts_pol, is_else_arm_dead, record_pruned_if_branch,
    record_pruned_if_else_branch,
};
pub(crate) use self::demand_cone::check_unit_demand_cones;
pub(crate) use self::direct::{
    builtin_call_effect_detail, is_builtin_or_unresolved_callee, is_builtin_void_sink_name,
};
pub(crate) use self::par_bool_diag::finish_par_bool;
pub(crate) use self::walk::{push_non_block_children, push_stmt_body_exprs};

pub(crate) fn infer_unit_effects(
    env: &mut TypeEnv,
    ast: &AstArena,
    top_decls: &[DeclId],
    resolved: &ResolvedUnit,
    interner: &Interner,
) {
    graph::infer_unit_effects(env, ast, top_decls, resolved, interner);
    let idemp = analyze_unit_idempotent_writes(ast, top_decls, resolved, &env.effects, interner);
    env.effects.def_idempotency = idemp;
    idempotent_wire::check_unit_idempotent_contracts(env, ast, top_decls, resolved, interner);
    cryptosafe::check_cryptosafe_int_width(env, ast, top_decls, resolved, interner);
    cryptosafe::check_cryptosafe_secret_leaks(env, ast, top_decls, resolved, interner);
    cryptosafe::check_cryptosafe_sec73(env, ast, top_decls, resolved, interner);
    memoized::check_memoized_decls(env, ast, top_decls, resolved, interner);
}

static PURE_IDEMPOTENT_SUMMARY: IdempotentWriteSummary = IdempotentWriteSummary::pure();
static UNKNOWN_NON_IDEMPOTENT_SUMMARY: IdempotentWriteSummary =
    IdempotentWriteSummary::unknown_non_idempotent();

static EMPTY_FACT_SUMMARY: FactSummary = FactSummary {
    effects: ExternalEffects::PURE,
    reads_order_dependent_external: false,
    writes_non_keypath_external: false,
    taints: Vec::new(),
    capability_grants: Vec::new(),
    facets: Vec::new(),
};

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

/// Dense unit-wide table of inferred [`ExternalEffects`], unified
/// [`FactSummary`] records, and [`DeadBranchTable`] entries per expression,
/// callable definition, and lambda body.
#[derive(Clone, Debug, Default)]
pub struct EffectTable {
    /// Evaluation effects of every expression (`ExprId.0 -> ExternalEffects`).
    pub expr_effects: DenseMap<u32, ExternalEffects>,
    /// Callable or binding effects of every definition (`DefId -> ExternalEffects`).
    pub def_effects: DenseMap<DefId, ExternalEffects>,
    /// Invocation effects of every `Expr::Lambda` (`ExprId.0 -> ExternalEffects`).
    pub lambda_effects: DenseMap<u32, ExternalEffects>,
    /// Unified live fact summary per expression (`ExprId.0 -> FactSummary`).
    pub expr_facts: DenseMap<u32, FactSummary>,
    /// Unified live fact summary per definition (`DefId -> FactSummary`).
    pub def_facts: DenseMap<DefId, FactSummary>,
    /// Unified live fact summary per `Expr::Lambda` (`ExprId.0 -> FactSummary`).
    pub lambda_facts: DenseMap<u32, FactSummary>,
    /// Per-definition `idempotentWrite` summary (`DefId -> IdempotentWriteSummary`).
    pub def_idempotency: DenseMap<DefId, IdempotentWriteSummary>,
    /// Path-sensitive statically dead branches (`design/05-02 §2.5`).
    pub dead_branches: DeadBranchTable,
    /// `@cryptosafe` `Expr::ParBool` nodes with secret-dependent operands that
    /// must lower to branch-free full-scan evaluation (`design/03-02 §3`).
    pub cryptosafe_full_scan_par_bools: FastHashSet<ExprId>,
    /// Per-port commutation facets (`#all`, `#interchangeable`, `#keypath`, `#distinctKeys`).
    pub(crate) port_commutes: FastHashMap<DefId, port_policy::PortCommuteFacet>,
    /// Port commutation facets keyed by bound port name for push statements.
    pub(crate) port_commutes_by_name: FastHashMap<SymId, port_policy::PortCommuteFacet>,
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

    /// Returns the unified live [`FactSummary`] for expression `expr` in `O(1)`.
    #[must_use]
    pub fn expr_fact_summary(&self, expr: ExprId) -> &FactSummary {
        self.expr_facts.get(expr.0).unwrap_or(&EMPTY_FACT_SUMMARY)
    }

    /// Returns the unified live [`FactSummary`] for definition `def` in `O(1)`.
    #[must_use]
    pub fn def_fact_summary(&self, def: DefId) -> &FactSummary {
        self.def_facts.get(def).unwrap_or(&EMPTY_FACT_SUMMARY)
    }

    /// Returns the unified live invocation [`FactSummary`] for lambda `expr` in `O(1)`.
    #[must_use]
    pub fn lambda_fact_summary(&self, lambda_expr: ExprId) -> &FactSummary {
        self.lambda_facts
            .get(lambda_expr.0)
            .unwrap_or(&EMPTY_FACT_SUMMARY)
    }

    /// Returns `true` in `O(1)` iff `expr` is a statically dead branch root or
    /// inside a dead branch subtree (`design/05-02 §2.5`).
    #[must_use]
    pub fn is_branch_dead(&self, expr: ExprId) -> bool {
        self.dead_branches.is_branch_dead(expr)
    }

    /// Returns the recorded [`DeadBranchReason`] for dead branch root `expr`.
    #[must_use]
    pub fn dead_branch_reason(&self, expr: ExprId) -> Option<DeadBranchReason> {
        self.dead_branches.dead_reason(expr)
    }

    /// Returns `expr::readsOrderDependentExternal` in `O(1)` (`design/03-06 §6.1`).
    #[must_use]
    pub fn expr_reads_order_dependent_external(&self, expr: ExprId) -> bool {
        self.expr_fact_summary(expr).reads_order_dependent_external
    }

    /// Returns `def::readsOrderDependentExternal` in `O(1)` (`design/03-06 §6.1`).
    #[must_use]
    pub fn def_reads_order_dependent_external(&self, def: DefId) -> bool {
        self.def_fact_summary(def).reads_order_dependent_external
    }

    /// Returns `true` in `O(1)` iff `expr` performs only order-independent external reads.
    #[must_use]
    pub fn expr_is_order_independent_read(&self, expr: ExprId) -> bool {
        let f = self.expr_fact_summary(expr);
        f.effects.reads_external && !f.reads_order_dependent_external && !f.effects.writes_external
    }

    /// Returns `true` in `O(1)` iff `def` performs only order-independent external reads.
    #[must_use]
    pub fn def_is_order_independent_read(&self, def: DefId) -> bool {
        let f = self.def_fact_summary(def);
        f.effects.reads_external && !f.reads_order_dependent_external && !f.effects.writes_external
    }

    /// Returns `true` in `O(1)` iff `expr` is a `@cryptosafe` `ParBool` requiring
    /// branch-free full-scan evaluation (`design/03-02 §3`).
    #[must_use]
    pub fn is_cryptosafe_full_scan_par_bool(&self, expr: ExprId) -> bool {
        self.cryptosafe_full_scan_par_bools.contains(&expr)
    }

    /// Returns `def::idempotentWrite` in `O(1)` (`design/05-09 §2`).
    #[must_use]
    pub fn def_idempotent_write(&self, def: DefId) -> bool {
        self.def_idempotency_summary(def).idempotent_write
    }

    /// Returns the inferred [`IdempotentWriteSummary`] for `def` in `O(1)`.
    #[must_use]
    pub fn def_idempotency_summary(&self, def: DefId) -> &IdempotentWriteSummary {
        if let Some(summary) = self.def_idempotency.get(def) {
            summary
        } else if self.def_effects(def).writes_external {
            &UNKNOWN_NON_IDEMPOTENT_SUMMARY
        } else {
            &PURE_IDEMPOTENT_SUMMARY
        }
    }

    /// Returns the unit-wide [`DeadBranchTable`].
    #[must_use]
    pub fn dead_branches(&self) -> &DeadBranchTable {
        &self.dead_branches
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

    /// Returns the unified live [`FactSummary`] for expression `expr` in `O(1)`.
    #[must_use]
    pub fn expr_fact_summary(&self, expr: ExprId) -> &FactSummary {
        self.effects.expr_fact_summary(expr)
    }

    /// Returns the unified live [`FactSummary`] for definition `def` in `O(1)`.
    #[must_use]
    pub fn def_fact_summary(&self, def: DefId) -> &FactSummary {
        self.effects.def_fact_summary(def)
    }

    /// Returns the unified live invocation [`FactSummary`] for lambda `expr` in `O(1)`.
    #[must_use]
    pub fn lambda_fact_summary(&self, expr: ExprId) -> &FactSummary {
        self.effects.lambda_fact_summary(expr)
    }

    /// Returns `true` in `O(1)` iff `expr` is a statically dead branch root or
    /// inside a dead branch subtree (`design/05-02 §2.5`).
    #[must_use]
    pub fn is_branch_dead(&self, expr: ExprId) -> bool {
        self.effects.is_branch_dead(expr)
    }

    /// Returns the recorded [`DeadBranchReason`] for dead branch root `expr`.
    #[must_use]
    pub fn dead_branch_reason(&self, expr: ExprId) -> Option<DeadBranchReason> {
        self.effects.dead_branch_reason(expr)
    }

    /// Queries `expr::readsOrderDependentExternal` in `O(1)` (`design/03-06 §6.1`).
    #[must_use]
    pub fn expr_reads_order_dependent_external(&self, expr: ExprId) -> bool {
        self.effects.expr_reads_order_dependent_external(expr)
    }

    /// Queries `def::readsOrderDependentExternal` in `O(1)` (`design/03-06 §6.1`).
    #[must_use]
    pub fn def_reads_order_dependent_external(&self, def: DefId) -> bool {
        self.effects.def_reads_order_dependent_external(def)
    }

    /// Returns `true` in `O(1)` iff `expr` performs only order-independent external reads.
    #[must_use]
    pub fn expr_is_order_independent_read(&self, expr: ExprId) -> bool {
        self.effects.expr_is_order_independent_read(expr)
    }

    /// Returns `true` in `O(1)` iff `def` performs only order-independent external reads.
    #[must_use]
    pub fn def_is_order_independent_read(&self, def: DefId) -> bool {
        self.effects.def_is_order_independent_read(def)
    }

    /// Returns `true` in `O(1)` iff `expr` is a `@cryptosafe` `ParBool` requiring
    /// branch-free full-scan evaluation (`design/03-02 §3`).
    #[must_use]
    pub fn is_cryptosafe_full_scan_par_bool(&self, expr: ExprId) -> bool {
        self.effects.is_cryptosafe_full_scan_par_bool(expr)
    }

    /// Queries `def::idempotentWrite` in `O(1)` (`design/05-09 §2`).
    #[must_use]
    pub fn def_idempotent_write(&self, def: DefId) -> bool {
        self.effects.def_idempotent_write(def)
    }
    /// Returns the inferred [`IdempotentWriteSummary`] for `def` in `O(1)`.
    #[must_use]
    pub fn def_idempotency_summary(&self, def: DefId) -> &IdempotentWriteSummary {
        self.effects.def_idempotency_summary(def)
    }
    /// Returns the unit-wide [`DeadBranchTable`] (`design/05-02 §2.5`).
    #[must_use]
    pub fn dead_branches(&self) -> &DeadBranchTable {
        self.effects.dead_branches()
    }
}
