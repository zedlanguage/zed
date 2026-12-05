//! Reverse-mode automatic differentiation (`vjp`, `gradient`) RVSDG ZIR pass
//! (`R6-02b/rev-vjp`,
//! `design/04-type-system-and-verification/05-numerics-and-approx.md §9.3`).
//!
//! Transforms any pure flat-arena [`ZirModule`] or rooted function subgraph in
//! strictly iterative `O(V + E)` time into reverse-mode RVSDG ZIR:
//! - `vjp(f)`: `(x_0..x_{m-1}, u) -> (y, dx_packed)` where `dx_packed` is `()`
//!   for 0 inputs, `dx_0` for 1 input, or `(dx_0, ..., dx_{m-1})` for `m >= 2`.
//! - `gradient(f)`: `(x_0..x_{m-1}) -> dx_packed` specialized at unit cotangent
//!   `u = 1` for scalar continuous returns (`F64`, `F32`, `Rat`).
//!
//! Normative properties enforced:
//! - Differentiable carriers `F64`, `F32`, `Rat` across arithmetic, `Pow`,
//!   `Abs`, all 9 [`JvpMathOp`] elementary ops, `Tuple`, `Record`, persistent
//!   `Array`s, `Gamma`, `ElseHandle`, `Apply` (`Direct` & `Indirect`),
//!   `Lambda` (capture-free escaping + local differentiable captures; escaping
//!   differentiable captures fail closed), and `Theta` loops (linear tape or
//!   bounded-slot Revolve binomial checkpointing).
//! - Normative `#notDifferentiable` kink propagation with full `ValRepr` union
//!   boxing in kinky slices and zero boxing in smooth slices.
//! - Default strict IEEE-754 float semantics ([`JvpMode::StrictIeee`]) vs
//!   opt-in `#reals` zero-cotangent elision ([`JvpMode::Reals`]).
//! - Scoped rejection of port I/O (`PortCall`), linear `State` tokens, and
//!   impure nodes.

#![forbid(unsafe_code)]

mod arith;
mod arith_pow;
mod array_ops;
mod array_ops_seq;
mod cotan;
mod cotan_add;
mod ctrl;
mod ctrl_apply;
mod ctrl_clone;
mod ctrl_flow;
mod ctrl_pb;
mod ctrl_predecl;
mod ctrl_region;
mod kink;
mod lift_outer;
mod math;
mod record_ops;
mod struct_ops;
mod theta;
mod theta_ckpt;
mod theta_ckpt_online;
mod theta_ckpt_rev;
mod theta_revolve;
mod theta_step;

use thiserror::Error;
use zed_ds::DenseMap;
use zed_intern::SymId;

use crate::ad_jvp::{JvpConfig, JvpError, JvpKinkPolicy, JvpMathCatalog, JvpMathOp, JvpMode};
use crate::error::ZirError;
use crate::facts::{Purity, ZirType};
use crate::ir::{FuncId, NodeId, PortOp, PrimOp, ValueId, ZirModule};

/// Tape memory policy for reversing RVSDG `Theta` loops (`design/04-05 §9.3`).
#[derive(Clone, Copy, Debug, Default, PartialEq, Eq, Hash)]
pub enum VjpTapePolicy {
    /// Records one pullback per `Theta` iteration onto a persistent array tape
    /// (`O(T)` memory, `O(T)` work, zero recomputation).
    #[default]
    LinearTape,
    /// Bounded-slot Revolve / binomial checkpointing: stores at most
    /// `max_slots >= 1` primal state snapshots and recomputes forward segments
    /// during the reverse sweep (`O(max_slots)` memory, `O(T log T)` work when
    /// `max_slots = O(log T)`).
    Checkpointed {
        /// Maximum simultaneous checkpoint snapshots retained (`>= 1`).
        max_slots: usize,
        /// Optional static iteration count hint from the planner (`f::cost`).
        step_hint: Option<usize>,
    },
}

/// Configuration for [`vjp_module`], [`vjp_function`], [`gradient_module`], and
/// [`gradient_function`].
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct VjpConfig {
    /// Floating-point algebraic law regime (`StrictIeee` default vs `Reals`).
    pub mode: JvpMode,
    /// Non-smooth kink policy (`NotDifferentiableAtom` default vs `ZeroSubgradient`).
    pub kink_policy: JvpKinkPolicy,
    /// Elementary math catalog mapping source [`FuncId`]s to analytic reverse rules.
    pub math: JvpMathCatalog,
    /// Tape vs Revolve checkpointing policy for `Theta` loops.
    pub tape_policy: VjpTapePolicy,
    /// Default tape budget in bytes reported to cost/checkpoint planners.
    pub tape_budget_bytes: usize,
}

impl VjpConfig {
    /// Default strict-IEEE reverse-mode configuration emitting `#notDifferentiable`.
    #[must_use]
    pub fn strict_ieee(not_differentiable_sym: SymId) -> Self {
        Self {
            mode: JvpMode::StrictIeee,
            kink_policy: JvpKinkPolicy::NotDifferentiableAtom(not_differentiable_sym),
            math: JvpMathCatalog::new(),
            tape_policy: VjpTapePolicy::LinearTape,
            tape_budget_bytes: 64 * 1024,
        }
    }

    /// Opt-in `#reals` reverse-mode configuration emitting `#notDifferentiable`.
    #[must_use]
    pub fn reals(not_differentiable_sym: SymId) -> Self {
        Self {
            mode: JvpMode::Reals,
            kink_policy: JvpKinkPolicy::NotDifferentiableAtom(not_differentiable_sym),
            math: JvpMathCatalog::new(),
            tape_policy: VjpTapePolicy::LinearTape,
            tape_budget_bytes: 64 * 1024,
        }
    }

    /// Attaches an elementary math catalog (builder helper).
    #[must_use]
    pub fn with_math(mut self, math: JvpMathCatalog) -> Self {
        self.math = math;
        self
    }

    /// Overrides the kink policy (builder helper).
    #[must_use]
    pub const fn with_kink_policy(mut self, policy: JvpKinkPolicy) -> Self {
        self.kink_policy = policy;
        self
    }

    /// Overrides the `Theta` loop tape / checkpointing policy (builder helper).
    #[must_use]
    pub const fn with_tape_policy(mut self, policy: VjpTapePolicy) -> Self {
        self.tape_policy = policy;
        self
    }

    /// Overrides the tape budget in bytes (builder helper).
    #[must_use]
    pub const fn with_tape_budget_bytes(mut self, bytes: usize) -> Self {
        self.tape_budget_bytes = bytes;
        self
    }

    pub(crate) const fn not_diff_atom(&self) -> Option<SymId> {
        match self.kink_policy {
            JvpKinkPolicy::NotDifferentiableAtom(sym) => Some(sym),
            JvpKinkPolicy::ZeroSubgradient => None,
        }
    }

    pub(crate) fn as_jvp_config(&self) -> JvpConfig {
        JvpConfig {
            mode: self.mode,
            kink_policy: self.kink_policy,
            math: self.math.clone(),
        }
    }
}

/// Typed refusal and validation error returned by reverse-mode AD passes.
#[derive(Clone, Debug, PartialEq, Eq, Error)]
pub enum VjpError {
    /// Input or output ZIR failed structural validation or builder allocation.
    #[error("invalid ZIR during VJP transformation: {0}")]
    InvalidZir(#[from] ZirError),
    /// Requested root function handle does not exist in the source module.
    #[error("root function {func} is out of bounds (module has {count} functions)")]
    UnknownRootFunc {
        /// Out-of-bounds function handle.
        func: FuncId,
        /// Number of functions in the source module.
        count: usize,
    },
    /// Port interaction encountered inside differentiated code (`design/04-05 §9.3`).
    #[error("cannot differentiate impure port call `{op:?}` on port {port:?} at node {node}")]
    ImpurePortCall {
        /// Offending `PortCall` node.
        node: NodeId,
        /// Port symbol.
        port: SymId,
        /// Port op kind.
        op: PortOp,
    },
    /// Linear `State(port)` token encountered inside differentiated code.
    #[error("cannot differentiate linear state token on port {port:?} at value {value}")]
    StateTokenNotDifferentiable {
        /// Value carrying `ZirType::State`.
        value: ValueId,
        /// Port symbol.
        port: SymId,
    },
    /// Non-pure node encountered inside differentiated code.
    #[error("cannot differentiate non-pure node {node} with purity {purity:?}")]
    ImpureNode {
        /// Offending node.
        node: NodeId,
        /// Node output purity.
        purity: Purity,
    },
    /// Primitive operation not supported by reverse-mode VJP.
    #[error("unsupported primitive operation {op:?} at node {node} in reverse-mode VJP")]
    UnsupportedPrimOp {
        /// Offending node.
        node: NodeId,
        /// Unsupported opcode.
        op: PrimOp,
    },
    /// Analytic reverse rule requires a companion elementary function in `JvpMathCatalog`.
    #[error("reverse derivative at node {node} requires elementary math callee `{}` in JvpMathCatalog", op.canonical_name())]
    MissingMathCallee {
        /// Required elementary op.
        op: JvpMathOp,
        /// Node requesting the derivative.
        node: NodeId,
    },
    /// Source node had malformed operand types, counts, or missing value mappings.
    #[error("malformed ZIR operand at node {node}: {reason}")]
    MalformedOperand {
        /// Offending node.
        node: NodeId,
        /// Human-readable explanation.
        reason: &'static str,
    },
    /// `gradient` requested on a function whose return type is not a single continuous scalar.
    #[error(
        "gradient requires a single continuous scalar return (f64/f32/rat) on function {func}, found {ty:?}"
    )]
    NonScalarGradientReturn {
        /// Function with non-scalar return.
        func: FuncId,
        /// Observed return type.
        ty: ZirType,
    },
    /// `VjpTapePolicy::Checkpointed` configured with `max_slots == 0`.
    #[error("checkpointed VJP requires max_slots >= 1 (found {max_slots})")]
    InvalidCheckpointBudget {
        /// Invalid slot budget.
        max_slots: usize,
    },
    /// A `Lambda` capturing differentiable outer values escapes its defining region.
    #[error(
        "escaping closure at node {node} captures differentiable outer values whose adjoints cannot be routed back through an opaque closure type"
    )]
    EscapingDifferentiableCapture {
        /// Offending `Lambda` node.
        node: NodeId,
    },
}

impl From<JvpError> for VjpError {
    fn from(err: JvpError) -> Self {
        match err {
            JvpError::InvalidZir(e) => Self::InvalidZir(e),
            JvpError::UnknownRootFunc { func, count } => Self::UnknownRootFunc { func, count },
            JvpError::ImpurePortCall { node, port, op } => Self::ImpurePortCall { node, port, op },
            JvpError::StateTokenNotDifferentiable { value, port } => {
                Self::StateTokenNotDifferentiable { value, port }
            }
            JvpError::ImpureNode { node, purity } => Self::ImpureNode { node, purity },
            JvpError::UnsupportedPrimOp { node, op } => Self::UnsupportedPrimOp { node, op },
            JvpError::MissingMathCallee { op, node } => Self::MissingMathCallee { op, node },
            JvpError::MalformedOperand { node, reason } => Self::MalformedOperand { node, reason },
        }
    }
}

/// Summary metrics recorded during a reverse-mode VJP / gradient transformation.
#[derive(Clone, Copy, Debug, Default, PartialEq, Eq)]
pub struct VjpStats {
    /// Number of top-level functions transformed.
    pub funcs_transformed: usize,
    /// Number of RVSDG regions transformed (forward + reverse).
    pub regions_transformed: usize,
    /// Total ZIR nodes emitted in the output module.
    pub nodes_emitted: usize,
    /// Number of scalar cotangent operations elided via zero-cotangent tracking.
    pub zero_cotangents_elided: usize,
    /// Number of non-smooth kink sites guarded (`abs`, `min`, `max`).
    pub kinks_guarded: usize,
    /// Number of `Theta` loops lowered using a linear pullback array tape.
    pub theta_loops_linear: usize,
    /// Number of `Theta` loops lowered using bounded-slot Revolve checkpointing.
    pub theta_loops_checkpointed: usize,
    /// Number of fan-out cotangent additions emitted across multi-use values.
    pub fanout_accumulations: usize,
}

/// Result of reverse-mode VJP or gradient differentiation over a [`ZirModule`].
#[derive(Clone, Debug)]
pub struct VjpResult {
    /// Transformed reverse-mode [`ZirModule`] (passes [`crate::validate_module`]).
    pub module: ZirModule,
    /// Dense map from source [`FuncId`] to its top-level VJP / gradient [`FuncId`].
    pub func_map: DenseMap<FuncId, FuncId>,
    /// Dense map from source [`ValueId`] to emitted forward primal [`ValueId`].
    pub primal_values: DenseMap<ValueId, ValueId>,
    /// Dense map from source [`ValueId`] to its static cotangent [`ZirType`].
    pub cotangent_types: DenseMap<ValueId, ZirType>,
    /// Catalog of cloned primal math functions inside [`Self::module`] (for higher-order `hvp`).
    pub primal_math_catalog: JvpMathCatalog,
    /// Transformation statistics.
    pub stats: VjpStats,
}

impl VjpResult {
    /// Returns the VJP / gradient [`FuncId`] for source function `orig` in `O(1)` time.
    #[must_use]
    #[inline]
    pub fn vjp_func_of(&self, orig: FuncId) -> Option<FuncId> {
        self.func_map.get(orig).copied()
    }

    /// Returns the emitted forward primal [`ValueId`] for source value `orig` in `O(1)` time.
    #[must_use]
    #[inline]
    pub fn primal_of(&self, orig: ValueId) -> Option<ValueId> {
        self.primal_values.get(orig).copied()
    }

    /// Returns the static cotangent [`ZirType`] for source value `orig` in `O(1)` time (zero allocations).
    #[must_use]
    #[inline]
    pub fn cotangent_type_of(&self, orig: ValueId) -> Option<&ZirType> {
        self.cotangent_types.get(orig)
    }
}

/// Differentiates every function in `module` using reverse-mode VJP.
pub fn vjp_module(module: &ZirModule, config: &VjpConfig) -> Result<VjpResult, VjpError> {
    ctrl::run_vjp(module, None, false, config)
}

/// Differentiates `root` and all functions transitively reachable from `root`
/// using reverse-mode VJP.
pub fn vjp_function(
    module: &ZirModule,
    root: FuncId,
    config: &VjpConfig,
) -> Result<VjpResult, VjpError> {
    if module.funcs.get(root).is_none() {
        return Err(VjpError::UnknownRootFunc {
            func: root,
            count: module.funcs.len(),
        });
    }
    ctrl::run_vjp(module, Some(root), false, config)
}

/// Differentiates the entry function of `module` (or all non-catalog functions
/// when no entry is set) into `gradient(f): (x...) -> dx_packed` at unit cotangent `u = 1`.
pub fn gradient_module(module: &ZirModule, config: &VjpConfig) -> Result<VjpResult, VjpError> {
    ctrl::run_vjp(module, None, true, config)
}

/// Differentiates `root` into `gradient(root): (x...) -> dx_packed` at unit
/// cotangent `u = 1`, rejecting non-scalar returns with [`VjpError::NonScalarGradientReturn`].
pub fn gradient_function(
    module: &ZirModule,
    root: FuncId,
    config: &VjpConfig,
) -> Result<VjpResult, VjpError> {
    if module.funcs.get(root).is_none() {
        return Err(VjpError::UnknownRootFunc {
            func: root,
            count: module.funcs.len(),
        });
    }
    ctrl::run_vjp(module, Some(root), true, config)
}
