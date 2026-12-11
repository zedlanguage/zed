//! Forward-mode automatic differentiation (`jvp`) dual-number RVSDG ZIR
//! transformation (`R6-02b/fwd-jvp`,
//! `design/04-type-system-and-verification/05-numerics-and-approx.md §9.3`).
//!
//! Transforms any pure flat-arena [`ZirModule`] or rooted function subgraph in
//! strictly iterative `O(V + E)` time into dual-number RVSDG ZIR whose
//! functions accept `(x_0..x_{m-1}, dx_0..dx_{m-1})` and return `(y, dy)` (as
//! a 2-tuple when the original function yields a single value, or `2r` outputs
//! for multi-result internal regions).
//!
//! Normative properties enforced:
//! - Differentiable scalar leaves: `F64`, `F32`, `Rat` (discrete values pass
//!   through unchanged with `Unit` tangent).
//! - Structural preservation across `Tuple`, `Record`, `Array`, `Gamma`,
//!   `Theta`, `Lambda`, `Apply` (`Direct` & `Indirect`), and `ElseHandle`.
//! - Normative `#notDifferentiable` kink handling on `Abs`, `min`, and `max`
//!   (preserving IEEE `NaN` propagation without false kink reports).
//! - Default strict IEEE-754 float semantics ([`JvpMode::StrictIeee`]) vs
//!   opt-in real-algebra zero-tangent folding ([`JvpMode::Reals`]).
//! - Unconditional rejection of port I/O (`NodeKind::PortCall`), linear
//!   `ZirType::State` tokens, and impure operations.

#![forbid(unsafe_code)]

mod abs_pow;
pub(crate) mod analyze;
mod arith;
mod array_ops;
pub(crate) mod carrier;
mod carrier_kink;
mod clone_math;
mod ctrl;
mod ctrl_lambda;
mod ctrl_nodes;
mod ctrl_regions;
mod ctrl_results;
pub(crate) mod emit;
mod math;
mod minmax;
mod pow;
mod struct_ops;
pub(crate) mod zero;

use thiserror::Error;
use zed_ds::DenseMap;
use zed_hash::FastHashMap;
use zed_intern::{Interner, SymId};

use crate::error::ZirError;
use crate::facts::{Purity, ZirType};
use crate::ir::{FuncId, NodeId, PortOp, PrimOp, ValueId, ZirModule};

pub use self::carrier::{is_differentiable_zir_type, tangent_zir_type};

/// Floating-point algebraic law regime governing zero-tangent simplifications
/// (`design/04-05 §9.1, §9.3`).
#[derive(Clone, Copy, Debug, Default, PartialEq, Eq, Hash)]
pub enum JvpMode {
    /// Strict IEEE-754 default: preserves `NaN` and signed-zero propagation
    /// when multiplying or adding zero tangents against non-constant floats.
    #[default]
    StrictIeee,
    /// Opt-in `#reals` algebraic regime: folds `0 * v -> 0`, `0 + dv -> dv`,
    /// and `-0 -> 0` on float tangents (exact `Rat` always folds cleanly).
    Reals,
}

/// Non-smooth kink handling policy for `abs(0)`, `min(x, x)`, and `max(x, x)`
/// (`design/04-05 §9.3`).
#[derive(Clone, Copy, Debug, PartialEq, Eq, Hash)]
pub enum JvpKinkPolicy {
    /// Normative default: returns bare atom `#notDifferentiable` (carrying the
    /// caller's interned symbol) at non-differentiable kinks while still
    /// propagating IEEE `NaN` unchanged.
    NotDifferentiableAtom(SymId),
    /// Opt-in subgradient fallback: emits scalar `0` at kinks so tangent values
    /// stay unboxed scalars without union boxing.
    ZeroSubgradient,
}

/// Elementary mathematical operations recognized by [`JvpMathCatalog`] for
/// analytic chain-rule differentiation.
#[derive(Clone, Copy, Debug, PartialEq, Eq, PartialOrd, Ord, Hash)]
pub enum JvpMathOp {
    /// `sin(u)` with `d(sin u) = cos(u) * du`.
    Sin,
    /// `cos(u)` with `d(cos u) = -(sin(u) * du)`.
    Cos,
    /// `tan(u)` with `d(tan u) = (1 + tan(u)^2) * du`.
    Tan,
    /// `exp(u)` with `d(exp u) = exp(u) * du`.
    Exp,
    /// `log(u)` with `d(log u) = du / u`.
    Log,
    /// `sqrt(u)` with `d(sqrt u) = du / (2 * sqrt(u))`.
    Sqrt,
    /// `fma(a, b, c)` with `d(fma) = a * db + b * da + dc`.
    Fma,
    /// `min(a, b)` with tie kink handling and IEEE `NaN` propagation.
    Min,
    /// `max(a, b)` with tie kink handling and IEEE `NaN` propagation.
    Max,
}

impl JvpMathOp {
    /// Expected positional input arity of this elementary math operation.
    #[must_use]
    pub const fn arity(self) -> usize {
        match self {
            Self::Sin | Self::Cos | Self::Tan | Self::Exp | Self::Log | Self::Sqrt => 1,
            Self::Min | Self::Max => 2,
            Self::Fma => 3,
        }
    }

    /// Canonical Zed surface name used by [`JvpMathCatalog::from_module`].
    #[must_use]
    pub const fn canonical_name(self) -> &'static str {
        match self {
            Self::Sin => "sin",
            Self::Cos => "cos",
            Self::Tan => "tan",
            Self::Exp => "exp",
            Self::Log => "log",
            Self::Sqrt => "sqrt",
            Self::Fma => "fma",
            Self::Min => "min",
            Self::Max => "max",
        }
    }

    /// Parses a canonical elementary math name (`"sin"`, ..., `"max"`).
    #[must_use]
    pub fn from_name(name: &str) -> Option<Self> {
        match name {
            "sin" => Some(Self::Sin),
            "cos" => Some(Self::Cos),
            "tan" => Some(Self::Tan),
            "exp" => Some(Self::Exp),
            "log" => Some(Self::Log),
            "sqrt" => Some(Self::Sqrt),
            "fma" => Some(Self::Fma),
            "min" => Some(Self::Min),
            "max" => Some(Self::Max),
            _ => None,
        }
    }
}

/// Registry mapping top-level [`FuncId`]s in a source [`ZirModule`] to
/// elementary [`JvpMathOp`] analytic derivative rules.
#[derive(Clone, Debug, Default, PartialEq, Eq)]
pub struct JvpMathCatalog {
    by_func: FastHashMap<FuncId, JvpMathOp>,
    by_op: FastHashMap<JvpMathOp, FuncId>,
}

impl JvpMathCatalog {
    /// Creates an empty elementary math catalog.
    #[must_use]
    pub fn new() -> Self {
        Self::default()
    }

    /// Registers `func` as implementing `op`.
    pub fn register(&mut self, op: JvpMathOp, func: FuncId) {
        self.by_func.insert(func, op);
        self.by_op.insert(op, func);
    }

    /// Auto-registers any top-level functions in `module` whose interned name
    /// matches a canonical [`JvpMathOp`] and whose parameter count matches.
    #[must_use]
    pub fn from_module(module: &ZirModule, interner: &Interner) -> Self {
        let mut catalog = Self::new();
        for (fid, fdef) in module.funcs.iter_enumerated() {
            let Some(name) = interner.resolve(fdef.name) else {
                continue;
            };
            let Some(op) = JvpMathOp::from_name(name) else {
                continue;
            };
            let param_len = module.regions.get(fdef.body).map_or(0, |r| r.params.len());
            if param_len == op.arity() && catalog.lookup_op(op).is_none() {
                catalog.register(op, fid);
            }
        }
        catalog
    }

    /// Looks up the [`JvpMathOp`] registered for `func`, if any.
    #[must_use]
    pub fn lookup_func(&self, func: FuncId) -> Option<JvpMathOp> {
        self.by_func.get(&func).copied()
    }

    /// Looks up the [`FuncId`] registered for `op`, if any.
    #[must_use]
    pub fn lookup_op(&self, op: JvpMathOp) -> Option<FuncId> {
        self.by_op.get(&op).copied()
    }

    /// Returns the number of registered elementary math functions.
    #[must_use]
    pub fn len(&self) -> usize {
        self.by_func.len()
    }

    /// Returns `true` when no elementary math functions are registered.
    #[must_use]
    pub fn is_empty(&self) -> bool {
        self.by_func.is_empty()
    }

    pub(crate) fn iter_funcs(&self) -> impl Iterator<Item = (FuncId, JvpMathOp)> + '_ {
        self.by_func.iter().map(|(&f, &op)| (f, op))
    }
}

/// Configuration for [`jvp_module`] and [`jvp_function`].
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct JvpConfig {
    /// Floating-point algebraic simplification regime (`StrictIeee` default).
    pub mode: JvpMode,
    /// Non-smooth kink handling (`NotDifferentiableAtom` or `ZeroSubgradient`).
    pub kink_policy: JvpKinkPolicy,
    /// Optional catalog of elementary math callees with analytic chain rules.
    pub math: JvpMathCatalog,
}

impl JvpConfig {
    /// Creates a default strict-IEEE configuration emitting `#notDifferentiable`
    /// with the caller's interned symbol `not_differentiable_sym`.
    #[must_use]
    pub fn strict_ieee(not_differentiable_sym: SymId) -> Self {
        Self {
            mode: JvpMode::StrictIeee,
            kink_policy: JvpKinkPolicy::NotDifferentiableAtom(not_differentiable_sym),
            math: JvpMathCatalog::new(),
        }
    }

    /// Creates a `#reals` configuration emitting `#notDifferentiable` at kinks.
    #[must_use]
    pub fn reals(not_differentiable_sym: SymId) -> Self {
        Self {
            mode: JvpMode::Reals,
            kink_policy: JvpKinkPolicy::NotDifferentiableAtom(not_differentiable_sym),
            math: JvpMathCatalog::new(),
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

    pub(crate) const fn not_diff_atom(&self) -> Option<SymId> {
        match self.kink_policy {
            JvpKinkPolicy::NotDifferentiableAtom(sym) => Some(sym),
            JvpKinkPolicy::ZeroSubgradient => None,
        }
    }
}

/// Typed refusal and validation error returned by [`jvp_module`] and [`jvp_function`].
#[derive(Clone, Debug, PartialEq, Eq, Error)]
pub enum JvpError {
    /// Input or output ZIR failed structural validation or builder allocation.
    #[error("invalid ZIR during JVP transformation: {0}")]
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
        /// Port name symbol.
        port: SymId,
        /// Port operation kind.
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
    /// Differentiable primitive operation not supported by forward-mode JVP.
    #[error("unsupported primitive operation {op:?} at node {node} in forward-mode JVP")]
    UnsupportedPrimOp {
        /// Offending node.
        node: NodeId,
        /// Unsupported opcode.
        op: PrimOp,
    },
    /// Analytic derivative requires a companion elementary function (e.g. `cos` for `d(sin)` or `log` for `a^b`).
    #[error("derivative at node {node} requires elementary math callee `{}` in JvpMathCatalog", op.canonical_name())]
    MissingMathCallee {
        /// Required elementary operation.
        op: JvpMathOp,
        /// Node requesting the derivative.
        node: NodeId,
    },
    /// Source node had malformed operand types, counts, or missing value mappings.
    #[error("malformed ZIR operand at node {node}: {reason}")]
    MalformedOperand {
        /// Offending node.
        node: NodeId,
        /// Human-readable reason.
        reason: &'static str,
    },
}

/// Summary metrics recorded during a forward-mode JVP transformation.
#[derive(Clone, Copy, Debug, Default, PartialEq, Eq)]
pub struct JvpStats {
    /// Number of top-level functions differentiated into JVP duals.
    pub funcs_transformed: usize,
    /// Number of RVSDG regions differentiated.
    pub regions_transformed: usize,
    /// Number of ZIR nodes emitted in the output module.
    pub nodes_emitted: usize,
    /// Number of scalar tangent operations elided via zero-tangent tracking.
    pub zero_tangents_elided: usize,
    /// Number of non-smooth kink sites guarded (`abs`, `min`, `max`).
    pub kinks_guarded: usize,
}

/// Result of forward-mode JVP differentiation over a [`ZirModule`].
#[derive(Clone, Debug)]
pub struct JvpResult {
    /// Transformed dual-number [`ZirModule`] (passes [`crate::validate_module`]).
    pub module: ZirModule,
    /// Dense map from source [`FuncId`] to its differentiated JVP [`FuncId`].
    pub func_map: DenseMap<FuncId, FuncId>,
    /// Dense map from source [`ValueId`] to emitted primal [`ValueId`].
    pub primal_values: DenseMap<ValueId, ValueId>,
    /// Dense map from source [`ValueId`] to emitted tangent [`ValueId`] (`None` when elided zero/unit).
    pub tangent_values: DenseMap<ValueId, Option<ValueId>>,
    /// Dense map from source [`ValueId`] to its static tangent [`ZirType`].
    pub tangent_types: DenseMap<ValueId, ZirType>,
    /// Transformation statistics.
    pub stats: JvpStats,
}

impl JvpResult {
    /// Returns the JVP [`FuncId`] corresponding to source function `orig` in `O(1)` time.
    #[must_use]
    #[inline]
    pub fn jvp_func_of(&self, orig: FuncId) -> Option<FuncId> {
        self.func_map.get(orig).copied()
    }

    /// Returns the emitted primal [`ValueId`] for source value `orig` in `O(1)` time.
    #[must_use]
    #[inline]
    pub fn primal_of(&self, orig: ValueId) -> Option<ValueId> {
        self.primal_values.get(orig).copied()
    }

    /// Returns the emitted tangent [`ValueId`] for source value `orig` (`None` if zero/unit) in `O(1)` time.
    #[must_use]
    #[inline]
    pub fn tangent_of(&self, orig: ValueId) -> Option<ValueId> {
        self.tangent_values.get(orig).copied().flatten()
    }

    /// Returns the static tangent [`ZirType`] for source value `orig` in `O(1)` time (zero allocations).
    #[must_use]
    #[inline]
    pub fn tangent_type_of(&self, orig: ValueId) -> Option<&ZirType> {
        self.tangent_types.get(orig)
    }
}

/// Differentiates every function in `module` using forward-mode JVP dual numbers.
pub fn jvp_module(module: &ZirModule, config: &JvpConfig) -> Result<JvpResult, JvpError> {
    ctrl::run_jvp(module, None, config)
}

/// Differentiates `root` and all functions transitively reachable from `root`
/// using forward-mode JVP dual numbers.
pub fn jvp_function(
    module: &ZirModule,
    root: FuncId,
    config: &JvpConfig,
) -> Result<JvpResult, JvpError> {
    if module.funcs.get(root).is_none() {
        return Err(JvpError::UnknownRootFunc {
            func: root,
            count: module.funcs.len(),
        });
    }
    ctrl::run_jvp(module, Some(root), config)
}
