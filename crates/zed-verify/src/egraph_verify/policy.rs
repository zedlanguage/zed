#![forbid(unsafe_code)]

//! Caller-supplied verification policy and `Grade::Proved` custom law pattern
//! types for [`super`] (`R7-02a/egraph-cert`).

use zed_hash::FastHashMap;
use zed_num::{CanonF32, CanonF64, Int, Rat};

use super::term::{CertAcOp, CertBinOp, CertSort, CertUnaryOp};
use super::types::{CertLawFlags, CertRewriteSafety, CertRuleGuard};

/// Internal caller-bound carrier-sort constraints derived from ZIR module
/// signatures during `verify_egraph_cert_with_trace_order`.
#[derive(Clone, Copy, Debug, Default)]
pub(crate) struct BoundSorts<'a> {
    /// Required `(arg_sorts, ret_sort)` for bound `CertNode::Op { tag, args }` nodes.
    pub(crate) op_sigs: Option<&'a FastHashMap<u32, (Vec<CertSort>, CertSort)>>,
    /// Required carrier sort for `cert.initial_root` and `cert.final_root`.
    pub(crate) root_sort: Option<CertSort>,
    /// Caller-mandated parameter carrier sorts `(0..param_sorts.len())`.
    pub(crate) param_sorts: &'a [CertSort],
    /// Number of leading `@cryptosafe` secret parameter indices (`0..cryptosafe_param_count`).
    pub(crate) cryptosafe_param_count: u32,
}

/// Pattern node inside a caller-authorized [`VerifiedCustomRule`].
#[derive(Clone, Debug, PartialEq, Eq, Hash)]
pub enum CertPatNode {
    /// Pattern variable slot (`0..var_count`).
    Var(u32),
    /// Exact integer constant.
    ConstInt(Int),
    /// Exact rational constant.
    ConstRat(Rat),
    /// Canonical `f64` constant.
    ConstF64(CanonF64),
    /// Canonical `f32` constant.
    ConstF32(CanonF32),
    /// Boolean constant.
    ConstBool(bool),
    /// Unary pattern node.
    Unary(CertUnaryOp, u32),
    /// Binary pattern node.
    Binary(CertBinOp, u32, u32),
    /// Associative-commutative multiset pattern node.
    AcMulti(CertAcOp, Vec<u32>),
    /// Constant-time selection pattern node.
    CtSelect {
        /// Condition pattern index.
        cond: u32,
        /// True-branch pattern index.
        then_val: u32,
        /// False-branch pattern index.
        else_val: u32,
    },
    /// Tagged n-ary operator pattern node.
    Op {
        /// Operator tag.
        tag: u32,
        /// Child pattern indices.
        args: Vec<u32>,
    },
}

/// Post-ordered pattern arena used by caller-supplied [`VerifiedCustomRule`]s.
#[derive(Clone, Debug, PartialEq, Eq, Hash)]
pub struct CertPat {
    /// Pattern nodes (`c < i` for every child index `c`).
    pub nodes: Vec<CertPatNode>,
    /// Root pattern index.
    pub root: u32,
}

/// Caller-supplied `Grade::Proved` custom equational law rule authorized in [`VerifyPolicy`].
///
/// Built-in rule IDs (`1..=19` and `100`) are always resolved by the trusted
/// built-in kernel first and cannot be shadowed by custom entries.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct VerifiedCustomRule {
    /// Unique rule identifier outside built-in IDs `1..=19` and `100`.
    pub rule_id: u32,
    /// Left-hand pattern.
    pub lhs: CertPat,
    /// Right-hand pattern.
    pub rhs: CertPat,
    /// `@cryptosafe` safety classification.
    pub safety: CertRewriteSafety,
    /// Structural float/wipe guard.
    pub guard: CertRuleGuard,
    /// Optional required bit inside [`CertLawFlags`].
    pub required_flag_bit: Option<u8>,
}

/// Caller verification policy controlling permitted law flags, mandated
/// `@cryptosafe` secret variables, and custom rules.
#[derive(Clone, Debug, Default, PartialEq, Eq)]
pub struct VerifyPolicy {
    /// Bitmask of [`CertLawFlags`] authorized by the build (default: `EXACT_DEFAULT`, no float approx).
    pub permitted_flags: CertLawFlags,
    /// Caller-mandated `@cryptosafe` secret `Var(u32)` indices that untrusted certs cannot strip.
    pub required_secret_vars: Vec<u32>,
    /// Caller-mandated `(var_id, CertSort)` carrier sorts that untrusted certs cannot weaken.
    pub required_var_sorts: Vec<(u32, CertSort)>,
    /// Additional caller-verified `Grade::Proved` rules (never read from untrusted certs).
    pub custom_rules: Vec<VerifiedCustomRule>,
}

impl VerifyPolicy {
    /// Default strict policy permitting exact integer/boolean/bitwise laws and forbidding float approx.
    #[must_use]
    pub fn strict_default() -> Self {
        Self {
            permitted_flags: CertLawFlags::EXACT_DEFAULT,
            required_secret_vars: Vec::new(),
            required_var_sorts: Vec::new(),
            custom_rules: Vec::new(),
        }
    }

    /// Builder permitting explicit `@approx` / `#reals` float rewrites.
    #[must_use]
    pub fn allow_float_approx(mut self) -> Self {
        self.permitted_flags = self
            .permitted_flags
            .with_bits(CertLawFlags::APPROX_OR_REALS_BIT);
        self
    }

    /// Builder permitting explicit distributive expansion rules.
    #[must_use]
    pub fn allow_distributive(mut self) -> Self {
        self.permitted_flags = self
            .permitted_flags
            .with_bits(CertLawFlags::DISTRIBUTIVE_BIT);
        self
    }

    /// Builder mandating `@cryptosafe` secret `Var(u32)` indices enforced independently of cert tables.
    #[must_use]
    pub fn with_secret_vars(mut self, secret_vars: Vec<u32>) -> Self {
        self.required_secret_vars = secret_vars;
        self
    }

    /// Builder mandating carrier sorts for `Var(u32)` indices independently of cert tables.
    #[must_use]
    pub fn with_var_sorts(mut self, var_sorts: Vec<(u32, CertSort)>) -> Self {
        self.required_var_sorts = var_sorts;
        self
    }

    /// Builder attaching caller-verified custom `@law` rules.
    #[must_use]
    pub fn with_custom_rules(mut self, rules: Vec<VerifiedCustomRule>) -> Self {
        self.custom_rules = rules;
        self
    }
}
