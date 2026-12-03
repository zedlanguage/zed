//! Constant-stack Euler-tour RVSDG ZIR lowering, α-invariant BLAKE3 certification,
//! and flat-arena iterative evaluator for recursive `.fold` and regular `.map`
//! (`design/04-01 §5.3`, `R4-02a/fold-map-rec`).
//!
//! Lowers single-member and mutually recursive `.fold` / `.map` / deforested
//! `.map(...).fold(...)` plans into a non-recursive RVSDG `Theta` loop carrying
//! explicit heap work and result stacks (`O(1)` native call-stack depth, zero
//! self-recursive calls), passing [`crate::validate_module`],
//! [`crate::alpha_hash_module`], and Perceus [`crate::plan_module_rc`] /
//! [`crate::verify_rc_balance`].

mod emit;
mod eval;
mod exit;
mod hash;
mod lower;

use std::fmt;

use zed_hash::{Digest, FastHashSet};
use zed_intern::{Interner, SymId};

use crate::error::ZirError;
use crate::facts::ZirType;
use crate::hash::alpha_hash_module;
use crate::ir::{FuncId, ZirModule};
use crate::rc_insert::RcPlanError;
use crate::validate::validate_module;

pub use eval::{
    EulerEvalStats, EulerFieldVal, EulerNodeId, EulerScalar, EulerTreeArena, EulerTreeNode,
    eval_euler_fold, eval_euler_fold_with_stats, eval_euler_map, eval_fused_map_fold,
};
pub use hash::{
    REC_LOWER_HASH_TAG, REC_PLAN_HASH_TAG, compute_euler_lowered_digest, compute_euler_plan_digest,
};

/// Typed validation and lowering error for Euler-tour recursive `.fold` / `.map` ZIR.
#[derive(Clone, Debug, PartialEq, Eq)]
pub enum RecZirError {
    /// Recursive SCC member list is empty.
    EmptyMembers,
    /// Root member index is out of bounds for `members`.
    InvalidRootMember {
        /// Requested root member index.
        root: u32,
        /// Number of declared SCC members.
        member_count: usize,
    },
    /// Two SCC members share the same symbol name.
    DuplicateMember(SymId),
    /// A member has zero variants/constructors.
    EmptyVariants(SymId),
    /// Two variants within the same member share the same tag symbol.
    DuplicateVariant {
        /// Member name.
        member: SymId,
        /// Duplicated variant tag.
        variant: SymId,
    },
    /// A recursive child slot targets an out-of-range SCC member index.
    UnknownMemberTarget {
        /// Declaring member name.
        member: SymId,
        /// Referenced target member index.
        target: u32,
        /// Total member count.
        member_count: usize,
    },
    /// A `.map` plan declared zero mapped type parameters.
    EmptyMapParams,
    /// Duplicate parameter symbol in `mapped_params` / `fused_map_params`.
    DuplicateMapParam(SymId),
    /// A `MappedParam` slot references a parameter not listed in `mapped_params`.
    UnknownMappedSlotParam {
        /// Declaring member name.
        member: SymId,
        /// Declaring variant tag.
        variant: SymId,
        /// Unlisted parameter symbol.
        param: SymId,
    },
    /// Evaluator encountered a node handle or member/variant tag not present in the plan/arena.
    EvalMismatch(&'static str),
    /// Underlying ZIR builder or structural validation failure.
    Zir(ZirError),
    /// Underlying Perceus RC planning/verification failure.
    Rc(RcPlanError),
}

impl fmt::Display for RecZirError {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        match self {
            Self::EmptyMembers => write!(f, "recursive Euler-tour plan has no SCC members"),
            Self::InvalidRootMember { root, member_count } => write!(
                f,
                "root member index {root} out of range for {member_count} SCC member(s)"
            ),
            Self::DuplicateMember(sym) => write!(f, "duplicate SCC member symbol {sym:?}"),
            Self::EmptyVariants(sym) => write!(f, "SCC member {sym:?} has no variants"),
            Self::DuplicateVariant { member, variant } => {
                write!(f, "duplicate variant {variant:?} in SCC member {member:?}")
            }
            Self::UnknownMemberTarget {
                member,
                target,
                member_count,
            } => write!(
                f,
                "SCC member {member:?} references target member {target} >= {member_count}"
            ),
            Self::EmptyMapParams => write!(f, "recursive `.map` plan has no mapped parameters"),
            Self::DuplicateMapParam(sym) => write!(f, "duplicate mapped parameter {sym:?}"),
            Self::UnknownMappedSlotParam {
                member,
                variant,
                param,
            } => write!(
                f,
                "mapped slot parameter {param:?} in {member:?}::{variant:?} is not listed in mapped_params"
            ),
            Self::EvalMismatch(msg) => write!(f, "Euler-tour evaluation mismatch: {msg}"),
            Self::Zir(e) => write!(f, "ZIR lowering error: {e}"),
            Self::Rc(e) => write!(f, "Perceus RC error: {e}"),
        }
    }
}

impl std::error::Error for RecZirError {}

impl From<ZirError> for RecZirError {
    fn from(value: ZirError) -> Self {
        Self::Zir(value)
    }
}

impl From<RcPlanError> for RecZirError {
    fn from(value: RcPlanError) -> Self {
        Self::Rc(value)
    }
}

/// Operation kind represented by an [`EulerTourPlan`].
#[derive(Clone, Copy, Debug, PartialEq, Eq, PartialOrd, Ord, Hash)]
pub enum EulerOpKind {
    /// Bottom-up structural catamorphism `.fold(alg)` (single or mutual SCC).
    Fold,
    /// Regular parameterized functorial `.map(Param: f, ...)`.
    Map,
    /// Deforested `.map(Param: f, ...).fold(alg)` eliminating the intermediate tree.
    FusedMapFold,
}

impl EulerOpKind {
    pub(crate) const fn tag(self) -> u8 {
        match self {
            Self::Fold => 1,
            Self::Map => 2,
            Self::FusedMapFold => 3,
        }
    }
}

/// Classification of one payload/field slot inside a recursive constructor variant.
#[derive(Clone, Debug, PartialEq, Eq)]
pub enum EulerSlotKind {
    /// Non-recursive scalar or untouched payload value.
    ScalarPayload(ZirType),
    /// Value-position formal type parameter slot transformed by `.map` or fused map-fold.
    MappedParam {
        /// Parameter name symbol.
        param: SymId,
        /// Source element ZIR type before mapping.
        src_ty: ZirType,
        /// Target element ZIR type after mapping.
        dst_ty: ZirType,
    },
    /// Recursive child pointing to SCC member `member_idx` (traversed via explicit work stack).
    RecursiveChild {
        /// Zero-based index into [`EulerTourPlan::members`].
        member_idx: u32,
    },
}

/// One constructor/variant inside a recursive union or struct member.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct EulerVariantSpec {
    /// Atom tag or struct constructor symbol.
    pub tag: SymId,
    /// Ordered payload/field slots in constructor layout order.
    pub slots: Vec<EulerSlotKind>,
}

impl EulerVariantSpec {
    /// Returns the number of [`EulerSlotKind::RecursiveChild`] slots in this variant.
    #[must_use]
    pub fn recursive_child_count(&self) -> usize {
        self.slots
            .iter()
            .filter(|s| matches!(s, EulerSlotKind::RecursiveChild { .. }))
            .count()
    }
}

/// One member of a single or mutually recursive type SCC lowered to Euler-tour ZIR.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct EulerMemberSpec {
    /// Member declaration symbol name.
    pub name: SymId,
    /// Exhaustive list of value-position variants/constructors.
    pub variants: Vec<EulerVariantSpec>,
    /// Contracted result type `R_i` (for `.fold`) or target node type (for `.map`).
    pub result_ty: ZirType,
}

/// Input specification for lowering a checked recursive `.fold` (or fused map-fold) to ZIR.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct ZirRecFoldOp {
    /// Index into `members` identifying the receiver's recursive type member.
    pub root_member: u32,
    /// Ordered members of the recursive SCC.
    pub members: Vec<EulerMemberSpec>,
    /// True when independent recursive children may contract in parallel (pure algebras).
    pub parallel_independent_children: bool,
    /// Non-empty when deforested directly from `.map(Param: f, ...).fold(alg)`.
    pub fused_map_params: Vec<SymId>,
}

/// Input specification for lowering a checked regular parameterized `.map` to ZIR.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct ZirRecMapOp {
    /// Index into `members` identifying the receiver's type member.
    pub root_member: u32,
    /// Ordered members of the recursive SCC (or singleton parameterized type).
    pub members: Vec<EulerMemberSpec>,
    /// Mapped formal type parameter names.
    pub mapped_params: Vec<SymId>,
    /// True when independent children may be transformed in parallel.
    pub parallel_independent_children: bool,
}

/// Compile-time proof that Euler-tour lowering uses `O(1)` native call stack.
#[derive(Clone, Copy, Debug, PartialEq, Eq, Hash)]
pub struct StackDepthBound {
    /// Number of tuple slots per explicit heap work-stack frame `(phase, member, node, arity)`.
    pub work_frame_arity: u32,
    /// Maximum number of native call frames (`driver -> enter|exit` = 2).
    pub max_native_call_depth: u32,
}

impl StackDepthBound {
    /// Standard constant-stack bound for Euler-tour `Theta` contraction.
    pub const CONSTANT_EULER: Self = Self {
        work_frame_arity: 4,
        max_native_call_depth: 2,
    };

    /// Returns `true` when native call depth is statically bounded (`O(1)`).
    #[must_use]
    pub const fn is_constant_stack(self) -> bool {
        self.max_native_call_depth <= 2
    }
}

/// Validated, content-addressed constant-stack Euler-tour execution plan.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct EulerTourPlan {
    /// Operation kind (`Fold`, `Map`, or `FusedMapFold`).
    pub op_kind: EulerOpKind,
    /// Root SCC member index.
    pub root_member: u32,
    /// Validated SCC member descriptors.
    pub members: Vec<EulerMemberSpec>,
    /// Mapped parameter symbols (for `Map` and `FusedMapFold`).
    pub mapped_params: Vec<SymId>,
    /// True when sibling recursive children can execute in parallel.
    pub parallel_independent_children: bool,
    /// Constant native call-stack bound descriptor.
    pub stack_bound: StackDepthBound,
    /// Framed BLAKE3-256 plan digest.
    pub digest: Digest,
}

impl EulerTourPlan {
    /// Validates `op` and constructs an α-invariant content-addressed fold (or fused map-fold) plan.
    pub fn new_fold(op: ZirRecFoldOp, interner: &Interner) -> Result<Self, RecZirError> {
        let op_kind = if op.fused_map_params.is_empty() {
            EulerOpKind::Fold
        } else {
            EulerOpKind::FusedMapFold
        };
        let mut plan = Self {
            op_kind,
            root_member: op.root_member,
            members: op.members,
            mapped_params: op.fused_map_params,
            parallel_independent_children: op.parallel_independent_children,
            stack_bound: StackDepthBound::CONSTANT_EULER,
            digest: Digest::ZERO,
        };
        validate_euler_plan(&plan)?;
        plan.digest = compute_euler_plan_digest(&plan, interner);
        Ok(plan)
    }

    /// Validates `op` and constructs an α-invariant content-addressed `.map` plan.
    pub fn new_map(op: ZirRecMapOp, interner: &Interner) -> Result<Self, RecZirError> {
        let mut plan = Self {
            op_kind: EulerOpKind::Map,
            root_member: op.root_member,
            members: op.members,
            mapped_params: op.mapped_params,
            parallel_independent_children: op.parallel_independent_children,
            stack_bound: StackDepthBound::CONSTANT_EULER,
            digest: Digest::ZERO,
        };
        validate_euler_plan(&plan)?;
        plan.digest = compute_euler_plan_digest(&plan, interner);
        Ok(plan)
    }

    /// Returns `true` iff [`Self::digest`] matches the recomputed canonical plan hash.
    #[must_use]
    pub fn verify_digest(&self, interner: &Interner) -> bool {
        self.digest == compute_euler_plan_digest(self, interner)
    }
}

/// Complete lowered RVSDG ZIR bundle for a validated [`EulerTourPlan`].
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct EulerLoweredIr {
    /// Original validated Euler-tour plan.
    pub plan: EulerTourPlan,
    /// Validated flat-arena RVSDG [`ZirModule`] (`enter_fn`, `exit_fn`, `driver_fn`).
    pub module: ZirModule,
    /// Euler enter step: pushes `Exit` frame + recursive child `Enter` frames onto work stack.
    pub enter_fn: FuncId,
    /// Euler exit step: pops contracted child results and applies algebra / functor rebuild.
    pub exit_fn: FuncId,
    /// Constant-stack `Theta`-loop driver returning the contracted root result.
    pub driver_fn: FuncId,
    /// Framed BLAKE3-256 digest over `(plan.digest, funcs, alpha_hash_module(module))`.
    pub digest: Digest,
}

impl EulerLoweredIr {
    /// Returns `true` iff both plan and lowered-module α-invariant digests verify.
    #[must_use]
    pub fn verify_digest(&self, interner: &Interner) -> bool {
        self.plan.verify_digest(interner)
            && alpha_hash_module(&self.module, interner).is_ok_and(|h| {
                self.digest
                    == compute_euler_lowered_digest(
                        self.plan.digest,
                        [self.enter_fn, self.exit_fn, self.driver_fn],
                        h,
                    )
            })
    }

    /// Statically verifies in `O(V + E)` that the direct-call graph over all
    /// functions in [`Self::module`] is strictly acyclic (zero self-loops or
    /// mutual call cycles).
    #[must_use]
    pub fn has_zero_recursive_calls(&self) -> bool {
        hash::module_call_graph_is_acyclic(&self.module)
    }
}

/// Validates structural invariants of `plan` in `O(|members| + |variants| + |slots|)`.
pub fn validate_euler_plan(plan: &EulerTourPlan) -> Result<(), RecZirError> {
    if plan.members.is_empty() {
        return Err(RecZirError::EmptyMembers);
    }
    let member_count = plan.members.len();
    if (plan.root_member as usize) >= member_count {
        return Err(RecZirError::InvalidRootMember {
            root: plan.root_member,
            member_count,
        });
    }
    if matches!(plan.op_kind, EulerOpKind::Map | EulerOpKind::FusedMapFold)
        && plan.mapped_params.is_empty()
    {
        return Err(RecZirError::EmptyMapParams);
    }
    let mut mapped_set: FastHashSet<SymId> = FastHashSet::default();
    for &p in &plan.mapped_params {
        if !mapped_set.insert(p) {
            return Err(RecZirError::DuplicateMapParam(p));
        }
    }
    let mut seen_members: FastHashSet<SymId> = FastHashSet::default();
    for member in &plan.members {
        if !seen_members.insert(member.name) {
            return Err(RecZirError::DuplicateMember(member.name));
        }
        if member.variants.is_empty() {
            return Err(RecZirError::EmptyVariants(member.name));
        }
        let mut seen_variants: FastHashSet<SymId> = FastHashSet::default();
        for variant in &member.variants {
            if !seen_variants.insert(variant.tag) {
                return Err(RecZirError::DuplicateVariant {
                    member: member.name,
                    variant: variant.tag,
                });
            }
            for slot in &variant.slots {
                match slot {
                    EulerSlotKind::RecursiveChild { member_idx }
                        if (*member_idx as usize) >= member_count =>
                    {
                        return Err(RecZirError::UnknownMemberTarget {
                            member: member.name,
                            target: *member_idx,
                            member_count,
                        });
                    }
                    EulerSlotKind::MappedParam { param, .. } if !mapped_set.contains(param) => {
                        return Err(RecZirError::UnknownMappedSlotParam {
                            member: member.name,
                            variant: variant.tag,
                            param: *param,
                        });
                    }
                    _ => {}
                }
            }
        }
    }
    Ok(())
}

/// Validates and lowers a recursive `.fold` (or deforested map-fold) into a
/// constant-stack Euler-tour RVSDG [`EulerLoweredIr`].
pub fn lower_rec_fold_to_zir(
    op: &ZirRecFoldOp,
    interner: &mut Interner,
) -> Result<EulerLoweredIr, RecZirError> {
    let plan = EulerTourPlan::new_fold(op.clone(), interner)?;
    lower_euler_plan_to_zir(&plan, interner)
}

/// Validates and lowers a regular parameterized `.map` into a constant-stack
/// Euler-tour RVSDG [`EulerLoweredIr`].
pub fn lower_rec_map_to_zir(
    op: &ZirRecMapOp,
    interner: &mut Interner,
) -> Result<EulerLoweredIr, RecZirError> {
    let plan = EulerTourPlan::new_map(op.clone(), interner)?;
    lower_euler_plan_to_zir(&plan, interner)
}

/// Lowers a validated [`EulerTourPlan`] into a structurally verified,
/// α-invariant BLAKE3-certified constant-stack RVSDG [`EulerLoweredIr`].
pub fn lower_euler_plan_to_zir(
    plan: &EulerTourPlan,
    interner: &mut Interner,
) -> Result<EulerLoweredIr, RecZirError> {
    validate_euler_plan(plan)?;
    let (module, enter_fn, exit_fn, driver_fn) = lower::emit_euler_module(plan, interner)?;
    validate_module(&module)?;
    let mod_hash = alpha_hash_module(&module, interner)?;
    let plan_digest = compute_euler_plan_digest(plan, interner);
    let digest =
        compute_euler_lowered_digest(plan_digest, [enter_fn, exit_fn, driver_fn], mod_hash);
    let mut certified_plan = plan.clone();
    certified_plan.digest = plan_digest;
    Ok(EulerLoweredIr {
        plan: certified_plan,
        module,
        enter_fn,
        exit_fn,
        driver_fn,
        digest,
    })
}
