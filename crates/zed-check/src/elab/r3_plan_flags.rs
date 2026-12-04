//! Shared operand-extraction and flag-encoding helpers for `R3-02b2`
//! sequence, prefix-scan, and join lowering across both RVSDG ZIR and
//! `zed-kernel` (ensuring identical contracts by construction).

use zed_intern::Interner;
use zed_syntax::ast::{AstArena, BinOp, CallArg, Expr, ExprId};
use zed_types::{TypeId, TypeNode};
use zed_zir::{
    AssociativeCombiner, AtomicCombiner, ScanDirection, ScanExecutionStrategy, ScanIdentity,
    ScanMonoidOp, ScanScalarCarrier, ScanSemiring,
};

use crate::elab::ArgSource;
use crate::env::TypedUnit;
use crate::join::{
    AbsenceTag, CheckedJoinPlan, DiffMode, NWayJoinKind, RangeAlgebraOp, RegionPolicy,
};
use crate::scan::CheckedScanPlan;

pub(crate) const SORT_FLAG_DESC: i64 = 1;
pub(crate) const SORT_FLAG_REVERSE_ONLY: i64 = 2;
pub(crate) const SORT_FLAG_HAS_KEY_FN: i64 = 4;

pub(crate) const SLICE_KEY_FLAG_DESC: i64 = 1;
pub(crate) const SLICE_KEY_FLAG_HAS_KEY_FN: i64 = 2;
pub(crate) const SLICE_KEY_FLAG_RANGE_ARG: i64 = 4;
pub(crate) const SLICE_KEY_FLAG_INCLUSIVE_HI: i64 = 8;
pub(crate) const SLICE_KEY_FLAG_KEY_FN_MAY_FAIL: i64 = 16;
pub(crate) const SLICE_KEY_FLAG_KEY_PROJ_IDENTITY: i64 = 32;

pub(crate) const JOIN3_FLAG_HAS_HANDLERS: i64 = 1024;
pub(crate) const JOIN3_FLAG_LEFT_SEMI: i64 = 2048;

pub(crate) const NWAY_MODE_JOIN_INNER: i64 = 0;
pub(crate) const NWAY_MODE_ZIP: i64 = 1;
pub(crate) const NWAY_MODE_INTERVAL_CLOSED: i64 = 2;
pub(crate) const NWAY_MODE_INTERVAL_HALF_OPEN: i64 = 3;
pub(crate) const NWAY_MODE_RANGE_UNION: i64 = 4;
pub(crate) const NWAY_MODE_RANGE_INTERSECT: i64 = 5;
pub(crate) const NWAY_MODE_RANGE_DIFF: i64 = 6;

/// Extracts `[receiver, args...]` for `MethodCall`, `[args...]` for `Call`,
/// and `[receiver]` for `Field`/`SafeField`.
pub(crate) fn extract_all_arg_sources(expr: &Expr) -> Vec<ArgSource> {
    match expr {
        Expr::MethodCall { receiver, args, .. } => {
            let mut out = Vec::with_capacity(args.len() + 1);
            out.push(ArgSource::Expr(*receiver));
            append_call_args(&mut out, args);
            out
        }
        Expr::Call { args, .. } => {
            let mut out = Vec::with_capacity(args.len());
            append_call_args(&mut out, args);
            out
        }
        Expr::Field { receiver, .. } | Expr::SafeField { receiver, .. } => {
            vec![ArgSource::Expr(*receiver)]
        }
        _ => Vec::new(),
    }
}

fn append_call_args(out: &mut Vec<ArgSource>, args: &[CallArg]) {
    for a in args {
        if let Some(e) = a.value {
            out.push(ArgSource::Expr(e));
        } else if let Some(sym) = a.label {
            out.push(ArgSource::Pun {
                sym,
                span: a.span,
                site: None,
            });
        }
    }
}

/// Inspects `eid`'s unique non-atom carrier in `typed.arena` in `O(1)` without cloning `TypeArena`.
fn pure_type_node<'a>(typed: &'a TypedUnit, eid: ExprId) -> Option<&'a TypeNode> {
    let root = typed.expr_type(eid)?;
    match typed.arena.get(root)? {
        TypeNode::Atom(_) | TypeNode::AtomPayload { .. } | TypeNode::Never => None,
        TypeNode::Union(members) => {
            let mut stack: Vec<TypeId> = members.to_vec();
            let mut found: Option<&'a TypeNode> = None;
            while let Some(tid) = stack.pop() {
                match typed.arena.get(tid)? {
                    TypeNode::Atom(_) | TypeNode::AtomPayload { .. } | TypeNode::Never => {}
                    TypeNode::Union(inner) => stack.extend(inner.iter().copied()),
                    other => {
                        if found.is_some() {
                            return None;
                        }
                        found = Some(other);
                    }
                }
            }
            found
        }
        other => Some(other),
    }
}

/// Returns `true` when `eid`'s pure (atom-stripped) type in `typed` is `TypeNode::Array`.
pub(crate) fn is_pure_array_expr(typed: &TypedUnit, eid: ExprId) -> bool {
    matches!(pure_type_node(typed, eid), Some(TypeNode::Array { .. }))
}

/// Returns `true` when `eid`'s pure (atom-stripped) type in `typed` is `TypeNode::Set`.
pub(crate) fn is_pure_set_expr(typed: &TypedUnit, eid: ExprId) -> bool {
    matches!(pure_type_node(typed, eid), Some(TypeNode::Set(_)))
}

/// Returns `true` when `eid`'s pure (atom-stripped) type in `typed` is `TypeNode::Fn`.
pub(crate) fn is_pure_fn_expr(typed: &TypedUnit, eid: ExprId) -> bool {
    matches!(pure_type_node(typed, eid), Some(TypeNode::Fn { .. }))
}

/// Returns the parameter count when `eid`'s pure (atom-stripped) type is `TypeNode::Fn`.
pub(crate) fn pure_fn_arity(typed: &TypedUnit, eid: ExprId) -> Option<usize> {
    match pure_type_node(typed, eid) {
        Some(TypeNode::Fn { params, .. }) => Some(params.len()),
        _ => None,
    }
}

/// Encodes `CheckedJoinPlan::Binary3` into the shared `i64` flags bitfield.
#[must_use]
pub(crate) fn encode_join3_flags(
    plan: &crate::join::Join3Plan,
    left_semi: bool,
    has_handlers: bool,
) -> i64 {
    let lp = encode_region_pol(plan.policy.left_only);
    let bp = encode_region_pol(plan.policy.both);
    let rp = encode_region_pol(plan.policy.right_only);
    let la = encode_abs_tag(plan.bounds.left_absence);
    let ra = encode_abs_tag(plan.bounds.right_absence);
    let mut flags = lp | (bp << 2) | (rp << 4) | (la << 6) | (ra << 8);
    if has_handlers {
        flags |= JOIN3_FLAG_HAS_HANDLERS;
    }
    if left_semi {
        flags |= JOIN3_FLAG_LEFT_SEMI;
    }
    flags
}

const fn encode_region_pol(pol: RegionPolicy) -> i64 {
    match pol {
        RegionPolicy::Drop => 0,
        RegionPolicy::Keep => 1,
        RegionPolicy::AssertEmpty => 2,
    }
}

const fn encode_abs_tag(tag: AbsenceTag) -> i64 {
    match tag {
        AbsenceTag::Omitted => 0,
        AbsenceTag::NoneAtom => 1,
        AbsenceTag::NotFoundAtom => 2,
    }
}

/// Encodes `DiffMode` into the shared `i64` mode tag.
#[must_use]
pub(crate) const fn encode_diff_mode(mode: DiffMode) -> i64 {
    match mode {
        DiffMode::Symmetric => 0,
        DiffMode::LeftOnly => 1,
        DiffMode::RightOnly => 2,
        DiffMode::AddedOrChanged => 3,
    }
}

/// Encodes `CheckedJoinPlan` n-way / interval / range-algebra mode tag.
#[must_use]
pub(crate) fn encode_nway_mode(plan: &CheckedJoinPlan) -> i64 {
    match plan {
        CheckedJoinPlan::NWay(nw) => match nw.kind {
            NWayJoinKind::Zip => NWAY_MODE_ZIP,
            _ => NWAY_MODE_JOIN_INNER,
        },
        CheckedJoinPlan::IntervalOverlap(iv) => {
            if iv.half_open {
                NWAY_MODE_INTERVAL_HALF_OPEN
            } else {
                NWAY_MODE_INTERVAL_CLOSED
            }
        }
        CheckedJoinPlan::RangeAlgebra { op, .. } => match op {
            RangeAlgebraOp::Union => NWAY_MODE_RANGE_UNION,
            RangeAlgebraOp::Intersect => NWAY_MODE_RANGE_INTERSECT,
            RangeAlgebraOp::Diff => NWAY_MODE_RANGE_DIFF,
        },
        _ => NWAY_MODE_JOIN_INNER,
    }
}

/// Computed lowering descriptor for a checked prefix scan.
#[derive(Clone, Copy)]
pub(crate) struct ScanLowerInfo {
    pub(crate) flags: i64,
    pub(crate) fast_op: i64,
    pub(crate) has_explicit_init: bool,
    pub(crate) synth_init: bool,
}

pub(crate) const PAR_SUMMARY_AFFINE_ADD_MUL: i64 = 1;
pub(crate) const PAR_SUMMARY_AFFINE_MAX_ADD: i64 = 2;
pub(crate) const PAR_SUMMARY_AFFINE_MIN_ADD: i64 = 3;
pub(crate) const PAR_SUMMARY_AFFINE_OR_AND: i64 = 4;
pub(crate) const PAR_SUMMARY_FSM_TABLE: i64 = 5;
pub(crate) const PAR_SUMMARY_TUPLE_AFFINE: i64 = 6;

/// Computes `PrefixScan` flags and whether `step_expr` can use a direct `fast_op`.
pub(crate) fn compute_scan_lower_info(
    ast: &AstArena,
    interner: &Interner,
    checked: &CheckedScanPlan,
    step_expr: Option<ExprId>,
    has_explicit_init: bool,
) -> ScanLowerInfo {
    let dir = match checked.plan.direction {
        ScanDirection::Inclusive => 0i64,
        ScanDirection::Exclusive => 1i64,
    };
    let strat = match checked.plan.strategy {
        ScanExecutionStrategy::SequentialLeftToRight => 0i64,
        ScanExecutionStrategy::CanonicalTreeScan => 1i64,
        ScanExecutionStrategy::BlellochParallel => 2i64,
    };
    let fast_op = detect_direct_fast_op(ast, interner, checked, step_expr);
    let synth_init = !has_explicit_init
        && checked.plan.direction == ScanDirection::Exclusive
        && has_state_carrier_identity(&checked.plan.identity);
    let has_init = has_explicit_init || synth_init;
    let allow_atom_acc = matches!(
        checked.plan.combiner,
        AssociativeCombiner::Single(AtomicCombiner::FiniteStateMap { .. })
    );
    let par_summary = detect_par_summary_flags(checked);
    let flags = dir
        | (strat << 2)
        | (i64::from(has_init) << 4)
        | (fast_op << 5)
        | (i64::from(allow_atom_acc) << 10)
        | par_summary;
    ScanLowerInfo {
        flags,
        fast_op,
        has_explicit_init,
        synth_init,
    }
}

fn detect_par_summary_flags(checked: &CheckedScanPlan) -> i64 {
    if checked.plan.strategy != ScanExecutionStrategy::BlellochParallel
        || !checked.plan.proof.associative
    {
        return 0;
    }
    match checked.plan.combiner {
        AssociativeCombiner::Single(AtomicCombiner::AffineLinear { semiring, carrier }) => {
            let kind = match (semiring, carrier) {
                (ScanSemiring::AddMul, ScanScalarCarrier::Int) => PAR_SUMMARY_AFFINE_ADD_MUL,
                (ScanSemiring::MaxAdd, ScanScalarCarrier::Int) => PAR_SUMMARY_AFFINE_MAX_ADD,
                (ScanSemiring::MinAdd, ScanScalarCarrier::Int) => PAR_SUMMARY_AFFINE_MIN_ADD,
                (ScanSemiring::OrAnd, ScanScalarCarrier::Bool) => PAR_SUMMARY_AFFINE_OR_AND,
                _ => 0,
            };
            kind << 11
        }
        AssociativeCombiner::Single(AtomicCombiner::MatrixAffine {
            semiring: ScanSemiring::AddMul,
            carrier: ScanScalarCarrier::Int,
            dim: dim @ 2..=4,
        }) => (PAR_SUMMARY_TUPLE_AFFINE << 11) | (i64::from(dim) << 15),
        AssociativeCombiner::Single(AtomicCombiner::FiniteStateMap { states })
            if (1..=64).contains(&states) =>
        {
            (PAR_SUMMARY_FSM_TABLE << 11) | (i64::from(states) << 15)
        }
        _ => 0,
    }
}

pub(super) fn detect_direct_fast_op(
    ast: &AstArena,
    interner: &Interner,
    checked: &CheckedScanPlan,
    step_expr: Option<ExprId>,
) -> i64 {
    let AssociativeCombiner::Single(AtomicCombiner::DirectMonoid { op, carrier }) =
        checked.plan.combiner
    else {
        return 0;
    };
    let Some(se) = step_expr else {
        return 0;
    };
    if !is_pure_direct_step_expr(ast, interner, se, op) {
        return 0;
    }
    match (op, carrier) {
        (ScanMonoidOp::Add, ScanScalarCarrier::Int) => 1,
        (ScanMonoidOp::Mul, ScanScalarCarrier::Int) => 2,
        (ScanMonoidOp::Min, ScanScalarCarrier::Int) => 3,
        (ScanMonoidOp::Max, ScanScalarCarrier::Int) => 4,
        (ScanMonoidOp::BitAnd, ScanScalarCarrier::Int) => 5,
        (ScanMonoidOp::BitOr, ScanScalarCarrier::Int) => 6,
        (ScanMonoidOp::BitXor, ScanScalarCarrier::Int) => 7,
        (ScanMonoidOp::And, ScanScalarCarrier::Bool) => 8,
        (ScanMonoidOp::Or, ScanScalarCarrier::Bool) => 9,
        (ScanMonoidOp::Xor, ScanScalarCarrier::Bool) => 10,
        (ScanMonoidOp::Add, ScanScalarCarrier::F64) => 11,
        (ScanMonoidOp::Mul, ScanScalarCarrier::F64) => 12,
        (ScanMonoidOp::Min, ScanScalarCarrier::F64) => 13,
        (ScanMonoidOp::Max, ScanScalarCarrier::F64) => 14,
        (ScanMonoidOp::Concat, ScanScalarCarrier::Str) => 15,
        _ => 0,
    }
}

fn is_pure_direct_step_expr(
    ast: &AstArena,
    interner: &Interner,
    se: ExprId,
    op: ScanMonoidOp,
) -> bool {
    match ast.expr(se) {
        Some(Expr::OpFunc(_)) => true,
        Some(Expr::Name(sym)) => {
            matches!(interner.resolve(*sym), Some("min" | "max"))
        }
        Some(Expr::Lambda { params, body }) if params.len() == 2 => {
            let (p0, p1) = (params[0].name, params[1].name);
            match ast.expr(*body) {
                Some(Expr::Binary { op: bop, lhs, rhs }) => {
                    binop_matches_scan_op(*bop, op) && is_param_pair(ast, *lhs, *rhs, p0, p1)
                }
                Some(Expr::Call { callee, args }) if args.len() == 2 => {
                    let cname = match ast.expr(*callee) {
                        Some(Expr::Name(s)) => interner.resolve(*s),
                        _ => None,
                    };
                    let ok_name = matches!(
                        (cname, op),
                        (Some("min"), ScanMonoidOp::Min) | (Some("max"), ScanMonoidOp::Max)
                    );
                    match (args[0].value, args[1].value) {
                        (Some(a), Some(b)) => ok_name && is_param_pair(ast, a, b, p0, p1),
                        _ => false,
                    }
                }
                _ => false,
            }
        }
        _ => false,
    }
}

fn is_param_pair(
    ast: &AstArena,
    lhs: ExprId,
    rhs: ExprId,
    p0: zed_intern::SymId,
    p1: zed_intern::SymId,
) -> bool {
    matches!(
        (ast.expr(lhs), ast.expr(rhs)),
        (Some(Expr::Name(a)), Some(Expr::Name(b))) if *a == p0 && *b == p1
    )
}

const fn binop_matches_scan_op(bop: BinOp, sop: ScanMonoidOp) -> bool {
    matches!(
        (bop, sop),
        (BinOp::Add, ScanMonoidOp::Add)
            | (BinOp::Mul, ScanMonoidOp::Mul)
            | (BinOp::And, ScanMonoidOp::And)
            | (BinOp::Or, ScanMonoidOp::Or)
            | (BinOp::Concat, ScanMonoidOp::Concat)
    )
}

/// Returns `true` iff `root` provides a direct state-carrier seed value
/// (excluding `NoIdentity` and lifted affine/matrix/FSM monoid identities).
fn has_state_carrier_identity(root: &ScanIdentity) -> bool {
    let mut stack = vec![root];
    while let Some(id) = stack.pop() {
        match id {
            ScanIdentity::NoIdentity
            | ScanIdentity::AffineIdentity(_)
            | ScanIdentity::MatrixIdentity { .. }
            | ScanIdentity::FsmIdentity { .. } => return false,
            ScanIdentity::Tuple(elems) => stack.extend(elems.iter()),
            _ => {}
        }
    }
    true
}
