//! Extended tropical/bottleneck `(kind: Int, val: Scalar)` ZIR lowering,
//! IEEE 754-2019 NaN-propagating and signed-zero-ordered float `minimum`/`maximum`,
//! and lifted monoid identity emission for [`crate::scan_lower`].

use zed_num::{CanonF32, CanonF64, Int};
use zed_span::Span;

use crate::builder::ParamSpec;
use crate::facts::{EdgeFact, ZirType};
use crate::ir::{ConstVal, PrimOp, RegionId, RegionKind, ValueId};
use crate::scan::{
    AssociativeCombiner, AtomicCombiner, ScanIdentity, ScanPlan, ScanScalarCarrier, ScanSemiring,
};
use crate::scan_lower_driver::ScanEmitter;
use crate::scan_lower_ops::emit_semiring_const;

pub(crate) fn scalar_zir_type(carrier: ScanScalarCarrier) -> ZirType {
    match carrier {
        ScanScalarCarrier::Int => ZirType::Int,
        ScanScalarCarrier::Rat => ZirType::Rat,
        ScanScalarCarrier::Bool => ZirType::Bool,
        ScanScalarCarrier::F64 => ZirType::F64,
        ScanScalarCarrier::F32 => ZirType::F32,
        ScanScalarCarrier::Str => ZirType::Str,
        ScanScalarCarrier::Bytes => ZirType::Bytes,
        ScanScalarCarrier::Array => ZirType::Array(Box::new(ZirType::Unknown)),
    }
}

pub(crate) fn atomic_state_type(atom: AtomicCombiner) -> ZirType {
    match atom {
        AtomicCombiner::DirectMonoid { carrier, .. }
        | AtomicCombiner::AffineLinear { carrier, .. }
        | AtomicCombiner::SequentialFallback { carrier } => scalar_zir_type(carrier),
        AtomicCombiner::MatrixAffine { carrier, dim, .. } => {
            ZirType::Tuple(vec![scalar_zir_type(carrier); dim as usize])
        }
        AtomicCombiner::FiniteStateMap { .. } => ZirType::Int,
    }
}

pub(crate) fn atomic_lifted_type(atom: AtomicCombiner) -> ZirType {
    match atom {
        AtomicCombiner::DirectMonoid { carrier, .. }
        | AtomicCombiner::SequentialFallback { carrier } => scalar_zir_type(carrier),
        AtomicCombiner::AffineLinear { semiring, carrier } => {
            let s = semiring_entry_type(semiring, carrier);
            ZirType::Tuple(vec![s.clone(), s])
        }
        AtomicCombiner::MatrixAffine {
            semiring, carrier, ..
        } => ZirType::Array(Box::new(semiring_entry_type(semiring, carrier))),
        AtomicCombiner::FiniteStateMap { .. } => ZirType::Array(Box::new(ZirType::Int)),
    }
}

pub(crate) fn combiner_state_type(comb: &AssociativeCombiner) -> ZirType {
    match comb {
        AssociativeCombiner::Single(atom) => atomic_state_type(*atom),
        AssociativeCombiner::Tupled(slots) => ZirType::Tuple(
            slots
                .iter()
                .map(|s| atomic_state_type(s.combiner))
                .collect(),
        ),
    }
}

pub(crate) fn combiner_lifted_type(comb: &AssociativeCombiner) -> ZirType {
    match comb {
        AssociativeCombiner::Single(atom) => atomic_lifted_type(*atom),
        AssociativeCombiner::Tupled(slots) => ZirType::Tuple(
            slots
                .iter()
                .map(|s| atomic_lifted_type(s.combiner))
                .collect(),
        ),
    }
}

/// Returns `true` iff `(semiring, carrier)` requires an explicit extended
/// `(kind: Int, val: Scalar)` representation (`-1 = -inf`, `0 = finite`, `+1 = +inf`).
pub(crate) const fn uses_extended_carrier(
    semiring: ScanSemiring,
    carrier: ScanScalarCarrier,
) -> bool {
    matches!(
        (semiring, carrier),
        (
            ScanSemiring::MaxAdd | ScanSemiring::MinAdd | ScanSemiring::MaxMin,
            ScanScalarCarrier::Int | ScanScalarCarrier::Rat
        )
    )
}

/// Returns the ZIR type of one lifted semiring entry (`(Int, Scalar)` for tropical/bottleneck
/// exact carriers, or `Scalar` otherwise).
pub(crate) fn semiring_entry_type(semiring: ScanSemiring, carrier: ScanScalarCarrier) -> ZirType {
    if uses_extended_carrier(semiring, carrier) {
        ZirType::Tuple(vec![ZirType::Int, scalar_zir_type(carrier)])
    } else {
        scalar_zir_type(carrier)
    }
}

pub(crate) fn emit_gamma_select(
    e: &mut ScanEmitter,
    region: RegionId,
    pred: ValueId,
    on_true: ValueId,
    on_false: ValueId,
    fact: &EdgeFact,
    span: Span,
) -> ValueId {
    let specs = [ParamSpec::new(fact.clone()), ParamSpec::new(fact.clone())];
    let (br_false, pf) = e.create_region(RegionKind::GammaBranch, &specs);
    e.set_region_results(br_false, &[pf[1]]);
    let (br_true, pt) = e.create_region(RegionKind::GammaBranch, &specs);
    e.set_region_results(br_true, &[pt[0]]);
    let outs = e.emit_gamma(
        region,
        pred,
        &[on_true, on_false],
        &[br_false, br_true],
        std::slice::from_ref(fact),
        span,
    );
    outs[0]
}

/// Emits IEEE 754-2019 `minimum` / `maximum` over `F64` / `F32` (NaN-propagating,
/// `-0.0 < +0.0`, commutative and bit-for-bit associative).
pub(crate) fn emit_float_extremum(
    e: &mut ScanEmitter,
    region: RegionId,
    carrier: ScanScalarCarrier,
    lhs: ValueId,
    rhs: ValueId,
    pick_min: bool,
    span: Span,
) -> ValueId {
    let f = EdgeFact::typed(scalar_zir_type(carrier));
    let bf = EdgeFact::typed(ZirType::Bool);
    let zero_cv = if carrier == ScanScalarCarrier::F32 {
        ConstVal::F32(CanonF32::new(0.0))
    } else {
        ConstVal::F64(CanonF64::new(0.0))
    };
    let zero = e.emit_const(region, zero_cv, f.clone(), span);
    let lhs_nan = e.emit_prim(region, PrimOp::Ne, &[lhs, lhs], bf.clone(), span);
    let rhs_nan = e.emit_prim(region, PrimOp::Ne, &[rhs, rhs], bf.clone(), span);
    let lhs_z = e.emit_prim(region, PrimOp::Eq, &[lhs, zero], bf.clone(), span);
    let rhs_z = e.emit_prim(region, PrimOp::Eq, &[rhs, zero], bf.clone(), span);
    let both_z = e.emit_prim(region, PrimOp::And, &[lhs_z, rhs_z], bf.clone(), span);
    let zero_res = if pick_min {
        let nl = e.emit_prim(region, PrimOp::Neg, &[lhs], f.clone(), span);
        let nr = e.emit_prim(region, PrimOp::Neg, &[rhs], f.clone(), span);
        let sum = e.emit_prim(region, PrimOp::Add, &[nl, nr], f.clone(), span);
        e.emit_prim(region, PrimOp::Neg, &[sum], f.clone(), span)
    } else {
        e.emit_prim(region, PrimOp::Add, &[lhs, rhs], f.clone(), span)
    };
    let cmp_op = if pick_min { PrimOp::Lt } else { PrimOp::Gt };
    let cmp = e.emit_prim(region, cmp_op, &[lhs, rhs], bf, span);
    let ord_res = emit_gamma_select(e, region, cmp, lhs, rhs, &f, span);
    let nz_res = emit_gamma_select(e, region, both_z, zero_res, ord_res, &f, span);
    let r_checked = emit_gamma_select(e, region, rhs_nan, rhs, nz_res, &f, span);
    emit_gamma_select(e, region, lhs_nan, lhs, r_checked, &f, span)
}

fn emit_ext_pair(
    e: &mut ScanEmitter,
    region: RegionId,
    carrier: ScanScalarCarrier,
    kind: i64,
    val: ValueId,
    span: Span,
) -> ValueId {
    let k = e.emit_const(
        region,
        ConstVal::Int(Int::from(kind)),
        EdgeFact::typed(ZirType::Int),
        span,
    );
    let fact = EdgeFact::typed(ZirType::Tuple(vec![ZirType::Int, scalar_zir_type(carrier)]));
    e.emit_prim(region, PrimOp::TupleMake, &[k, val], fact, span)
}

pub(crate) fn emit_semiring_finite(
    e: &mut ScanEmitter,
    region: RegionId,
    semiring: ScanSemiring,
    carrier: ScanScalarCarrier,
    val: ValueId,
    span: Span,
) -> ValueId {
    if uses_extended_carrier(semiring, carrier) {
        emit_ext_pair(e, region, carrier, 0, val, span)
    } else {
        val
    }
}

pub(crate) fn emit_semiring_zero(
    e: &mut ScanEmitter,
    region: RegionId,
    semiring: ScanSemiring,
    carrier: ScanScalarCarrier,
    span: Span,
) -> ValueId {
    let zero_s = emit_semiring_const(e, region, carrier, 0, span);
    if !uses_extended_carrier(semiring, carrier) {
        return zero_s;
    }
    let kind = if semiring == ScanSemiring::MinAdd {
        1
    } else {
        -1
    };
    emit_ext_pair(e, region, carrier, kind, zero_s, span)
}

pub(crate) fn emit_semiring_one(
    e: &mut ScanEmitter,
    region: RegionId,
    semiring: ScanSemiring,
    carrier: ScanScalarCarrier,
    span: Span,
) -> ValueId {
    if !uses_extended_carrier(semiring, carrier) {
        return emit_semiring_const(e, region, carrier, 1, span);
    }
    let zero_s = emit_semiring_const(e, region, carrier, 0, span);
    let kind = if semiring == ScanSemiring::MaxMin {
        1
    } else {
        0
    };
    emit_ext_pair(e, region, carrier, kind, zero_s, span)
}

pub(crate) fn emit_ext_extremum(
    e: &mut ScanEmitter,
    region: RegionId,
    carrier: ScanScalarCarrier,
    lhs: ValueId,
    rhs: ValueId,
    pick_min: bool,
    span: Span,
) -> ValueId {
    let int_f = EdgeFact::typed(ZirType::Int);
    let sf = EdgeFact::typed(scalar_zir_type(carrier));
    let bf = EdgeFact::typed(ZirType::Bool);
    let lk = e.emit_prim(region, PrimOp::TupleGet(0), &[lhs], int_f.clone(), span);
    let lv = e.emit_prim(region, PrimOp::TupleGet(1), &[lhs], sf.clone(), span);
    let rk = e.emit_prim(region, PrimOp::TupleGet(0), &[rhs], int_f, span);
    let rv = e.emit_prim(region, PrimOp::TupleGet(1), &[rhs], sf, span);
    let cmp_op = if pick_min { PrimOp::Lt } else { PrimOp::Gt };
    let k_cmp = e.emit_prim(region, cmp_op, &[lk, rk], bf.clone(), span);
    let k_eq = e.emit_prim(region, PrimOp::Eq, &[lk, rk], bf.clone(), span);
    let v_cmp = e.emit_prim(region, cmp_op, &[lv, rv], bf.clone(), span);
    let tie = e.emit_prim(region, PrimOp::And, &[k_eq, v_cmp], bf.clone(), span);
    let pick_lhs = e.emit_prim(region, PrimOp::Or, &[k_cmp, tie], bf, span);
    let ext_f = EdgeFact::typed(ZirType::Tuple(vec![ZirType::Int, scalar_zir_type(carrier)]));
    emit_gamma_select(e, region, pick_lhs, lhs, rhs, &ext_f, span)
}

pub(crate) fn emit_ext_add(
    e: &mut ScanEmitter,
    region: RegionId,
    carrier: ScanScalarCarrier,
    lhs: ValueId,
    rhs: ValueId,
    absorb_kind: i64,
    span: Span,
) -> ValueId {
    let int_f = EdgeFact::typed(ZirType::Int);
    let sf = EdgeFact::typed(scalar_zir_type(carrier));
    let bf = EdgeFact::typed(ZirType::Bool);
    let lk = e.emit_prim(region, PrimOp::TupleGet(0), &[lhs], int_f.clone(), span);
    let lv = e.emit_prim(region, PrimOp::TupleGet(1), &[lhs], sf.clone(), span);
    let rk = e.emit_prim(region, PrimOp::TupleGet(0), &[rhs], int_f.clone(), span);
    let rv = e.emit_prim(region, PrimOp::TupleGet(1), &[rhs], sf.clone(), span);
    let abs_c = e.emit_const(
        region,
        ConstVal::Int(Int::from(absorb_kind)),
        int_f.clone(),
        span,
    );
    let oth_c = e.emit_const(region, ConstVal::Int(Int::from(-absorb_kind)), int_f, span);
    let l_abs = e.emit_prim(region, PrimOp::Eq, &[lk, abs_c], bf.clone(), span);
    let r_abs = e.emit_prim(region, PrimOp::Eq, &[rk, abs_c], bf.clone(), span);
    let is_abs = e.emit_prim(region, PrimOp::Or, &[l_abs, r_abs], bf.clone(), span);
    let l_oth = e.emit_prim(region, PrimOp::Eq, &[lk, oth_c], bf.clone(), span);
    let r_oth = e.emit_prim(region, PrimOp::Eq, &[rk, oth_c], bf.clone(), span);
    let is_oth = e.emit_prim(region, PrimOp::Or, &[l_oth, r_oth], bf, span);
    let zero_s = emit_semiring_const(e, region, carrier, 0, span);
    let sum_v = e.emit_prim(region, PrimOp::Add, &[lv, rv], sf, span);
    let abs_pair = emit_ext_pair(e, region, carrier, absorb_kind, zero_s, span);
    let oth_pair = emit_ext_pair(e, region, carrier, -absorb_kind, zero_s, span);
    let fin_pair = emit_ext_pair(e, region, carrier, 0, sum_v, span);
    let ext_f = EdgeFact::typed(ZirType::Tuple(vec![ZirType::Int, scalar_zir_type(carrier)]));
    let non_abs = emit_gamma_select(e, region, is_oth, oth_pair, fin_pair, &ext_f, span);
    emit_gamma_select(e, region, is_abs, abs_pair, non_abs, &ext_f, span)
}

/// Emits the true lifted monoid identity element for `plan` without double-applying `seed`.
pub(crate) fn emit_lifted_identity(
    e: &mut ScanEmitter,
    region: RegionId,
    plan: &ScanPlan,
    seed: ValueId,
    span: Span,
) -> ValueId {
    match &plan.combiner {
        AssociativeCombiner::Single(atom) => {
            emit_atomic_lifted_identity(e, region, *atom, &plan.identity, seed, span)
        }
        AssociativeCombiner::Tupled(slots) => {
            let slot_ids: Vec<ValueId> = slots
                .iter()
                .map(|slot| {
                    let sf = EdgeFact::typed(atomic_state_type(slot.combiner));
                    let slot_seed =
                        e.emit_prim(region, PrimOp::TupleGet(slot.slot_index), &[seed], sf, span);
                    emit_atomic_lifted_identity(
                        e,
                        region,
                        slot.combiner,
                        &slot.identity,
                        slot_seed,
                        span,
                    )
                })
                .collect();
            let tf = EdgeFact::typed(combiner_lifted_type(&plan.combiner));
            e.emit_prim(region, PrimOp::TupleMake, &slot_ids, tf, span)
        }
    }
}

fn emit_atomic_lifted_identity(
    e: &mut ScanEmitter,
    region: RegionId,
    atom: AtomicCombiner,
    identity: &ScanIdentity,
    slot_seed: ValueId,
    span: Span,
) -> ValueId {
    match atom {
        AtomicCombiner::DirectMonoid { carrier, .. } => {
            emit_direct_monoid_identity(e, region, carrier, identity, slot_seed, span)
        }
        AtomicCombiner::AffineLinear { semiring, carrier } => {
            let one = emit_semiring_one(e, region, semiring, carrier, span);
            let zero = emit_semiring_zero(e, region, semiring, carrier, span);
            let tf = EdgeFact::typed(atomic_lifted_type(atom));
            e.emit_prim(region, PrimOp::TupleMake, &[one, zero], tf, span)
        }
        AtomicCombiner::MatrixAffine {
            semiring,
            carrier,
            dim,
        } => {
            let side = (dim as usize) + 1;
            let one = emit_semiring_one(e, region, semiring, carrier, span);
            let zero = emit_semiring_zero(e, region, semiring, carrier, span);
            let mut cells = Vec::with_capacity(side * side);
            for r in 0..side {
                for c in 0..side {
                    cells.push(if r == c { one } else { zero });
                }
            }
            let af = EdgeFact::typed(atomic_lifted_type(atom));
            e.emit_prim(region, PrimOp::ArrayMake, &cells, af, span)
        }
        AtomicCombiner::FiniteStateMap { states } => {
            let int_f = EdgeFact::typed(ZirType::Int);
            let entries: Vec<ValueId> = (0..states)
                .map(|s| e.emit_const(region, ConstVal::Int(Int::from(s)), int_f.clone(), span))
                .collect();
            let af = EdgeFact::typed(atomic_lifted_type(atom));
            e.emit_prim(region, PrimOp::ArrayMake, &entries, af, span)
        }
        AtomicCombiner::SequentialFallback { .. } => slot_seed,
    }
}

fn emit_direct_monoid_identity(
    e: &mut ScanEmitter,
    region: RegionId,
    carrier: ScanScalarCarrier,
    identity: &ScanIdentity,
    slot_seed: ValueId,
    span: Span,
) -> ValueId {
    if matches!(identity, ScanIdentity::NoIdentity) {
        return slot_seed;
    }
    if matches!(
        identity,
        ScanIdentity::FloatPosInf | ScanIdentity::FloatNegInf
    ) {
        let pos = *identity == ScanIdentity::FloatPosInf;
        let cv = if carrier == ScanScalarCarrier::F32 {
            ConstVal::F32(CanonF32::new(if pos {
                f32::INFINITY
            } else {
                f32::NEG_INFINITY
            }))
        } else {
            ConstVal::F64(CanonF64::new(if pos {
                f64::INFINITY
            } else {
                f64::NEG_INFINITY
            }))
        };
        return e.emit_const(region, cv, EdgeFact::typed(scalar_zir_type(carrier)), span);
    }
    let val = match identity {
        ScanIdentity::IntOne
        | ScanIdentity::RatOne
        | ScanIdentity::BoolTrue
        | ScanIdentity::FloatOne => 1,
        ScanIdentity::IntMinusOne => -1,
        _ => 0,
    };
    emit_semiring_const(e, region, carrier, val, span)
}
