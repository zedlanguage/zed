//! Atomic ZIR RVSDG emitters for scan lifting, associative combination, and
//! projection helpers used by [`crate::scan_lower`].

use zed_num::{CanonF32, CanonF64, Int, Rat};
use zed_span::Span;

use crate::facts::{EdgeFact, ZirType};
use crate::ir::{ConstVal, PrimOp, RegionId, ValueId};
use crate::scan::{AtomicCombiner, ScanMonoidOp, ScanScalarCarrier, ScanSemiring};
use crate::scan_lower_driver::ScanEmitter;
use crate::scan_lower_ext::{
    atomic_lifted_type, atomic_state_type, emit_ext_add, emit_ext_extremum, emit_float_extremum,
    emit_gamma_select, emit_semiring_finite, emit_semiring_one, emit_semiring_zero,
    scalar_zir_type, semiring_entry_type, uses_extended_carrier,
};

pub(crate) fn emit_semiring_const(
    e: &mut ScanEmitter,
    region: RegionId,
    carrier: ScanScalarCarrier,
    val: i64,
    span: Span,
) -> ValueId {
    let fact = EdgeFact::typed(scalar_zir_type(carrier));
    let cv = match carrier {
        ScanScalarCarrier::Int => ConstVal::Int(Int::from(val)),
        ScanScalarCarrier::Rat => ConstVal::Rat(Rat::from_int(Int::from(val))),
        ScanScalarCarrier::Bool => ConstVal::Bool(val != 0),
        ScanScalarCarrier::F64 => {
            ConstVal::F64(CanonF64::new(if val == 0 { -0.0 } else { val as f64 }))
        }
        ScanScalarCarrier::F32 => {
            ConstVal::F32(CanonF32::new(if val == 0 { -0.0 } else { val as f32 }))
        }
        ScanScalarCarrier::Str => ConstVal::Str(String::new()),
        ScanScalarCarrier::Bytes => ConstVal::Bytes(Vec::new()),
        ScanScalarCarrier::Array => {
            return e.emit_prim(region, PrimOp::ArrayMake, &[], fact, span);
        }
    };
    e.emit_const(region, cv, fact, span)
}

pub(crate) fn emit_select_extremum(
    e: &mut ScanEmitter,
    region: RegionId,
    carrier: ScanScalarCarrier,
    lhs: ValueId,
    rhs: ValueId,
    pick_min: bool,
    span: Span,
) -> ValueId {
    if matches!(carrier, ScanScalarCarrier::F64 | ScanScalarCarrier::F32) {
        return emit_float_extremum(e, region, carrier, lhs, rhs, pick_min, span);
    }
    let cmp_op = if pick_min { PrimOp::Lt } else { PrimOp::Gt };
    let pred = e.emit_prim(
        region,
        cmp_op,
        &[lhs, rhs],
        EdgeFact::typed(ZirType::Bool),
        span,
    );
    let f = EdgeFact::typed(scalar_zir_type(carrier));
    emit_gamma_select(e, region, pred, lhs, rhs, &f, span)
}

pub(crate) fn emit_monoid_op(
    e: &mut ScanEmitter,
    region: RegionId,
    op: ScanMonoidOp,
    carrier: ScanScalarCarrier,
    lhs: ValueId,
    rhs: ValueId,
    span: Span,
) -> ValueId {
    let ty = scalar_zir_type(carrier);
    let prim = match (op, carrier) {
        (ScanMonoidOp::Min, _) => {
            return emit_select_extremum(e, region, carrier, lhs, rhs, true, span);
        }
        (ScanMonoidOp::Max, _) => {
            return emit_select_extremum(e, region, carrier, lhs, rhs, false, span);
        }
        (ScanMonoidOp::Add, _) | (ScanMonoidOp::Concat, ScanScalarCarrier::Str) => PrimOp::Add,
        (ScanMonoidOp::Mul, _) => PrimOp::Mul,
        (ScanMonoidOp::And, _) => PrimOp::And,
        (ScanMonoidOp::Or, _) => PrimOp::Or,
        (ScanMonoidOp::Xor, _) => PrimOp::Xor,
        (ScanMonoidOp::BitAnd, _) => PrimOp::BitAnd,
        (ScanMonoidOp::BitOr, _) => PrimOp::BitOr,
        (ScanMonoidOp::BitXor, _) => PrimOp::BitXor,
        (ScanMonoidOp::Concat, ScanScalarCarrier::Bytes) => PrimOp::BytesConcat,
        (ScanMonoidOp::Concat, _) => PrimOp::ArrayConcat,
    };
    e.emit_prim(region, prim, &[lhs, rhs], EdgeFact::typed(ty), span)
}

pub(crate) fn emit_semiring_oplus(
    e: &mut ScanEmitter,
    region: RegionId,
    semiring: ScanSemiring,
    carrier: ScanScalarCarrier,
    lhs: ValueId,
    rhs: ValueId,
    span: Span,
) -> ValueId {
    if uses_extended_carrier(semiring, carrier) {
        let pick_min = semiring == ScanSemiring::MinAdd;
        return emit_ext_extremum(e, region, carrier, lhs, rhs, pick_min, span);
    }
    let op = match semiring {
        ScanSemiring::AddMul => ScanMonoidOp::Add,
        ScanSemiring::MaxAdd | ScanSemiring::MaxMin => ScanMonoidOp::Max,
        ScanSemiring::MinAdd => ScanMonoidOp::Min,
        ScanSemiring::OrAnd => ScanMonoidOp::Or,
    };
    emit_monoid_op(e, region, op, carrier, lhs, rhs, span)
}

pub(crate) fn emit_semiring_otimes(
    e: &mut ScanEmitter,
    region: RegionId,
    semiring: ScanSemiring,
    carrier: ScanScalarCarrier,
    lhs: ValueId,
    rhs: ValueId,
    span: Span,
) -> ValueId {
    if uses_extended_carrier(semiring, carrier) {
        return match semiring {
            ScanSemiring::MaxAdd => emit_ext_add(e, region, carrier, lhs, rhs, -1, span),
            ScanSemiring::MinAdd => emit_ext_add(e, region, carrier, lhs, rhs, 1, span),
            _ => emit_ext_extremum(e, region, carrier, lhs, rhs, true, span),
        };
    }
    let op = match semiring {
        ScanSemiring::AddMul => ScanMonoidOp::Mul,
        ScanSemiring::MaxAdd | ScanSemiring::MinAdd => ScanMonoidOp::Add,
        ScanSemiring::MaxMin => ScanMonoidOp::Min,
        ScanSemiring::OrAnd => ScanMonoidOp::And,
    };
    emit_monoid_op(e, region, op, carrier, lhs, rhs, span)
}

pub(crate) fn emit_atomic_lift(
    e: &mut ScanEmitter,
    region: RegionId,
    atom: AtomicCombiner,
    elem: ValueId,
    span: Span,
) -> ValueId {
    match atom {
        AtomicCombiner::DirectMonoid { .. } | AtomicCombiner::SequentialFallback { .. } => elem,
        AtomicCombiner::AffineLinear { semiring, carrier } => {
            let one = emit_semiring_one(e, region, semiring, carrier, span);
            let b = emit_semiring_finite(e, region, semiring, carrier, elem, span);
            let fact = EdgeFact::typed(atomic_lifted_type(atom));
            e.emit_prim(region, PrimOp::TupleMake, &[one, b], fact, span)
        }
        AtomicCombiner::MatrixAffine {
            semiring,
            carrier,
            dim,
        } => {
            let side = (dim as usize) + 1;
            let zero = emit_semiring_zero(e, region, semiring, carrier, span);
            let one = emit_semiring_one(e, region, semiring, carrier, span);
            let sf = EdgeFact::typed(scalar_zir_type(carrier));
            let mut cells = Vec::with_capacity(side * side);
            for r in 0..side {
                for c in 0..side {
                    if r == c {
                        cells.push(one);
                    } else if c + 1 == side && r < dim as usize {
                        let raw = e.emit_prim(
                            region,
                            PrimOp::TupleGet(r as u32),
                            &[elem],
                            sf.clone(),
                            span,
                        );
                        cells.push(emit_semiring_finite(
                            e, region, semiring, carrier, raw, span,
                        ));
                    } else {
                        cells.push(zero);
                    }
                }
            }
            let fact = EdgeFact::typed(atomic_lifted_type(atom));
            e.emit_prim(region, PrimOp::ArrayMake, &cells, fact, span)
        }
        AtomicCombiner::FiniteStateMap { states } => {
            let int_f = EdgeFact::typed(ZirType::Int);
            let st_c = e.emit_const(
                region,
                ConstVal::Int(Int::from(states.max(1))),
                int_f.clone(),
                span,
            );
            let entries: Vec<ValueId> = (0..states)
                .map(|s| {
                    let sc = e.emit_const(region, ConstVal::Int(Int::from(s)), int_f.clone(), span);
                    let sum = e.emit_prim(region, PrimOp::Add, &[sc, elem], int_f.clone(), span);
                    e.emit_prim(region, PrimOp::Mod, &[sum, st_c], int_f.clone(), span)
                })
                .collect();
            let fact = EdgeFact::typed(atomic_lifted_type(atom));
            e.emit_prim(region, PrimOp::ArrayMake, &entries, fact, span)
        }
    }
}

pub(crate) fn emit_atomic_combine(
    e: &mut ScanEmitter,
    region: RegionId,
    atom: AtomicCombiner,
    lhs: ValueId,
    rhs: ValueId,
    span: Span,
) -> ValueId {
    match atom {
        AtomicCombiner::DirectMonoid { op, carrier } => {
            emit_monoid_op(e, region, op, carrier, lhs, rhs, span)
        }
        AtomicCombiner::AffineLinear { semiring, carrier } => {
            let ef = EdgeFact::typed(semiring_entry_type(semiring, carrier));
            let a1 = e.emit_prim(region, PrimOp::TupleGet(0), &[lhs], ef.clone(), span);
            let b1 = e.emit_prim(region, PrimOp::TupleGet(1), &[lhs], ef.clone(), span);
            let a2 = e.emit_prim(region, PrimOp::TupleGet(0), &[rhs], ef.clone(), span);
            let b2 = e.emit_prim(region, PrimOp::TupleGet(1), &[rhs], ef, span);
            let a_out = emit_semiring_otimes(e, region, semiring, carrier, a2, a1, span);
            let a2_b1 = emit_semiring_otimes(e, region, semiring, carrier, a2, b1, span);
            let b_out = emit_semiring_oplus(e, region, semiring, carrier, a2_b1, b2, span);
            let tf = EdgeFact::typed(atomic_lifted_type(atom));
            e.emit_prim(region, PrimOp::TupleMake, &[a_out, b_out], tf, span)
        }
        AtomicCombiner::MatrixAffine {
            semiring,
            carrier,
            dim,
        } => emit_matrix_mul(
            e,
            region,
            semiring,
            carrier,
            (dim as usize) + 1,
            lhs,
            rhs,
            span,
        ),
        AtomicCombiner::FiniteStateMap { states } => {
            let int_f = EdgeFact::typed(ZirType::Int);
            let mut entries = Vec::with_capacity(states as usize);
            for s in 0..states {
                let idx = e.emit_const(region, ConstVal::Int(Int::from(s)), int_f.clone(), span);
                let mid = e.emit_prim(region, PrimOp::ArrayGet, &[lhs, idx], int_f.clone(), span);
                let dst = e.emit_prim(region, PrimOp::ArrayGet, &[rhs, mid], int_f.clone(), span);
                entries.push(dst);
            }
            let fact = EdgeFact::typed(atomic_lifted_type(atom));
            e.emit_prim(region, PrimOp::ArrayMake, &entries, fact, span)
        }
        AtomicCombiner::SequentialFallback { .. } => rhs,
    }
}

#[expect(
    clippy::too_many_arguments,
    reason = "matrix multiplication emitter requires emitter, region, semiring, carrier, side, operands, and span"
)]
fn emit_matrix_mul(
    e: &mut ScanEmitter,
    region: RegionId,
    semiring: ScanSemiring,
    carrier: ScanScalarCarrier,
    side: usize,
    first: ValueId,
    second: ValueId,
    span: Span,
) -> ValueId {
    let entry_ty = semiring_entry_type(semiring, carrier);
    let ef = EdgeFact::typed(entry_ty.clone());
    let int_f = EdgeFact::typed(ZirType::Int);
    let mut out_cells = Vec::with_capacity(side * side);
    for r in 0..side {
        for c in 0..side {
            let mut acc = emit_matrix_prod(
                e,
                region,
                semiring,
                carrier,
                (side, r, c, 0),
                first,
                second,
                &ef,
                &int_f,
                span,
            );
            for k in 1..side {
                let prod = emit_matrix_prod(
                    e,
                    region,
                    semiring,
                    carrier,
                    (side, r, c, k),
                    first,
                    second,
                    &ef,
                    &int_f,
                    span,
                );
                acc = emit_semiring_oplus(e, region, semiring, carrier, acc, prod, span);
            }
            out_cells.push(acc);
        }
    }
    let af = EdgeFact::typed(ZirType::Array(Box::new(entry_ty)));
    e.emit_prim(region, PrimOp::ArrayMake, &out_cells, af, span)
}

#[expect(
    clippy::too_many_arguments,
    reason = "matrix dot-product term emitter requires emitter, region, semiring, carrier, coordinates, operands, facts, and span"
)]
fn emit_matrix_prod(
    e: &mut ScanEmitter,
    region: RegionId,
    semiring: ScanSemiring,
    carrier: ScanScalarCarrier,
    coords: (usize, usize, usize, usize),
    first: ValueId,
    second: ValueId,
    sf: &EdgeFact,
    int_f: &EdgeFact,
    span: Span,
) -> ValueId {
    let (side, r, c, k) = coords;
    let idx_s = e.emit_const(
        region,
        ConstVal::Int(Int::from((r * side + k) as i64)),
        int_f.clone(),
        span,
    );
    let idx_f = e.emit_const(
        region,
        ConstVal::Int(Int::from((k * side + c) as i64)),
        int_f.clone(),
        span,
    );
    let sv = e.emit_prim(region, PrimOp::ArrayGet, &[second, idx_s], sf.clone(), span);
    let fv = e.emit_prim(region, PrimOp::ArrayGet, &[first, idx_f], sf.clone(), span);
    emit_semiring_otimes(e, region, semiring, carrier, sv, fv, span)
}

pub(crate) fn emit_atomic_project(
    e: &mut ScanEmitter,
    region: RegionId,
    atom: AtomicCombiner,
    seed: ValueId,
    lifted: ValueId,
    span: Span,
) -> ValueId {
    match atom {
        AtomicCombiner::DirectMonoid { op, carrier } => {
            emit_monoid_op(e, region, op, carrier, seed, lifted, span)
        }
        AtomicCombiner::AffineLinear { semiring, carrier } => {
            let ef = EdgeFact::typed(semiring_entry_type(semiring, carrier));
            let a = e.emit_prim(region, PrimOp::TupleGet(0), &[lifted], ef.clone(), span);
            let off = e.emit_prim(region, PrimOp::TupleGet(1), &[lifted], ef, span);
            let seed_e = emit_semiring_finite(e, region, semiring, carrier, seed, span);
            let scaled = emit_semiring_otimes(e, region, semiring, carrier, a, seed_e, span);
            let out_e = emit_semiring_oplus(e, region, semiring, carrier, scaled, off, span);
            if uses_extended_carrier(semiring, carrier) {
                e.emit_prim(
                    region,
                    PrimOp::TupleGet(1),
                    &[out_e],
                    EdgeFact::typed(scalar_zir_type(carrier)),
                    span,
                )
            } else {
                out_e
            }
        }
        AtomicCombiner::MatrixAffine {
            semiring,
            carrier,
            dim,
        } => emit_matrix_project(e, region, (semiring, carrier, dim), seed, lifted, span),
        AtomicCombiner::FiniteStateMap { .. } => e.emit_prim(
            region,
            PrimOp::ArrayGet,
            &[lifted, seed],
            EdgeFact::typed(ZirType::Int),
            span,
        ),
        AtomicCombiner::SequentialFallback { .. } => lifted,
    }
}

fn emit_matrix_project(
    e: &mut ScanEmitter,
    region: RegionId,
    mat: (ScanSemiring, ScanScalarCarrier, u8),
    seed: ValueId,
    lifted: ValueId,
    span: Span,
) -> ValueId {
    let (semiring, carrier, dim) = mat;
    let side = (dim as usize) + 1;
    let sf = EdgeFact::typed(scalar_zir_type(carrier));
    let ef = EdgeFact::typed(semiring_entry_type(semiring, carrier));
    let int_f = EdgeFact::typed(ZirType::Int);
    let ext = uses_extended_carrier(semiring, carrier);
    let mut vals = Vec::with_capacity(dim as usize);
    for r in 0..(dim as usize) {
        let tidx = e.emit_const(
            region,
            ConstVal::Int(Int::from((r * side + (dim as usize)) as i64)),
            int_f.clone(),
            span,
        );
        let mut acc = e.emit_prim(region, PrimOp::ArrayGet, &[lifted, tidx], ef.clone(), span);
        for c in 0..(dim as usize) {
            let midx = e.emit_const(
                region,
                ConstVal::Int(Int::from((r * side + c) as i64)),
                int_f.clone(),
                span,
            );
            let mv = e.emit_prim(region, PrimOp::ArrayGet, &[lifted, midx], ef.clone(), span);
            let sv_raw = e.emit_prim(
                region,
                PrimOp::TupleGet(c as u32),
                &[seed],
                sf.clone(),
                span,
            );
            let sv = emit_semiring_finite(e, region, semiring, carrier, sv_raw, span);
            let prod = emit_semiring_otimes(e, region, semiring, carrier, mv, sv, span);
            acc = emit_semiring_oplus(e, region, semiring, carrier, prod, acc, span);
        }
        let out_v = if ext {
            e.emit_prim(region, PrimOp::TupleGet(1), &[acc], sf.clone(), span)
        } else {
            acc
        };
        vals.push(out_v);
    }
    let atom = AtomicCombiner::MatrixAffine {
        semiring,
        carrier,
        dim,
    };
    e.emit_prim(
        region,
        PrimOp::TupleMake,
        &vals,
        EdgeFact::typed(atomic_state_type(atom)),
        span,
    )
}
