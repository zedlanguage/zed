//! Unit tests for §9.2 Phase 2 derived `PrimOp` desugaring and canonical comparison CSE.

#![forbid(unsafe_code)]

use std::error::Error;

use zed_intern::Interner;
use zed_num::Int;
use zed_span::Span;
use zed_zir::{
    ConstVal, DomainSummary, EdgeFact, IntInterval, ModuleBuilder, NodeKind, ParamSpec, PrimOp,
    Purity, ZirModule, ZirType,
};

use super::{PrimopDesugarP2Report, primop_desugar_p2, primop_desugar_p2_validated};

type Res = Result<(), Box<dyn Error>>;

fn sp() -> Span {
    Span::synthetic()
}
fn f_int() -> EdgeFact {
    EdgeFact::typed(ZirType::Int)
}
fn f_f64() -> EdgeFact {
    EdgeFact::typed(ZirType::F64)
}
fn f_bool() -> EdgeFact {
    EdgeFact::typed(ZirType::Bool)
}
fn f_str() -> EdgeFact {
    EdgeFact::typed(ZirType::Str)
}
fn f_bytes() -> EdgeFact {
    EdgeFact::typed(ZirType::Bytes)
}
fn f_arr_int() -> EdgeFact {
    EdgeFact::typed(ZirType::Array(Box::new(ZirType::Int)))
}
fn f_arr_str() -> EdgeFact {
    EdgeFact::typed(ZirType::Array(Box::new(ZirType::Str)))
}
fn f_range() -> EdgeFact {
    EdgeFact::typed(ZirType::Range(Box::new(ZirType::Int)))
}
fn p(fact: EdgeFact) -> ParamSpec {
    ParamSpec { name: None, fact }
}
fn dom_iv(lo: i64, hi: i64) -> EdgeFact {
    let mut f = f_int();
    f.domain = Some(DomainSummary::from_interval(IntInterval::closed(
        Int::from(lo),
        Int::from(hi),
    )));
    f
}
fn count_prim(m: &ZirModule, target: PrimOp) -> usize {
    let mut count = 0usize;
    for (_, n) in m.nodes.iter_enumerated() {
        if n.kind == NodeKind::Prim(target) {
            count += 1;
        }
    }
    count
}

#[test]
fn scalar_abs_neg_pow_and_identity_casts() -> Res {
    let mut interner = Interner::new();
    let mut b = ModuleBuilder::new();
    let params = [
        p(dom_iv(0, 100)),
        p(dom_iv(-50, 0)),
        p(f_int()),
        p(f_f64()),
        p(f_str()),
    ];
    let (fid, root, pv) = b.begin_function(interner.intern("scalar"), &params, true, sp())?;
    b.set_entry(fid);

    // Abs on non-negative domain -> forward; Abs on non-positive domain -> Neg.
    let (_, a_pos) = b.emit_prim(root, PrimOp::Abs, &[pv[0]], f_int(), sp())?;
    let (_, a_neg) = b.emit_prim(root, PrimOp::Abs, &[pv[1]], f_int(), sp())?;
    // Abs(Abs(x)) -> Abs(x); Abs(Neg(x)) -> Abs(x); Neg(Neg(x)) -> x.
    let (_, a_raw) = b.emit_prim(root, PrimOp::Abs, &[pv[2]], f_int(), sp())?;
    let (_, a_dup) = b.emit_prim(root, PrimOp::Abs, &[a_raw], f_int(), sp())?;
    let (_, neg1) = b.emit_prim(root, PrimOp::Neg, &[pv[2]], f_int(), sp())?;
    let (_, a_of_neg) = b.emit_prim(root, PrimOp::Abs, &[neg1], f_int(), sp())?;
    let (_, neg2) = b.emit_prim(root, PrimOp::Neg, &[neg1], f_int(), sp())?;
    // Pow(x, 1) -> x; Pow(x, 2) -> Mul(x, x); Pow(x, 3) untouched.
    let (_, c1) = b.emit_const(root, ConstVal::Int(Int::from(1)), f_int(), sp())?;
    let (_, c2) = b.emit_const(root, ConstVal::Int(Int::from(2)), f_int(), sp())?;
    let (_, c3) = b.emit_const(root, ConstVal::Int(Int::from(3)), f_int(), sp())?;
    let (_, p1) = b.emit_prim(root, PrimOp::Pow, &[pv[2], c1], f_int(), sp())?;
    let (_, p2) = b.emit_prim(root, PrimOp::Pow, &[pv[2], c2], f_int(), sp())?;
    let (_, p3) = b.emit_prim(root, PrimOp::Pow, &[pv[2], c3], f_int(), sp())?;
    // Identity casts.
    let (_, ci) = b.emit_prim(root, PrimOp::CastToInt, &[pv[2]], f_int(), sp())?;
    let (_, cf) = b.emit_prim(root, PrimOp::CastToF64, &[pv[3]], f_f64(), sp())?;
    let (_, cs) = b.emit_prim(root, PrimOp::CastToStr, &[pv[4]], f_str(), sp())?;

    let (_, s1) = b.emit_prim(root, PrimOp::Add, &[a_pos, a_neg], f_int(), sp())?;
    let (_, s2) = b.emit_prim(root, PrimOp::Add, &[a_dup, a_of_neg], f_int(), sp())?;
    let (_, s3) = b.emit_prim(root, PrimOp::Add, &[neg2, p1], f_int(), sp())?;
    let (_, s4) = b.emit_prim(root, PrimOp::Add, &[p2, p3], f_int(), sp())?;
    let (_, s5) = b.emit_prim(root, PrimOp::Add, &[ci, s1], f_int(), sp())?;
    let (_, s6) = b.emit_prim(root, PrimOp::Add, &[s2, s3], f_int(), sp())?;
    let (_, s7) = b.emit_prim(root, PrimOp::Add, &[s4, s5], f_int(), sp())?;
    let (_, s8) = b.emit_prim(root, PrimOp::Add, &[s6, s7], f_int(), sp())?;
    let (_, tuple) = b.emit_prim(
        root,
        PrimOp::TupleMake,
        &[s8, cf, cs],
        EdgeFact::typed(ZirType::Tuple(vec![
            ZirType::Int,
            ZirType::F64,
            ZirType::Str,
        ])),
        sp(),
    )?;
    b.set_region_results(root, &[tuple])?;
    let mut m = b.finish();

    let rep = primop_desugar_p2(&mut m)?;
    assert!(rep.changed());
    assert!(
        rep.scalar_desugared >= 10,
        "expected >=10 scalar rewrites: {rep:?}"
    );
    assert_eq!(
        count_prim(&m, PrimOp::Pow),
        1,
        "only Pow(x, 3) should remain"
    );
    assert_eq!(
        count_prim(&m, PrimOp::Mul),
        1,
        "Pow(x, 2) should become Mul"
    );
    assert_eq!(count_prim(&m, PrimOp::CastToInt), 0);
    assert_eq!(count_prim(&m, PrimOp::CastToF64), 0);
    assert_eq!(count_prim(&m, PrimOp::CastToStr), 0);
    Ok(())
}

#[test]
fn cmp_canonicalization_cse_and_float_nan_guard() -> Res {
    let mut interner = Interner::new();
    let mut b = ModuleBuilder::new();
    let params = [p(f_int()), p(f_int()), p(f_f64()), p(f_f64())];
    let (fid, root, pv) = b.begin_function(interner.intern("cmp"), &params, true, sp())?;
    b.set_entry(fid);

    // Gt(b, a) -> Lt(a, b) and duplicates Lt(a, b) -> CSE!
    let (_, lt1) = b.emit_prim(root, PrimOp::Lt, &[pv[0], pv[1]], f_bool(), sp())?;
    let (_, gt1) = b.emit_prim(root, PrimOp::Gt, &[pv[1], pv[0]], f_bool(), sp())?;
    // Ge(b, a) -> Le(a, b) and Not(Lt(a, b)) -> Le(b, a) on ints.
    let (_, ge1) = b.emit_prim(root, PrimOp::Ge, &[pv[1], pv[0]], f_bool(), sp())?;
    let (_, not_lt) = b.emit_prim(root, PrimOp::Not, &[lt1], f_bool(), sp())?;
    let (_, not_le) = b.emit_prim(root, PrimOp::Not, &[ge1], f_bool(), sp())?;
    // Commutative Eq(b, a) -> Eq(a, b), duplicates Eq(a, b) -> CSE; Not(Eq)->Ne, Not(Ne)->Eq.
    let (_, eq1) = b.emit_prim(root, PrimOp::Eq, &[pv[0], pv[1]], f_bool(), sp())?;
    let (_, eq2) = b.emit_prim(root, PrimOp::Eq, &[pv[1], pv[0]], f_bool(), sp())?;
    let (_, not_eq) = b.emit_prim(root, PrimOp::Not, &[eq1], f_bool(), sp())?;
    let (_, not_ne) = b.emit_prim(root, PrimOp::Not, &[not_eq], f_bool(), sp())?;
    // Float Not(Lt(fa, fb)) MUST NOT fold to Le(fb, fa) because of IEEE-754 NaN.
    let (_, flt) = b.emit_prim(root, PrimOp::Lt, &[pv[2], pv[3]], f_bool(), sp())?;
    let (_, not_flt) = b.emit_prim(root, PrimOp::Not, &[flt], f_bool(), sp())?;

    let (_, r1) = b.emit_prim(root, PrimOp::And, &[lt1, gt1], f_bool(), sp())?;
    let (_, r2) = b.emit_prim(root, PrimOp::And, &[ge1, not_lt], f_bool(), sp())?;
    let (_, r3) = b.emit_prim(root, PrimOp::And, &[not_le, eq2], f_bool(), sp())?;
    let (_, r4) = b.emit_prim(root, PrimOp::And, &[not_ne, not_flt], f_bool(), sp())?;
    let (_, r5) = b.emit_prim(root, PrimOp::And, &[r1, r2], f_bool(), sp())?;
    let (_, r6) = b.emit_prim(root, PrimOp::And, &[r3, r4], f_bool(), sp())?;
    let (_, out) = b.emit_prim(root, PrimOp::And, &[r5, r6], f_bool(), sp())?;
    b.set_region_results(root, &[out])?;
    let mut m = b.finish();

    let rep = primop_desugar_p2(&mut m)?;
    assert!(
        rep.cmp_canonicalized >= 7,
        "expected >=7 cmp rewrites: {rep:?}"
    );
    assert!(
        rep.cmp_cse_eliminated >= 2,
        "expected >=2 cmp CSE hits: {rep:?}"
    );
    assert_eq!(count_prim(&m, PrimOp::Gt), 0);
    assert_eq!(count_prim(&m, PrimOp::Ge), 0);
    assert_eq!(
        count_prim(&m, PrimOp::Not),
        1,
        "float Not(Lt) must stay Not"
    );
    Ok(())
}

#[test]
fn bool_and_bitwise_identities_and_involutions() -> Res {
    let mut interner = Interner::new();
    let mut b = ModuleBuilder::new();
    let params = [p(f_bool()), p(f_bool()), p(f_int())];
    let (fid, root, pv) = b.begin_function(interner.intern("bool_bit"), &params, true, sp())?;
    b.set_entry(fid);

    let (_, c_true) = b.emit_const(root, ConstVal::Bool(true), f_bool(), sp())?;
    let (_, c_false) = b.emit_const(root, ConstVal::Bool(false), f_bool(), sp())?;
    let (_, n1) = b.emit_prim(root, PrimOp::Not, &[pv[0]], f_bool(), sp())?;
    let (_, n2) = b.emit_prim(root, PrimOp::Not, &[n1], f_bool(), sp())?;
    let (_, a_t1) = b.emit_prim(root, PrimOp::And, &[c_true, pv[0]], f_bool(), sp())?;
    let (_, a_t2) = b.emit_prim(root, PrimOp::And, &[pv[1], c_true], f_bool(), sp())?;
    let (_, o_f1) = b.emit_prim(root, PrimOp::Or, &[c_false, pv[0]], f_bool(), sp())?;
    let (_, o_f2) = b.emit_prim(root, PrimOp::Or, &[pv[1], c_false], f_bool(), sp())?;
    let (_, x_f1) = b.emit_prim(root, PrimOp::Xor, &[c_false, pv[0]], f_bool(), sp())?;
    let (_, x_f2) = b.emit_prim(root, PrimOp::Xor, &[pv[1], c_false], f_bool(), sp())?;
    let (_, x_t1) = b.emit_prim(root, PrimOp::Xor, &[c_true, pv[0]], f_bool(), sp())?;
    let (_, x_t2) = b.emit_prim(root, PrimOp::Xor, &[pv[1], c_true], f_bool(), sp())?;
    let (_, x_ab) = b.emit_prim(root, PrimOp::Xor, &[pv[0], pv[1]], f_bool(), sp())?;

    let (_, bn1) = b.emit_prim(root, PrimOp::BitNot, &[pv[2]], f_int(), sp())?;
    let (_, bn2) = b.emit_prim(root, PrimOp::BitNot, &[bn1], f_int(), sp())?;
    let (_, ba) = b.emit_prim(root, PrimOp::BitAnd, &[pv[2], pv[2]], f_int(), sp())?;
    let (_, bo) = b.emit_prim(root, PrimOp::BitOr, &[pv[2], pv[2]], f_int(), sp())?;
    let (_, bx) = b.emit_prim(root, PrimOp::BitXor, &[pv[2], pv[2]], f_int(), sp())?;

    let (_, i1) = b.emit_prim(root, PrimOp::Add, &[bn2, ba], f_int(), sp())?;
    let (_, i2) = b.emit_prim(root, PrimOp::Add, &[bo, bx], f_int(), sp())?;
    let (_, i_out) = b.emit_prim(root, PrimOp::Add, &[i1, i2], f_int(), sp())?;
    let (_, b1) = b.emit_prim(root, PrimOp::And, &[n2, a_t1], f_bool(), sp())?;
    let (_, b2) = b.emit_prim(root, PrimOp::And, &[a_t2, o_f1], f_bool(), sp())?;
    let (_, b3) = b.emit_prim(root, PrimOp::And, &[o_f2, x_f1], f_bool(), sp())?;
    let (_, b4) = b.emit_prim(root, PrimOp::And, &[x_f2, x_t1], f_bool(), sp())?;
    let (_, b5) = b.emit_prim(root, PrimOp::And, &[x_t2, x_ab], f_bool(), sp())?;
    let (_, b6) = b.emit_prim(root, PrimOp::And, &[b1, b2], f_bool(), sp())?;
    let (_, b7) = b.emit_prim(root, PrimOp::And, &[b3, b4], f_bool(), sp())?;
    let (_, b8) = b.emit_prim(root, PrimOp::And, &[b6, b7], f_bool(), sp())?;
    let (_, b_out) = b.emit_prim(root, PrimOp::And, &[b8, b5], f_bool(), sp())?;
    let (_, tup) = b.emit_prim(
        root,
        PrimOp::TupleMake,
        &[b_out, i_out],
        EdgeFact::typed(ZirType::Tuple(vec![ZirType::Bool, ZirType::Int])),
        sp(),
    )?;
    b.set_region_results(root, &[tup])?;
    let mut m = b.finish();

    let rep = primop_desugar_p2(&mut m)?;
    assert!(
        rep.bool_bit_desugared >= 14,
        "expected >=14 bool/bit rewrites: {rep:?}"
    );
    assert_eq!(
        count_prim(&m, PrimOp::Xor),
        0,
        "all Bool Xor ops should desugar"
    );
    assert_eq!(count_prim(&m, PrimOp::BitAnd), 0);
    assert_eq!(count_prim(&m, PrimOp::BitOr), 0);
    assert_eq!(count_prim(&m, PrimOp::BitXor), 0);
    Ok(())
}

#[test]
fn collection_and_string_desugaring() -> Res {
    let mut interner = Interner::new();
    let mut b = ModuleBuilder::new();
    let params = [p(f_str()), p(f_arr_int()), p(f_bytes())];
    let (fid, root, pv) = b.begin_function(interner.intern("coll_str"), &params, true, sp())?;
    b.set_entry(fid);

    // BytesLen(StrBytes(s)) -> StrByteLen(s)
    let (_, sb) = b.emit_prim(root, PrimOp::StrBytes, &[pv[0]], f_bytes(), sp())?;
    let (_, bl_sb) = b.emit_prim(root, PrimOp::BytesLen, &[sb], f_int(), sp())?;
    // BytesLen(BytesMake([1, 2])) -> 2; ArrayLen(ArrayMake([1, 2, 3])) -> 3.
    let (_, c1) = b.emit_const(root, ConstVal::Int(Int::from(1)), f_int(), sp())?;
    let (_, c2) = b.emit_const(root, ConstVal::Int(Int::from(2)), f_int(), sp())?;
    let (_, bm) = b.emit_prim(root, PrimOp::BytesMake, &[c1, c2], f_bytes(), sp())?;
    let (_, bl_bm) = b.emit_prim(root, PrimOp::BytesLen, &[bm], f_int(), sp())?;
    let (_, am) = b.emit_prim(root, PrimOp::ArrayMake, &[c1, c2, c1], f_arr_int(), sp())?;
    let (_, al_am) = b.emit_prim(root, PrimOp::ArrayLen, &[am], f_int(), sp())?;
    // StrByteLen & StrLen on UTF-8 literal.
    let (_, lit_s) = b.emit_const(root, ConstVal::Str("éa".into()), f_str(), sp())?;
    let (_, sbl) = b.emit_prim(root, PrimOp::StrByteLen, &[lit_s], f_int(), sp())?;
    let (_, sl) = b.emit_prim(root, PrimOp::StrLen, &[lit_s], f_int(), sp())?;
    // StrJoin on empty & single-element ArrayMake.
    let (_, sep) = b.emit_const(root, ConstVal::Str(",".into()), f_str(), sp())?;
    let (_, empty_sa) = b.emit_prim(root, PrimOp::ArrayMake, &[], f_arr_str(), sp())?;
    let (_, single_sa) = b.emit_prim(root, PrimOp::ArrayMake, &[pv[0]], f_arr_str(), sp())?;
    let (_, j0) = b.emit_prim(root, PrimOp::StrJoin, &[empty_sa, sep], f_str(), sp())?;
    let (_, j1) = b.emit_prim(root, PrimOp::StrJoin, &[single_sa, sep], f_str(), sp())?;
    // Empty ArrayConcat & BytesConcat identities (both sides).
    let (_, empty_a) = b.emit_prim(root, PrimOp::ArrayMake, &[], f_arr_int(), sp())?;
    let (_, ac_l) = b.emit_prim(
        root,
        PrimOp::ArrayConcat,
        &[empty_a, pv[1]],
        f_arr_int(),
        sp(),
    )?;
    let (_, ac_r) = b.emit_prim(
        root,
        PrimOp::ArrayConcat,
        &[ac_l, empty_a],
        f_arr_int(),
        sp(),
    )?;
    let (_, empty_b) = b.emit_prim(root, PrimOp::BytesMake, &[], f_bytes(), sp())?;
    let (_, bc_l) = b.emit_prim(
        root,
        PrimOp::BytesConcat,
        &[empty_b, pv[2]],
        f_bytes(),
        sp(),
    )?;
    let (_, bc_r) = b.emit_prim(root, PrimOp::BytesConcat, &[bc_l, empty_b], f_bytes(), sp())?;
    // RangeLen on inclusive, exclusive, and empty (hi < lo) constant RangeMake.
    let (_, c5) = b.emit_const(root, ConstVal::Int(Int::from(5)), f_int(), sp())?;
    let (_, r_ex) = b.emit_prim(
        root,
        PrimOp::RangeMake { inclusive: false },
        &[c1, c5],
        f_range(),
        sp(),
    )?;
    let (_, r_in) = b.emit_prim(
        root,
        PrimOp::RangeMake { inclusive: true },
        &[c1, c5],
        f_range(),
        sp(),
    )?;
    let (_, r_empty) = b.emit_prim(
        root,
        PrimOp::RangeMake { inclusive: false },
        &[c5, c1],
        f_range(),
        sp(),
    )?;
    let (_, rl_ex) = b.emit_prim(root, PrimOp::RangeLen, &[r_ex], f_int(), sp())?;
    let (_, rl_in) = b.emit_prim(root, PrimOp::RangeLen, &[r_in], f_int(), sp())?;
    let (_, rl_em) = b.emit_prim(root, PrimOp::RangeLen, &[r_empty], f_int(), sp())?;

    let (_, s1) = b.emit_prim(root, PrimOp::Add, &[bl_sb, bl_bm], f_int(), sp())?;
    let (_, s2) = b.emit_prim(root, PrimOp::Add, &[al_am, sbl], f_int(), sp())?;
    let (_, s3) = b.emit_prim(root, PrimOp::Add, &[sl, rl_ex], f_int(), sp())?;
    let (_, s4) = b.emit_prim(root, PrimOp::Add, &[rl_in, rl_em], f_int(), sp())?;
    let (_, s5) = b.emit_prim(root, PrimOp::Add, &[s1, s2], f_int(), sp())?;
    let (_, s6) = b.emit_prim(root, PrimOp::Add, &[s3, s4], f_int(), sp())?;
    let (_, sum) = b.emit_prim(root, PrimOp::Add, &[s5, s6], f_int(), sp())?;
    let (_, tup) = b.emit_prim(
        root,
        PrimOp::TupleMake,
        &[sum, j0, j1, ac_r, bc_r],
        EdgeFact::typed(ZirType::Tuple(vec![
            ZirType::Int,
            ZirType::Str,
            ZirType::Str,
            ZirType::Array(Box::new(ZirType::Int)),
            ZirType::Bytes,
        ])),
        sp(),
    )?;
    b.set_region_results(root, &[tup])?;
    let mut m = b.finish();

    let rep = primop_desugar_p2(&mut m)?;
    assert!(
        rep.coll_str_desugared >= 14,
        "expected >=14 coll/str rewrites: {rep:?}"
    );
    assert_eq!(count_prim(&m, PrimOp::BytesLen), 0);
    assert_eq!(count_prim(&m, PrimOp::ArrayLen), 0);
    assert_eq!(count_prim(&m, PrimOp::StrJoin), 0);
    assert_eq!(count_prim(&m, PrimOp::ArrayConcat), 0);
    assert_eq!(count_prim(&m, PrimOp::BytesConcat), 0);
    assert_eq!(count_prim(&m, PrimOp::RangeLen), 0);
    assert_eq!(
        count_prim(&m, PrimOp::StrByteLen),
        1,
        "only StrByteLen(pv[0]) remains"
    );
    Ok(())
}

#[test]
fn cryptosafe_skipped_and_impure_untouched() -> Res {
    let mut interner = Interner::new();
    let mut b = ModuleBuilder::new();
    let (fid, root, pv) = b.begin_function(
        interner.intern("secret"),
        &[p(f_int()), p(f_int())],
        true,
        sp(),
    )?;
    b.set_entry(fid);
    let (_, gt) = b.emit_prim(root, PrimOp::Gt, &[pv[0], pv[1]], f_bool(), sp())?;
    b.set_region_results(root, &[gt])?;
    let mut m = b.finish();
    m.cryptosafe_funcs.push(fid);

    let rep = primop_desugar_p2(&mut m)?;
    assert!(!rep.changed());
    assert_eq!(rep.cryptosafe_skipped, 1);
    assert_eq!(
        count_prim(&m, PrimOp::Gt),
        1,
        "@cryptosafe must not be rewritten"
    );

    // Impure output must not be rewritten even outside @cryptosafe.
    let mut b2 = ModuleBuilder::new();
    let (f2, r2, pv2) = b2.begin_function(
        interner.intern("impure"),
        &[p(f_int()), p(f_int())],
        true,
        sp(),
    )?;
    b2.set_entry(f2);
    let mut impure_bool = f_bool();
    impure_bool.purity = Purity::Impure;
    let (_, gt2) = b2.emit_prim(r2, PrimOp::Gt, &[pv2[0], pv2[1]], impure_bool, sp())?;
    b2.set_region_results(r2, &[gt2])?;
    let mut m2 = b2.finish();

    let rep2 = primop_desugar_p2_validated(&mut m2);
    assert_eq!(rep2, PrimopDesugarP2Report::default());
    assert_eq!(count_prim(&m2, PrimOp::Gt), 1);
    Ok(())
}

#[test]
fn edge_cases_and_non_matching_guards() -> Res {
    let mut interner = Interner::new();
    let mut b = ModuleBuilder::new();
    let f_arr = EdgeFact::typed(ZirType::Array(Box::new(ZirType::Int)));
    let f_sarr = EdgeFact::typed(ZirType::Array(Box::new(ZirType::Str)));
    let f_bytes = EdgeFact::typed(ZirType::Bytes);
    let f_rng = EdgeFact::typed(ZirType::Range(Box::new(ZirType::Int)));
    let (fid, root, pv) = b.begin_function(
        interner.intern("edges"),
        &[
            p(f_int()),
            p(f_int()),
            p(f_bool()),
            p(f_bool()),
            p(f_str()),
            p(f_arr.clone()),
            p(f_sarr.clone()),
            p(f_bytes.clone()),
            p(f_rng.clone()),
        ],
        true,
        sp(),
    )?;
    b.set_entry(fid);
    let mut impure_int = f_int();
    impure_int.purity = Purity::Impure;
    let (_, imp_x) = b.emit_prim(root, PrimOp::Neg, &[pv[0]], impure_int, sp())?;
    let (_, arr_imp) = b.emit_prim(root, PrimOp::ArrayMake, &[imp_x], f_arr.clone(), sp())?;
    let (_, _len_imp) = b.emit_prim(root, PrimOp::ArrayLen, &[arr_imp], f_int(), sp())?;
    let (_, _len_p) = b.emit_prim(root, PrimOp::ArrayLen, &[pv[5]], f_int(), sp())?;
    let (_, _blen_p) = b.emit_prim(root, PrimOp::BytesLen, &[pv[7]], f_int(), sp())?;
    let (_, _sblen_p) = b.emit_prim(root, PrimOp::StrByteLen, &[pv[4]], f_int(), sp())?;
    let (_, _slen_p) = b.emit_prim(root, PrimOp::StrLen, &[pv[4]], f_int(), sp())?;
    let (_, _join_p) = b.emit_prim(root, PrimOp::StrJoin, &[pv[6], pv[4]], f_str(), sp())?;
    let (_, sarr2) = b.emit_prim(root, PrimOp::ArrayMake, &[pv[4], pv[4]], f_sarr, sp())?;
    let (_, _join2) = b.emit_prim(root, PrimOp::StrJoin, &[sarr2, pv[4]], f_str(), sp())?;
    let (_, _acat) = b.emit_prim(root, PrimOp::ArrayConcat, &[pv[5], pv[5]], f_arr, sp())?;
    let (_, _bcat) = b.emit_prim(root, PrimOp::BytesConcat, &[pv[7], pv[7]], f_bytes, sp())?;
    let (_, _rlen_p) = b.emit_prim(root, PrimOp::RangeLen, &[pv[8]], f_int(), sp())?;
    let (_, rmake_dyn) = b.emit_prim(
        root,
        PrimOp::RangeMake { inclusive: false },
        &[pv[0], pv[1]],
        f_rng,
        sp(),
    )?;
    let (_, _rlen_d) = b.emit_prim(root, PrimOp::RangeLen, &[rmake_dyn], f_int(), sp())?;
    let (_, _or_dyn) = b.emit_prim(root, PrimOp::Or, &[pv[2], pv[3]], f_bool(), sp())?;
    let mut impure_bool = f_bool();
    impure_bool.purity = Purity::Impure;
    let (_, lt_imp) = b.emit_prim(root, PrimOp::Lt, &[pv[0], pv[1]], impure_bool, sp())?;
    b.set_region_results(root, &[lt_imp])?;
    let mut m = b.finish();
    let rep = primop_desugar_p2(&mut m)?;
    assert!(
        !rep.changed(),
        "non-matching guards must not rewrite: {rep:?}"
    );
    Ok(())
}
