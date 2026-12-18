//! Unit tests for `string_builder_fuse` covering concat-chain fusion, `Theta`
//! string builders, `BytesConcat` coalescing/balancing, `@cryptosafe`, and fail-closed checks.

use std::error::Error;

use zed_intern::Interner;
use zed_num::Int;
use zed_span::Span;
use zed_zir::{
    ConstVal, EdgeFact, ModuleBuilder, NodeKind, ParamSpec, PrimOp, RegionKind, ZirModule, ZirType,
    validate_module,
};

use super::{fuse_string_builders, fuse_string_builders_validated};

type Res = Result<(), Box<dyn Error>>;

fn sp() -> Span {
    Span::synthetic()
}
fn f_int() -> EdgeFact {
    EdgeFact::typed(ZirType::Int)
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
fn p(fact: EdgeFact) -> ParamSpec {
    ParamSpec { name: None, fact }
}

fn count_prim(m: &ZirModule, op: PrimOp) -> usize {
    m.nodes
        .values()
        .filter(|n| matches!(n.kind, NodeKind::Prim(k) if k == op))
        .count()
}

#[test]
fn fuses_4way_str_concat_chain_into_single_str_join() -> Res {
    let mut interner = Interner::new();
    let mut b = ModuleBuilder::new();
    let params = [p(f_str()), p(f_str()), p(f_str()), p(f_str())];
    let (fid, root, pv) = b.begin_function(interner.intern("chain4"), &params, true, sp())?;
    b.set_entry(fid);
    let (_, ab) = b.emit_prim(root, PrimOp::Add, &[pv[0], pv[1]], f_str(), sp())?;
    let (_, abc) = b.emit_prim(root, PrimOp::SeqConcat, &[ab, pv[2]], f_str(), sp())?;
    let (_, abcd) = b.emit_prim(root, PrimOp::Add, &[abc, pv[3]], f_str(), sp())?;
    b.set_region_results(root, &[abcd])?;
    let mut m = b.finish();
    validate_module(&m)?;

    let rep = fuse_string_builders_validated(&mut m);
    assert_eq!(rep.str_chains_fused, 1);
    assert!(rep.changed());
    assert_eq!(count_prim(&m, PrimOp::StrJoin), 1);
    assert_eq!(count_prim(&m, PrimOp::ArrayMake), 1);
    assert_eq!(count_prim(&m, PrimOp::Add), 0);
    validate_module(&m)?;
    Ok(())
}

#[test]
fn folds_empty_strings_and_adjacent_literals() -> Res {
    let mut interner = Interner::new();
    let mut b = ModuleBuilder::new();
    let (fid, root, pv) =
        b.begin_function(interner.intern("id_fold"), &[p(f_str())], true, sp())?;
    b.set_entry(fid);
    let (_, e1) = b.emit_const(root, ConstVal::Str(String::new()), f_str(), sp())?;
    let (_, c1) = b.emit_const(root, ConstVal::Str("he".into()), f_str(), sp())?;
    let (_, c2) = b.emit_const(root, ConstVal::Str("llo".into()), f_str(), sp())?;
    // "" ++ x -> x; ("he" ++ "llo") ++ "" -> "hello"; then x ++ "hello" (2 parts -> Add).
    let (_, t1) = b.emit_prim(root, PrimOp::Add, &[e1, pv[0]], f_str(), sp())?;
    let (_, t2) = b.emit_prim(root, PrimOp::Add, &[c1, c2], f_str(), sp())?;
    let (_, t3) = b.emit_prim(root, PrimOp::Add, &[t1, t2], f_str(), sp())?;
    b.set_region_results(root, &[t3])?;
    let mut m = b.finish();

    let rep = fuse_string_builders_validated(&mut m);
    assert!(rep.identities_folded >= 1);
    assert_eq!(count_prim(&m, PrimOp::Add), 1);
    assert_eq!(count_prim(&m, PrimOp::StrJoin), 0);
    validate_module(&m)?;

    // All-empty concat folds to single "".
    let mut b2 = ModuleBuilder::new();
    let (f2, r2, _) = b2.begin_function(interner.intern("all_empty"), &[], true, sp())?;
    b2.set_entry(f2);
    let (_, z1) = b2.emit_const(r2, ConstVal::Str(String::new()), f_str(), sp())?;
    let (_, z2) = b2.emit_const(r2, ConstVal::Str(String::new()), f_str(), sp())?;
    let (_, z3) = b2.emit_prim(r2, PrimOp::Add, &[z1, z2], f_str(), sp())?;
    b2.set_region_results(r2, &[z3])?;
    let mut m2 = b2.finish();
    let rep2 = fuse_string_builders_validated(&mut m2);
    assert_eq!(rep2.identities_folded, 1);
    validate_module(&m2)?;

    // Pure literal chain folds to single literal.
    let mut b3 = ModuleBuilder::new();
    let (f3, r3, _) = b3.begin_function(interner.intern("pure_lit"), &[], true, sp())?;
    b3.set_entry(f3);
    let (_, a) = b3.emit_const(r3, ConstVal::Str("a".into()), f_str(), sp())?;
    let (_, c) = b3.emit_const(r3, ConstVal::Str("b".into()), f_str(), sp())?;
    let (_, d) = b3.emit_prim(r3, PrimOp::Add, &[a, c], f_str(), sp())?;
    b3.set_region_results(r3, &[d])?;
    let mut m3 = b3.finish();
    let rep3 = fuse_string_builders_validated(&mut m3);
    assert_eq!(rep3.identities_folded, 1);
    validate_module(&m3)?;

    // Single dynamic value + empty string folds directly to dynamic value.
    let mut b4 = ModuleBuilder::new();
    let (f4, r4, pv4) = b4.begin_function(interner.intern("one_dyn"), &[p(f_str())], true, sp())?;
    b4.set_entry(f4);
    let (_, ze) = b4.emit_const(r4, ConstVal::Str(String::new()), f_str(), sp())?;
    let (_, out) = b4.emit_prim(r4, PrimOp::Add, &[pv4[0], ze], f_str(), sp())?;
    b4.set_region_results(r4, &[out])?;
    let mut m4 = b4.finish();
    let rep4 = fuse_string_builders_validated(&mut m4);
    assert_eq!(rep4.identities_folded, 1);
    assert_eq!(count_prim(&m4, PrimOp::Add), 0);
    validate_module(&m4)?;
    Ok(())
}

#[test]
fn fuses_bytes_concat_makes_consts_and_balances_tree() -> Res {
    let mut interner = Interner::new();
    let mut b = ModuleBuilder::new();
    let params = [p(f_int()), p(f_int()), p(f_bytes()), p(f_bytes())];
    let (fid, root, pv) = b.begin_function(interner.intern("bchain"), &params, true, sp())?;
    b.set_entry(fid);
    let (_, mk1) = b.emit_prim(root, PrimOp::BytesMake, &[pv[0]], f_bytes(), sp())?;
    let (_, mk2) = b.emit_prim(root, PrimOp::BytesMake, &[pv[1]], f_bytes(), sp())?;
    let (_, empty_b) = b.emit_const(root, ConstVal::Bytes(vec![]), f_bytes(), sp())?;
    let (_, c1) = b.emit_const(root, ConstVal::Bytes(vec![1, 2]), f_bytes(), sp())?;
    let (_, c2) = b.emit_const(root, ConstVal::Bytes(vec![3, 4]), f_bytes(), sp())?;
    let (_, t1) = b.emit_prim(root, PrimOp::BytesConcat, &[mk1, mk2], f_bytes(), sp())?;
    let (_, t2) = b.emit_prim(root, PrimOp::BytesConcat, &[t1, empty_b], f_bytes(), sp())?;
    let (_, t3) = b.emit_prim(root, PrimOp::BytesConcat, &[t2, c1], f_bytes(), sp())?;
    let (_, t4) = b.emit_prim(root, PrimOp::BytesConcat, &[t3, c2], f_bytes(), sp())?;
    let (_, t5) = b.emit_prim(root, PrimOp::BytesConcat, &[t4, pv[2]], f_bytes(), sp())?;
    let (_, t6) = b.emit_prim(root, PrimOp::BytesConcat, &[t5, pv[3]], f_bytes(), sp())?;
    b.set_region_results(root, &[t6])?;
    let mut m = b.finish();
    validate_module(&m)?;

    let rep = fuse_string_builders_validated(&mut m);
    assert_eq!(rep.bytes_chains_fused, 1);
    assert_eq!(count_prim(&m, PrimOp::BytesMake), 1);
    assert_eq!(count_prim(&m, PrimOp::BytesConcat), 3);
    validate_module(&m)?;

    // All-empty BytesConcat folds to empty BytesMake.
    let mut b2 = ModuleBuilder::new();
    let (f2, r2, _) = b2.begin_function(interner.intern("bempty"), &[], true, sp())?;
    b2.set_entry(f2);
    let (_, e1) = b2.emit_prim(r2, PrimOp::BytesMake, &[], f_bytes(), sp())?;
    let (_, e2) = b2.emit_const(r2, ConstVal::Bytes(vec![]), f_bytes(), sp())?;
    let (_, e3) = b2.emit_prim(r2, PrimOp::BytesConcat, &[e1, e2], f_bytes(), sp())?;
    b2.set_region_results(r2, &[e3])?;
    let mut m2 = b2.finish();
    let rep2 = fuse_string_builders_validated(&mut m2);
    assert_eq!(rep2.identities_folded, 1);
    validate_module(&m2)?;
    Ok(())
}

#[test]
fn fuses_direct_theta_string_builder_loop() -> Res {
    let mut interner = Interner::new();
    let mut b = ModuleBuilder::new();
    let (fid, root, pv) = b.begin_function(interner.intern("tloop"), &[p(f_int())], true, sp())?;
    b.set_entry(fid);
    let (_, zero) = b.emit_const(root, ConstVal::Int(Int::from(0)), f_int(), sp())?;
    let (_, empty) = b.emit_const(root, ConstVal::Str(String::new()), f_str(), sp())?;

    let (body, bp) = b.create_region(RegionKind::ThetaBody, &[p(f_int()), p(f_str())])?;
    let (_, one) = b.emit_const(body, ConstVal::Int(Int::from(1)), f_int(), sp())?;
    let (_, chunk) = b.emit_const(body, ConstVal::Str("ab".into()), f_str(), sp())?;
    let (_, next_i) = b.emit_prim(body, PrimOp::Add, &[bp[0], one], f_int(), sp())?;
    let (_, next_acc) = b.emit_prim(body, PrimOp::Add, &[bp[1], chunk], f_str(), sp())?;
    let (_, cont) = b.emit_prim(body, PrimOp::Lt, &[next_i, pv[0]], f_bool(), sp())?;
    b.set_region_results(body, &[cont, next_i, next_acc])?;

    let (_, touts) = b.emit_theta(root, body, &[zero, empty], &[f_int(), f_str()], sp())?;
    b.set_region_results(root, &[touts[1]])?;
    let mut m = b.finish();
    validate_module(&m)?;

    let rep = fuse_string_builders_validated(&mut m);
    assert_eq!(rep.theta_builders_fused, 1);
    assert_eq!(count_prim(&m, PrimOp::ArrayPush), 1);
    assert_eq!(count_prim(&m, PrimOp::StrJoin), 1);
    validate_module(&m)?;
    Ok(())
}

#[test]
fn fuses_gamma_guarded_theta_with_branched_append_and_nonempty_init() -> Res {
    let mut interner = Interner::new();
    let mut b = ModuleBuilder::new();
    let (fid, root, pv) = b.begin_function(interner.intern("gloop"), &[p(f_int())], true, sp())?;
    b.set_entry(fid);
    let (_, zero) = b.emit_const(root, ConstVal::Int(Int::from(0)), f_int(), sp())?;
    let (_, init_s) = b.emit_const(root, ConstVal::Str("init:".into()), f_str(), sp())?;
    let (_, cond0) = b.emit_prim(root, PrimOp::Lt, &[zero, pv[0]], f_bool(), sp())?;

    let (f_br, _) = b.create_region(RegionKind::GammaBranch, &[])?;
    b.set_region_results(f_br, &[zero, init_s])?;

    let (t_br, _) = b.create_region(RegionKind::GammaBranch, &[])?;
    let (body, bp) = b.create_region(RegionKind::ThetaBody, &[p(f_int()), p(f_str())])?;
    let (_, one) = b.emit_const(body, ConstVal::Int(Int::from(1)), f_int(), sp())?;
    let (_, is_zero) = b.emit_prim(body, PrimOp::Eq, &[bp[0], zero], f_bool(), sp())?;
    let (ib0, _) = b.create_region(RegionKind::GammaBranch, &[])?;
    let (_, ch0) = b.emit_const(ib0, ConstVal::Str("x".into()), f_str(), sp())?;
    let (_, a0) = b.emit_prim(ib0, PrimOp::Add, &[bp[1], ch0], f_str(), sp())?;
    b.set_region_results(ib0, &[a0])?;
    let (ib1, _) = b.create_region(RegionKind::GammaBranch, &[])?;
    let (_, ch1) = b.emit_const(ib1, ConstVal::Str(String::new()), f_str(), sp())?;
    let (_, a1) = b.emit_prim(ib1, PrimOp::Add, &[bp[1], ch1], f_str(), sp())?;
    b.set_region_results(ib1, &[a1])?;
    let (_, g_in) = b.emit_gamma(body, is_zero, &[], &[ib0, ib1], &[f_str()], sp())?;
    let (_, next_i) = b.emit_prim(body, PrimOp::Add, &[bp[0], one], f_int(), sp())?;
    let (_, cont) = b.emit_prim(body, PrimOp::Lt, &[next_i, pv[0]], f_bool(), sp())?;
    b.set_region_results(body, &[cont, next_i, g_in[0]])?;

    let (_, touts) = b.emit_theta(t_br, body, &[zero, init_s], &[f_int(), f_str()], sp())?;
    b.set_region_results(t_br, &[touts[0], touts[1]])?;

    let (_, gouts) = b.emit_gamma(root, cond0, &[], &[f_br, t_br], &[f_int(), f_str()], sp())?;
    b.set_region_results(root, &[gouts[1]])?;
    let mut m = b.finish();
    validate_module(&m)?;

    let rep = fuse_string_builders_validated(&mut m);
    assert_eq!(rep.theta_builders_fused, 1);
    assert_eq!(count_prim(&m, PrimOp::ArrayPush), 1);
    assert_eq!(count_prim(&m, PrimOp::StrJoin), 1);
    validate_module(&m)?;
    Ok(())
}

#[test]
fn skips_cryptosafe_and_rejects_escaping_or_non_unique_accumulator() -> Res {
    let mut interner = Interner::new();
    // 1. @cryptosafe barrier skips both chain and theta fusion.
    let mut b = ModuleBuilder::new();
    let (fid, root, pv) = b.begin_function(
        interner.intern("crypto_str"),
        &[p(f_str()), p(f_str()), p(f_str())],
        true,
        sp(),
    )?;
    b.set_entry(fid);
    b.record_cryptosafe(fid);
    let (_, ab) = b.emit_prim(root, PrimOp::Add, &[pv[0], pv[1]], f_str(), sp())?;
    let (_, abc) = b.emit_prim(root, PrimOp::Add, &[ab, pv[2]], f_str(), sp())?;
    b.set_region_results(root, &[abc])?;
    let mut m = b.finish();
    let rep = fuse_string_builders(&mut m);
    assert!(!rep.changed());
    assert!(rep.cryptosafe_skipped >= 1);

    // 2. Escaping accumulator (used by StrLen inside loop) must NOT be fused.
    let mut b2 = ModuleBuilder::new();
    let (f2, r2, pv2) = b2.begin_function(interner.intern("esc"), &[p(f_int())], true, sp())?;
    b2.set_entry(f2);
    let (_, zero) = b2.emit_const(r2, ConstVal::Int(Int::from(0)), f_int(), sp())?;
    let (_, empty) = b2.emit_const(r2, ConstVal::Str(String::new()), f_str(), sp())?;
    let (body, bp) = b2.create_region(RegionKind::ThetaBody, &[p(f_int()), p(f_str())])?;
    let (_, slen) = b2.emit_prim(body, PrimOp::StrLen, &[bp[1]], f_int(), sp())?;
    let (_, chunk) = b2.emit_const(body, ConstVal::Str("z".into()), f_str(), sp())?;
    let (_, next_acc) = b2.emit_prim(body, PrimOp::Add, &[bp[1], chunk], f_str(), sp())?;
    let (_, next_i) = b2.emit_prim(body, PrimOp::Add, &[bp[0], slen], f_int(), sp())?;
    let (_, cont) = b2.emit_prim(body, PrimOp::Lt, &[next_i, pv2[0]], f_bool(), sp())?;
    b2.set_region_results(body, &[cont, next_i, next_acc])?;
    let (_, touts) = b2.emit_theta(r2, body, &[zero, empty], &[f_int(), f_str()], sp())?;
    b2.set_region_results(r2, &[touts[1]])?;
    let mut m2 = b2.finish();
    validate_module(&m2)?;

    let rep2 = fuse_string_builders_validated(&mut m2);
    assert_eq!(rep2.theta_builders_fused, 0);
    assert_eq!(count_prim(&m2, PrimOp::ArrayPush), 0);
    validate_module(&m2)?;
    Ok(())
}
