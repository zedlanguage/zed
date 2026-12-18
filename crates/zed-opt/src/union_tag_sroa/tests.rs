//! Unit tests for `union_tag_sroa` (`Theta` & `Gamma` 2-variant scalar+atom SROA).

#![forbid(unsafe_code)]

use std::error::Error;

use zed_intern::Interner;
use zed_num::{CanonF32, CanonF64, Int};
use zed_span::Span;
use zed_zir::{
    ConstVal, DomainSummary, EdgeFact, IntInterval, ModuleBuilder, NodeKind, ParamSpec, PrimOp,
    Purity, RegionKind, ZirModule, ZirType,
};

use super::*;

type Res = Result<(), Box<dyn Error>>;

fn sp() -> Span {
    Span::synthetic()
}

fn ef(ty: ZirType) -> EdgeFact {
    EdgeFact::typed(ty)
}

fn iv(lo: i64, hi: i64) -> EdgeFact {
    ef(ZirType::Int).with_domain(DomainSummary::from_interval(IntInterval::closed(
        Int::from(lo),
        Int::from(hi),
    )))
}

fn p(fact: EdgeFact) -> ParamSpec {
    ParamSpec { name: None, fact }
}

fn count_atom_is(m: &ZirModule) -> usize {
    (0..m.nodes.len())
        .filter(|&i| {
            matches!(
                m.nodes.get(zed_zir::NodeId(i as u32)).map(|n| n.kind),
                Some(NodeKind::Prim(PrimOp::AtomIs(_) | PrimOp::IsAnyAtom))
            )
        })
        .count()
}

/// Builds a `Theta` loop carrying `(i: int, best: int | #none)` starting at `#none`,
/// updating via `if best is #none { i } else { best + i }`, returning `best` at exit.
fn build_theta_opt_int(crypto: bool, use_exit_tag: bool) -> Result<ZirModule, Box<dyn Error>> {
    let (mut it, mut b) = (Interner::new(), ModuleBuilder::new());
    let none = it.intern("none");
    let uty = ZirType::Union(vec![ZirType::Int, ZirType::Atom(Some(none))]);
    let (fid, root, pv) = b.begin_function(it.intern("opt_acc"), &[p(iv(0, 100))], true, sp())?;
    b.set_entry(fid);
    if crypto {
        b.record_cryptosafe(fid);
    }
    let (_, zero) = b.emit_const(root, ConstVal::Int(Int::from(0)), iv(0, 0), sp())?;
    let (_, one) = b.emit_const(root, ConstVal::Int(Int::from(1)), iv(1, 1), sp())?;
    let (_, init_none) = b.emit_const(
        root,
        ConstVal::Atom(none),
        ef(ZirType::Atom(Some(none))),
        sp(),
    )?;
    let (body, bp) =
        b.create_region(RegionKind::ThetaBody, &[p(iv(0, 100)), p(ef(uty.clone()))])?;
    let (i_v, acc_v) = (bp[0], bp[1]);
    let (_, is_n) = b.emit_prim(
        body,
        PrimOp::AtomIs(none),
        &[acc_v],
        ef(ZirType::Bool),
        sp(),
    )?;
    let (br_f, _) = b.create_region(RegionKind::GammaBranch, &[])?;
    let (_, added) = b.emit_prim(br_f, PrimOp::Add, &[acc_v, i_v], iv(0, 10_000), sp())?;
    b.set_region_results(br_f, &[added])?;
    let (br_t, _) = b.create_region(RegionKind::GammaBranch, &[])?;
    b.set_region_results(br_t, &[i_v])?;
    let (_, next_acc) = b.emit_gamma(body, is_n, &[], &[br_f, br_t], &[ef(uty.clone())], sp())?;
    let (_, next_i) = b.emit_prim(body, PrimOp::Add, &[i_v, one], iv(1, 101), sp())?;
    let (_, cont) = b.emit_prim(body, PrimOp::Lt, &[next_i, pv[0]], ef(ZirType::Bool), sp())?;
    b.set_region_results(body, &[cont, next_i, next_acc[0]])?;
    let (_, touts) = b.emit_theta(root, body, &[zero, init_none], &[iv(0, 101), ef(uty)], sp())?;
    if use_exit_tag {
        let (_, ex_is) = b.emit_prim(
            root,
            PrimOp::AtomIs(none),
            &[touts[1]],
            ef(ZirType::Bool),
            sp(),
        )?;
        let (ef_b, _) = b.create_region(RegionKind::GammaBranch, &[])?;
        b.set_region_results(ef_b, &[touts[1]])?;
        let (et_b, _) = b.create_region(RegionKind::GammaBranch, &[])?;
        b.set_region_results(et_b, &[zero])?;
        let (_, final_v) =
            b.emit_gamma(root, ex_is, &[], &[ef_b, et_b], &[ef(ZirType::Int)], sp())?;
        b.set_region_results(root, &[final_v[0]])?;
    } else {
        b.set_region_results(root, &[touts[1]])?;
    }
    Ok(b.finish())
}

#[test]
fn splits_theta_opt_int_and_materializes_escaping_exit() -> Res {
    let mut m = build_theta_opt_int(false, false)?;
    assert_eq!(count_atom_is(&m), 1);
    let rep = sroa_union_tags(&mut m)?;
    assert!(rep.changed());
    assert_eq!(rep.theta_slots_split, 1);
    assert_eq!(rep.tag_checks_folded, 1);
    assert_eq!(rep.exits_materialized, 1);
    assert_eq!(count_atom_is(&m), 0);
    // Idempotent on second run.
    let rep2 = sroa_union_tags(&mut m)?;
    assert!(!rep2.changed());
    Ok(())
}

#[test]
fn splits_theta_opt_int_and_folds_non_escaping_exit_without_materialization() -> Res {
    let mut m = build_theta_opt_int(false, true)?;
    assert_eq!(count_atom_is(&m), 2);
    let rep = sroa_union_tags(&mut m)?;
    assert_eq!(rep.theta_slots_split, 1);
    assert_eq!(rep.tag_checks_folded, 2);
    assert_eq!(rep.exits_materialized, 0);
    assert_eq!(count_atom_is(&m), 0);
    Ok(())
}

#[test]
fn skips_cryptosafe_functions_strictly() -> Res {
    let mut m = build_theta_opt_int(true, false)?;
    let rep = sroa_union_tags(&mut m)?;
    assert!(!rep.changed());
    assert!(rep.cryptosafe_skipped >= 1);
    assert_eq!(count_atom_is(&m), 1);
    Ok(())
}

#[test]
fn splits_f64_f32_bool_and_eof_unions_in_theta_and_gamma() -> Res {
    for (name, sty, val) in [
        ("eof", ZirType::F64, ConstVal::F64(CanonF64::new(2.5))),
        ("err", ZirType::F32, ConstVal::F32(CanonF32::new(1.5))),
        ("none", ZirType::Bool, ConstVal::Bool(true)),
    ] {
        let (mut it, mut b) = (Interner::new(), ModuleBuilder::new());
        let atom = it.intern(name);
        let uty = ZirType::Union(vec![sty.clone(), ZirType::Atom(Some(atom))]);
        let (fid, root, pv) =
            b.begin_function(it.intern("f"), &[p(ef(ZirType::Bool))], true, sp())?;
        b.set_entry(fid);
        let (b0, _) = b.create_region(RegionKind::GammaBranch, &[])?;
        let (_, a0) = b.emit_const(
            b0,
            ConstVal::Atom(atom),
            ef(ZirType::Atom(Some(atom))),
            sp(),
        )?;
        b.set_region_results(b0, &[a0])?;
        let (b1, _) = b.create_region(RegionKind::GammaBranch, &[])?;
        let (_, v1) = b.emit_const(b1, val, ef(sty.clone()), sp())?;
        b.set_region_results(b1, &[v1])?;
        let (_, g) = b.emit_gamma(root, pv[0], &[], &[b0, b1], &[ef(uty)], sp())?;
        let (_, is_any) = b.emit_prim(root, PrimOp::IsAnyAtom, &[g[0]], ef(ZirType::Bool), sp())?;
        b.set_region_results(root, &[is_any])?;
        let mut m = b.finish();
        let rep = sroa_union_tags(&mut m)?;
        assert_eq!(rep.gamma_joins_split, 1, "failed for {name}");
        assert_eq!(rep.tag_checks_folded, 1, "failed for {name}");
        assert_eq!(count_atom_is(&m), 0);
    }
    Ok(())
}

#[test]
fn splits_theta_with_dynamic_entry_and_eq_ne_tag_tests() -> Res {
    let (mut it, mut b) = (Interner::new(), ModuleBuilder::new());
    let err = it.intern("err");
    let uty = ZirType::Union(vec![ZirType::Int, ZirType::Atom(Some(err))]);
    let (fid, root, pv) = b.begin_function(
        it.intern("dyn_entry"),
        &[p(ef(uty.clone())), p(ef(ZirType::Bool))],
        true,
        sp(),
    )?;
    b.set_entry(fid);
    let (_, atom_c) = b.emit_const(
        root,
        ConstVal::Atom(err),
        ef(ZirType::Atom(Some(err))),
        sp(),
    )?;
    let (body, bp) = b.create_region(RegionKind::ThetaBody, &[p(ef(uty.clone()))])?;
    let (_, ne_v) = b.emit_prim(body, PrimOp::Ne, &[bp[0], atom_c], ef(ZirType::Bool), sp())?;
    let (bf, _) = b.create_region(RegionKind::GammaBranch, &[])?;
    let (_, c1) = b.emit_const(bf, ConstVal::Int(Int::from(1)), iv(1, 1), sp())?;
    b.set_region_results(bf, &[c1])?;
    let (bt, _) = b.create_region(RegionKind::GammaBranch, &[])?;
    let (_, c2) = b.emit_const(bt, ConstVal::Int(Int::from(2)), iv(2, 2), sp())?;
    let (_, sum) = b.emit_prim(bt, PrimOp::Add, &[bp[0], c2], ef(ZirType::Int), sp())?;
    b.set_region_results(bt, &[sum])?;
    let (_, nxt) = b.emit_gamma(body, ne_v, &[], &[bf, bt], &[ef(ZirType::Int)], sp())?;
    let (_, stop) = b.emit_const(body, ConstVal::Bool(false), ef(ZirType::Bool), sp())?;
    b.set_region_results(body, &[stop, nxt[0]])?;
    let (_, touts) = b.emit_theta(root, body, &[pv[0]], &[ef(uty)], sp())?;
    b.set_region_results(root, &[touts[0]])?;
    let mut m = b.finish();
    let rep = sroa_union_tags(&mut m)?;
    assert_eq!(rep.theta_slots_split, 1);
    assert_eq!(rep.tag_checks_folded, 1);
    assert_eq!(rep.exits_materialized, 1);
    Ok(())
}

#[test]
fn rejects_heap_unions_escaping_gammas_and_unguarded_uses() -> Res {
    let (mut it, mut b) = (Interner::new(), ModuleBuilder::new());
    let none = it.intern("none");
    // 1. Heap union: Str | #none must fail closed.
    let heap_u = ZirType::Union(vec![ZirType::Str, ZirType::Atom(Some(none))]);
    let (fid, root, pv) = b.begin_function(
        it.intern("heap_u"),
        &[p(ef(ZirType::Bool)), p(ef(ZirType::Str))],
        true,
        sp(),
    )?;
    b.set_entry(fid);
    let (b0, _) = b.create_region(RegionKind::GammaBranch, &[])?;
    let (_, a0) = b.emit_const(
        b0,
        ConstVal::Atom(none),
        ef(ZirType::Atom(Some(none))),
        sp(),
    )?;
    b.set_region_results(b0, &[a0])?;
    let (b1, _) = b.create_region(RegionKind::GammaBranch, &[])?;
    b.set_region_results(b1, &[pv[1]])?;
    let (_, g) = b.emit_gamma(root, pv[0], &[], &[b0, b1], &[ef(heap_u)], sp())?;
    let (_, is_n) = b.emit_prim(root, PrimOp::AtomIs(none), &[g[0]], ef(ZirType::Bool), sp())?;
    b.set_region_results(root, &[is_n])?;
    let mut m = b.finish();
    assert!(!sroa_union_tags(&mut m)?.changed());

    // 2. Escaping Gamma join (returned directly) must fail closed.
    let (mut it2, mut b2) = (Interner::new(), ModuleBuilder::new());
    let n2 = it2.intern("none");
    let u2 = ZirType::Union(vec![ZirType::Int, ZirType::Atom(Some(n2))]);
    let (f2, r2, p2) = b2.begin_function(
        it2.intern("esc"),
        &[p(ef(ZirType::Bool)), p(iv(0, 5))],
        true,
        sp(),
    )?;
    b2.set_entry(f2);
    let (x0, _) = b2.create_region(RegionKind::GammaBranch, &[])?;
    let (_, a0) = b2.emit_const(x0, ConstVal::Atom(n2), ef(ZirType::Atom(Some(n2))), sp())?;
    b2.set_region_results(x0, &[a0])?;
    let (x1, _) = b2.create_region(RegionKind::GammaBranch, &[])?;
    b2.set_region_results(x1, &[p2[1]])?;
    let (_, g2) = b2.emit_gamma(r2, p2[0], &[], &[x0, x1], &[ef(u2)], sp())?;
    b2.set_region_results(r2, &[g2[0]])?;
    let mut m2 = b2.finish();
    assert!(!sroa_union_tags(&mut m2)?.changed());

    // 3. 3-variant union & impure fact must fail closed in classifier.
    let eof = it2.intern("eof");
    assert!(
        analyze::classify_scalar_atom_union(&ef(ZirType::Union(vec![
            ZirType::Int,
            ZirType::Atom(Some(n2)),
            ZirType::Atom(Some(eof)),
        ])))
        .is_none()
    );
    assert!(
        analyze::classify_scalar_atom_union(
            &ef(ZirType::Union(vec![ZirType::Int, ZirType::Atom(Some(n2))]))
                .with_purity(Purity::Impure)
        )
        .is_none()
    );
    assert!(
        analyze::classify_scalar_atom_union(&ef(ZirType::Union(vec![
            ZirType::Int,
            ZirType::Atom(None),
        ])))
        .is_none()
    );
    Ok(())
}
