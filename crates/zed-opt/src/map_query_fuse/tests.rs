//! Unit tests for `map_query_fuse`: Laws (a), (b), (c), nested set-algebra
//! fixpoint, escape preservation, `#notFound`/float-key guards, and `@cryptosafe`.

#![forbid(unsafe_code)]

use std::error::Error;

use zed_intern::Interner;
use zed_span::Span;
use zed_zir::{
    ConstVal, EdgeFact, ModuleBuilder, NodeKind, ParamSpec, PrimOp, RegionId, ValueId, ZirModule,
    ZirType,
};

use super::fuse_map_queries;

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
fn f_unk() -> EdgeFact {
    EdgeFact::unknown()
}
fn p(fact: EdgeFact) -> ParamSpec {
    ParamSpec { name: None, fact }
}
fn ep(
    b: &mut ModuleBuilder,
    r: RegionId,
    op: PrimOp,
    ins: &[ValueId],
    out: EdgeFact,
) -> Result<ValueId, Box<dyn Error>> {
    Ok(b.emit_prim(r, op, ins, out, sp())?.1)
}
fn count_prim(m: &ZirModule, target: PrimOp) -> usize {
    m.nodes
        .values()
        .filter(|n| n.kind == NodeKind::Prim(target))
        .count()
}

#[test]
fn law_a_set_union_inter_diff_contains_fuses_and_eliminates_intermediates() -> Res {
    let mut interner = Interner::new();
    let mut b = ModuleBuilder::new();
    let (f_main, body, ps) = b.begin_function(
        interner.intern("main"),
        &[p(f_unk()), p(f_unk()), p(f_int())],
        true,
        sp(),
    )?;
    let (sa, sb, x) = (ps[0], ps[1], ps[2]);
    let u = ep(&mut b, body, PrimOp::SetUnion, &[sa, sb], f_unk())?;
    let cu = ep(&mut b, body, PrimOp::SetContains, &[u, x], f_bool())?;
    let i = ep(&mut b, body, PrimOp::SetInter, &[sa, sb], f_unk())?;
    let ci = ep(&mut b, body, PrimOp::SetContains, &[i, x], f_bool())?;
    let d = ep(&mut b, body, PrimOp::SetDiff, &[sa, sb], f_unk())?;
    let cd = ep(&mut b, body, PrimOp::SetContains, &[d, x], f_bool())?;
    b.set_region_results(body, &[cu, ci, cd])?;
    b.set_entry(f_main);
    let mut module = b.finish();

    let rep = fuse_map_queries(&mut module)?;
    assert!(rep.changed());
    assert_eq!(rep.set_algebra_fused, 3);
    assert_eq!(rep.dead_intermediates_eliminated, 3);
    assert_eq!(count_prim(&module, PrimOp::SetUnion), 0);
    assert_eq!(count_prim(&module, PrimOp::SetInter), 0);
    assert_eq!(count_prim(&module, PrimOp::SetDiff), 0);
    assert_eq!(count_prim(&module, PrimOp::SetContains), 6);
    assert_eq!(count_prim(&module, PrimOp::Or), 1);
    assert_eq!(count_prim(&module, PrimOp::And), 2);
    assert_eq!(count_prim(&module, PrimOp::Not), 1);
    Ok(())
}

#[test]
fn law_a_nested_set_algebra_fuses_in_fixpoint() -> Res {
    let mut interner = Interner::new();
    let mut b = ModuleBuilder::new();
    let (f_main, body, ps) = b.begin_function(
        interner.intern("main"),
        &[p(f_unk()), p(f_unk()), p(f_unk()), p(f_int())],
        true,
        sp(),
    )?;
    let (sa, sb, sc, x) = (ps[0], ps[1], ps[2], ps[3]);
    let ab = ep(&mut b, body, PrimOp::SetUnion, &[sa, sb], f_unk())?;
    let abc = ep(&mut b, body, PrimOp::SetDiff, &[ab, sc], f_unk())?;
    let q = ep(&mut b, body, PrimOp::SetContains, &[abc, x], f_bool())?;
    b.set_region_results(body, &[q])?;
    b.set_entry(f_main);
    let mut module = b.finish();

    let rep = fuse_map_queries(&mut module)?;
    assert_eq!(rep.set_algebra_fused, 2);
    assert_eq!(rep.dead_intermediates_eliminated, 2);
    assert_eq!(count_prim(&module, PrimOp::SetUnion), 0);
    assert_eq!(count_prim(&module, PrimOp::SetDiff), 0);
    assert_eq!(count_prim(&module, PrimOp::SetContains), 3);
    Ok(())
}

#[test]
fn law_a_escaping_set_is_not_fused() -> Res {
    let mut interner = Interner::new();
    let mut b = ModuleBuilder::new();
    let (f_main, body, ps) = b.begin_function(
        interner.intern("main"),
        &[p(f_unk()), p(f_unk()), p(f_int())],
        true,
        sp(),
    )?;
    let u = ep(&mut b, body, PrimOp::SetUnion, &[ps[0], ps[1]], f_unk())?;
    let q = ep(&mut b, body, PrimOp::SetContains, &[u, ps[2]], f_bool())?;
    b.set_region_results(body, &[u, q])?;
    b.set_entry(f_main);
    let mut module = b.finish();

    let rep = fuse_map_queries(&mut module)?;
    assert!(!rep.changed());
    assert_eq!(count_prim(&module, PrimOp::SetUnion), 1);
    assert_eq!(count_prim(&module, PrimOp::SetContains), 1);
    Ok(())
}

#[test]
fn law_b_map_set_remove_same_key_and_distinct_or_float_key_guards() -> Res {
    let mut interner = Interner::new();
    let mut b = ModuleBuilder::new();
    let (f_main, body, ps) = b.begin_function(
        interner.intern("main"),
        &[p(f_unk()), p(f_int()), p(f_int()), p(f_int()), p(f_f64())],
        true,
        sp(),
    )?;
    let (m, k1, k2, v, fk) = (ps[0], ps[1], ps[2], ps[3], ps[4]);

    let m_ins = ep(&mut b, body, PrimOp::MapSet, &[m, k1, v], f_unk())?;
    let g_same = ep(&mut b, body, PrimOp::MapGet, &[m_ins, k1], f_int())?;
    let c_same = ep(&mut b, body, PrimOp::MapContains, &[m_ins, k1], f_bool())?;

    let m_rem = ep(&mut b, body, PrimOp::MapRemove, &[m, k1], f_unk())?;
    let c_rem = ep(&mut b, body, PrimOp::MapContains, &[m_rem, k1], f_bool())?;

    // Distinct SSA key k2 != k1 must NOT fold (preserves #notFound semantics).
    let m_diff = ep(&mut b, body, PrimOp::MapSet, &[m, k1, v], f_unk())?;
    let g_diff = ep(&mut b, body, PrimOp::MapGet, &[m_diff, k2], f_unk())?;

    // Float key must NOT fold (preserves NaN key-equality semantics).
    let m_flt = ep(&mut b, body, PrimOp::MapSet, &[m, fk, v], f_unk())?;
    let c_flt = ep(&mut b, body, PrimOp::MapContains, &[m_flt, fk], f_bool())?;

    b.set_region_results(body, &[g_same, c_same, c_rem, g_diff, c_flt])?;
    b.set_entry(f_main);
    let mut module = b.finish();

    let rep = fuse_map_queries(&mut module)?;
    assert_eq!(rep.map_update_folded, 3);
    assert_eq!(rep.dead_intermediates_eliminated, 2);
    assert_eq!(count_prim(&module, PrimOp::MapGet), 1);
    assert_eq!(count_prim(&module, PrimOp::MapContains), 1);
    assert_eq!(count_prim(&module, PrimOp::MapRemove), 0);
    // g_same was replaced directly by v in region results.
    assert_eq!(module.regions.get(body).map(|r| r.results[0]), Some(v));
    // c_same -> Bool(true), c_rem -> Bool(false).
    let has_true = module.consts.values().any(|c| *c == ConstVal::Bool(true));
    let has_false = module.consts.values().any(|c| *c == ConstVal::Bool(false));
    assert!(has_true && has_false);
    Ok(())
}

#[test]
fn law_c_map_keys_values_len_fuses_and_respects_escaping_array() -> Res {
    let mut interner = Interner::new();
    let mut b = ModuleBuilder::new();
    let (f_main, body, ps) = b.begin_function(
        interner.intern("main"),
        &[p(f_unk()), p(f_unk())],
        true,
        sp(),
    )?;
    let (m1, m2) = (ps[0], ps[1]);

    let ks = ep(&mut b, body, PrimOp::MapKeys, &[m1], f_unk())?;
    let lk = ep(&mut b, body, PrimOp::ArrayLen, &[ks], f_int())?;
    let vs = ep(&mut b, body, PrimOp::MapValues, &[m1], f_unk())?;
    let lv = ep(&mut b, body, PrimOp::ArrayLen, &[vs], f_int())?;

    // Escaping MapKeys(m2) stays live, while ArrayLen still becomes MapLen(m2).
    let ks_esc = ep(&mut b, body, PrimOp::MapKeys, &[m2], f_unk())?;
    let lk_esc = ep(&mut b, body, PrimOp::ArrayLen, &[ks_esc], f_int())?;

    b.set_region_results(body, &[lk, lv, lk_esc, ks_esc])?;
    b.set_entry(f_main);
    let mut module = b.finish();

    let rep = fuse_map_queries(&mut module)?;
    assert_eq!(rep.map_proj_len_fused, 3);
    assert_eq!(rep.dead_intermediates_eliminated, 2);
    assert_eq!(count_prim(&module, PrimOp::ArrayLen), 0);
    assert_eq!(count_prim(&module, PrimOp::MapLen), 3);
    assert_eq!(count_prim(&module, PrimOp::MapValues), 0);
    assert_eq!(count_prim(&module, PrimOp::MapKeys), 1);
    Ok(())
}

#[test]
fn cryptosafe_function_is_skipped() -> Res {
    let mut interner = Interner::new();
    let mut b = ModuleBuilder::new();
    let (f_main, body, ps) = b.begin_function(
        interner.intern("secret_query"),
        &[p(f_unk()), p(f_unk()), p(f_int())],
        true,
        sp(),
    )?;
    let u = ep(&mut b, body, PrimOp::SetUnion, &[ps[0], ps[1]], f_unk())?;
    let q = ep(&mut b, body, PrimOp::SetContains, &[u, ps[2]], f_bool())?;
    b.set_region_results(body, &[q])?;
    b.set_entry(f_main);
    let mut module = b.finish();
    module.cryptosafe_funcs.push(f_main);

    let rep = fuse_map_queries(&mut module)?;
    assert!(!rep.changed());
    assert_eq!(rep.cryptosafe_skipped, 1);
    assert_eq!(count_prim(&module, PrimOp::SetUnion), 1);
    Ok(())
}
