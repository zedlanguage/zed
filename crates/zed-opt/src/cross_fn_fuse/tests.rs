//! Unit tests for inter-procedural producer-consumer collection deforestation,
//! stream consumer hoisting, downstream Weld fallback, atomic rollback, and
//! fail-closed negative controls (`Wave O24`).

#![forbid(unsafe_code)]

use std::error::Error;

use zed_intern::{Interner, SymId};
use zed_num::Int;
use zed_span::Span;
use zed_zir::builder::{ModuleBuilder, ParamSpec};
use zed_zir::{
    ApplyTarget, ConstVal, EdgeFact, ElseArm, FuncId, PrimOp, RegionId, RegionKind, ValueId,
    ZirModule, ZirType, validate_module,
};

use super::lower::count_collection_producers;
use super::{
    CollectionRole, CrossFnFuseConfig, classify_module_collection_roles,
    fuse_cross_function_collections,
};

pub(super) type TestRes = Result<(), Box<dyn Error>>;

pub(super) fn sp() -> Span {
    Span::synthetic()
}
pub(super) fn f_int() -> EdgeFact {
    EdgeFact::typed(ZirType::Int)
}
pub(super) fn f_bool() -> EdgeFact {
    EdgeFact::typed(ZirType::Bool)
}
pub(super) fn f_arr() -> EdgeFact {
    EdgeFact::typed(ZirType::Array(Box::new(ZirType::Int)))
}
pub(super) fn pspec(sym: u32, fact: EdgeFact) -> ParamSpec {
    ParamSpec {
        name: Some(SymId(sym)),
        fact,
    }
}

pub(super) fn c_int(
    b: &mut ModuleBuilder,
    rid: RegionId,
    n: i64,
) -> Result<ValueId, Box<dyn Error>> {
    Ok(
        b.emit_const(rid, ConstVal::Int(Int::from(n)), f_int(), sp())?
            .1,
    )
}

pub(super) fn call1(
    b: &mut ModuleBuilder,
    rid: RegionId,
    fid: FuncId,
    arg: ValueId,
    fact: EdgeFact,
) -> Result<ValueId, Box<dyn Error>> {
    Ok(
        b.emit_apply(rid, ApplyTarget::Direct(fid), &[arg], &[fact], sp())?
            .1[0],
    )
}

/// Emits a guarded `for`-style map or filter-map function `xs -> [x * scale (+ keep_even)]`.
pub(super) fn add_map_or_filter_fn(
    b: &mut ModuleBuilder,
    sym: u32,
    scale: i64,
    even_only: bool,
) -> Result<FuncId, Box<dyn Error>> {
    let (fid, body, ps) = b.begin_function(SymId(sym), &[pspec(1, f_arr())], false, sp())?;
    let c0 = c_int(b, body, 0)?;
    let (_, empty) = b.emit_prim(body, PrimOp::ArrayMake, &[], f_arr(), sp())?;
    let (_, len) = b.emit_prim(body, PrimOp::ArrayLen, &[ps[0]], f_int(), sp())?;
    let (_, gt0) = b.emit_prim(body, PrimOp::Lt, &[c0, len], f_bool(), sp())?;
    let g_specs = [
        pspec(2, f_int()),
        pspec(3, f_int()),
        pspec(4, f_arr()),
        pspec(5, f_arr()),
    ];
    let (br_z, pz) = b.create_region(RegionKind::GammaBranch, &g_specs)?;
    b.set_region_results(br_z, &[pz[3]])?;
    let (br_r, pr) = b.create_region(RegionKind::GammaBranch, &g_specs)?;
    let (tb, tp) = b.create_region(RegionKind::ThetaBody, &g_specs)?;
    let (_, elem) = b.emit_prim(tb, PrimOp::ArrayGet, &[tp[2], tp[0]], f_int(), sp())?;
    let cs = c_int(b, tb, scale)?;
    let (_, scaled) = b.emit_prim(tb, PrimOp::Mul, &[elem, cs], f_int(), sp())?;
    let next_arr = if even_only {
        let (c2, z0) = (c_int(b, tb, 2)?, c_int(b, tb, 0)?);
        let (_, rem) = b.emit_prim(tb, PrimOp::Mod, &[scaled, c2], f_int(), sp())?;
        let (_, ok) = b.emit_prim(tb, PrimOp::Eq, &[rem, z0], f_bool(), sp())?;
        let (fb0, fp0) = b.create_region(RegionKind::GammaBranch, &[pspec(6, f_arr())])?;
        b.set_region_results(fb0, &[fp0[0]])?;
        let (fb1, fp1) = b.create_region(RegionKind::GammaBranch, &[pspec(6, f_arr())])?;
        let (_, pushed) = b.emit_prim(fb1, PrimOp::ArrayPush, &[fp1[0], scaled], f_arr(), sp())?;
        b.set_region_results(fb1, &[pushed])?;
        b.emit_gamma(tb, ok, &[tp[3]], &[fb0, fb1], &[f_arr()], sp())?
            .1[0]
    } else {
        b.emit_prim(tb, PrimOp::ArrayPush, &[tp[3], scaled], f_arr(), sp())?
            .1
    };
    let c1 = c_int(b, tb, 1)?;
    let (_, ni) = b.emit_prim(tb, PrimOp::Add, &[tp[0], c1], f_int(), sp())?;
    let (_, cont) = b.emit_prim(tb, PrimOp::Lt, &[ni, tp[1]], f_bool(), sp())?;
    b.set_region_results(tb, &[cont, ni, tp[1], tp[2], next_arr])?;
    let (_, touts) = b.emit_theta(br_r, tb, &pr, &[f_int(), f_int(), f_arr(), f_arr()], sp())?;
    b.set_region_results(br_r, &[touts[3]])?;
    let (_, gouts) = b.emit_gamma(
        body,
        gt0,
        &[c0, len, ps[0], empty],
        &[br_z, br_r],
        &[f_arr()],
        sp(),
    )?;
    let (_, tup) = b.emit_prim(
        body,
        PrimOp::TupleMake,
        &[gouts[0]],
        EdgeFact::default(),
        sp(),
    )?;
    let (_, proj) = b.emit_prim(body, PrimOp::TupleGet(0), &[tup], f_arr(), sp())?;
    b.set_region_results(body, &[proj])?;
    Ok(fid)
}

/// Emits a `for`-range generator `gen_squares(n)` using `0..<n` (`RangeMake` + `RangeGet`).
fn add_range_gen_fn(b: &mut ModuleBuilder, sym: u32) -> Result<FuncId, Box<dyn Error>> {
    let f_rng = EdgeFact::typed(ZirType::Range(Box::new(ZirType::Int)));
    let (fid, body, ps) = b.begin_function(SymId(sym), &[pspec(1, f_int())], false, sp())?;
    let c0 = c_int(b, body, 0)?;
    let (_, rng) = b.emit_prim(
        body,
        PrimOp::RangeMake { inclusive: false },
        &[c0, ps[0]],
        f_rng.clone(),
        sp(),
    )?;
    let (_, empty) = b.emit_prim(body, PrimOp::ArrayMake, &[], f_arr(), sp())?;
    let (_, rlen) = b.emit_prim(body, PrimOp::RangeLen, &[rng], f_int(), sp())?;
    let (_, gt0) = b.emit_prim(body, PrimOp::Lt, &[c0, rlen], f_bool(), sp())?;
    let specs = [
        pspec(2, f_int()),
        pspec(3, f_int()),
        pspec(4, f_rng.clone()),
        pspec(5, f_arr()),
    ];
    let (br_z, pz) = b.create_region(RegionKind::GammaBranch, &specs)?;
    b.set_region_results(br_z, &[pz[3]])?;
    let (br_r, pr) = b.create_region(RegionKind::GammaBranch, &specs)?;
    let (tb, tp) = b.create_region(RegionKind::ThetaBody, &specs)?;
    let (_, rv) = b.emit_prim(tb, PrimOp::RangeGet, &[tp[2], tp[0]], f_int(), sp())?;
    let (_, sq) = b.emit_prim(tb, PrimOp::Mul, &[rv, rv], f_int(), sp())?;
    let (_, pushed) = b.emit_prim(tb, PrimOp::ArrayPush, &[tp[3], sq], f_arr(), sp())?;
    let c1 = c_int(b, tb, 1)?;
    let (_, ni) = b.emit_prim(tb, PrimOp::Add, &[tp[0], c1], f_int(), sp())?;
    let (_, cont) = b.emit_prim(tb, PrimOp::Lt, &[ni, tp[1]], f_bool(), sp())?;
    b.set_region_results(tb, &[cont, ni, tp[1], tp[2], pushed])?;
    let (_, touts) = b.emit_theta(br_r, tb, &pr, &[f_int(), f_int(), f_rng, f_arr()], sp())?;
    b.set_region_results(br_r, &[touts[3]])?;
    let (_, gouts) = b.emit_gamma(
        body,
        gt0,
        &[c0, rlen, rng, empty],
        &[br_z, br_r],
        &[f_arr()],
        sp(),
    )?;
    b.set_region_results(body, &[gouts[0]])?;
    Ok(fid)
}

fn emit_else_guarded_get(
    b: &mut ModuleBuilder,
    tb: RegionId,
    arr: ValueId,
    idx: ValueId,
) -> Result<(ValueId, ValueId), Box<dyn Error>> {
    let (eb, _) = b.create_region(RegionKind::ElseBody, &[])?;
    let (_, ag) = b.emit_prim(eb, PrimOp::ArrayGet, &[arr, idx], f_int(), sp())?;
    b.set_region_results(eb, &[ag])?;
    let (hb, _) = b.create_region(RegionKind::ElseHandler, &[pspec(7, EdgeFact::default())])?;
    let hz = c_int(b, hb, 0)?;
    b.set_region_results(hb, &[hz])?;
    let arm = ElseArm {
        atom: SymId(99),
        handler: hb,
    };
    let elem = b
        .emit_else_handle(tb, eb, &[arm], None, &[], &[f_int()], sp())?
        .1[0];
    let d0 = c_int(b, tb, 0)?;
    let (_, dm) = b.emit_prim(tb, PrimOp::ArrayMake, &[d0], f_arr(), sp())?;
    let (_, ds) = b.emit_prim(tb, PrimOp::ArraySet, &[dm, d0, elem], f_arr(), sp())?;
    Ok((elem, ds))
}

/// Emits a counted fold consumer `zs -> sum(zs[j] (+ j if use_idx))` with optional `ElseHandle`
/// + dead `locals_buf` slot, or `step = 2` for rollback testing.
pub(super) fn add_fold_consumer_fn(
    b: &mut ModuleBuilder,
    sym: u32,
    use_idx: bool,
    with_else_and_dead_slot: bool,
    step: i64,
) -> Result<FuncId, Box<dyn Error>> {
    let (fid, body, _) = b.begin_function(SymId(sym), &[pspec(1, f_arr())], false, sp())?;
    let (_, zs) = b.emit_load_param(body, 0, f_arr(), sp())?;
    let c0 = c_int(b, body, 0)?;
    let (_, len) = b.emit_prim(body, PrimOp::ArrayLen, &[zs], f_int(), sp())?;
    let (_, gt0) = b.emit_prim(body, PrimOp::Gt, &[len, c0], f_bool(), sp())?;
    let (_, dead_init) = b.emit_prim(body, PrimOp::ArrayMake, &[c0], f_arr(), sp())?;
    let specs = [
        pspec(2, f_int()),
        pspec(3, f_int()),
        pspec(4, f_arr()),
        pspec(5, f_int()),
        pspec(6, f_arr()),
    ];
    let (br_z, pz) = b.create_region(RegionKind::GammaBranch, &specs)?;
    b.set_region_results(br_z, &[pz[3]])?;
    let (br_r, pr) = b.create_region(RegionKind::GammaBranch, &specs)?;
    let (tb, tp) = b.create_region(RegionKind::ThetaBody, &specs)?;
    let (elem, next_dead) = if with_else_and_dead_slot {
        emit_else_guarded_get(b, tb, tp[2], tp[0])?
    } else {
        (
            b.emit_prim(tb, PrimOp::ArrayGet, &[tp[2], tp[0]], f_int(), sp())?
                .1,
            tp[4],
        )
    };
    let contrib = if use_idx {
        b.emit_prim(tb, PrimOp::Add, &[elem, tp[0]], f_int(), sp())?
            .1
    } else {
        elem
    };
    let (_, next_acc) = b.emit_prim(tb, PrimOp::Add, &[tp[3], contrib], f_int(), sp())?;
    let cs = c_int(b, tb, step)?;
    let (_, nj) = b.emit_prim(tb, PrimOp::Add, &[tp[0], cs], f_int(), sp())?;
    let (_, blen) = b.emit_prim(tb, PrimOp::ArrayLen, &[tp[2]], f_int(), sp())?;
    let (_, cont) = b.emit_prim(tb, PrimOp::Lt, &[nj, blen], f_bool(), sp())?;
    b.set_region_results(tb, &[cont, nj, tp[1], tp[2], next_acc, next_dead])?;
    let (_, touts) = b.emit_theta(
        br_r,
        tb,
        &pr,
        &[f_int(), f_int(), f_arr(), f_int(), f_arr()],
        sp(),
    )?;
    b.set_region_results(br_r, &[touts[3]])?;
    let (_, gouts) = b.emit_gamma(
        body,
        gt0,
        &[c0, len, zs, c0, dead_init],
        &[br_z, br_r],
        &[f_int()],
        sp(),
    )?;
    let (_, ct) = b.emit_const(body, ConstVal::Bool(true), f_bool(), sp())?;
    let (fz, fpz) = b.create_region(RegionKind::GammaBranch, &[pspec(8, f_int())])?;
    b.set_region_results(fz, &[fpz[0]])?;
    let (fr, fpr) = b.create_region(RegionKind::GammaBranch, &[pspec(8, f_int())])?;
    b.set_region_results(fr, &[fpr[0]])?;
    let (_, facet) = b.emit_gamma(body, ct, &[gouts[0]], &[fz, fr], &[f_int()], sp())?;
    b.set_region_results(body, &[facet[0]])?;
    Ok(fid)
}

fn has_array_push(module: &ZirModule, body: RegionId) -> bool {
    count_collection_producers(module, body) > 0
}

#[test]
fn role_classification_and_2stage_3stage_range_and_horizontal_fusion() -> TestRes {
    let interner = Interner::new();
    let mut b = ModuleBuilder::new();
    let prod = add_map_or_filter_fn(&mut b, 10, 3, false)?;
    let filt = add_map_or_filter_fn(&mut b, 11, 1, true)?;
    let rgen = add_range_gen_fn(&mut b, 12)?;
    let cons_plain = add_fold_consumer_fn(&mut b, 13, false, true, 1)?;
    let cons_idx = add_fold_consumer_fn(&mut b, 14, true, false, 1)?;

    let (main_fid, mbody, mps) = b.begin_function(
        SymId(20),
        &[pspec(1, f_arr()), pspec(2, f_int())],
        true,
        sp(),
    )?;
    let p1 = call1(&mut b, mbody, prod, mps[0], f_arr())?;
    let p2 = call1(&mut b, mbody, filt, p1, f_arr())?;
    let s3 = call1(&mut b, mbody, cons_plain, p2, f_int())?;
    let rg = call1(&mut b, mbody, rgen, mps[1], f_arr())?;
    let sr = call1(&mut b, mbody, cons_plain, rg, f_int())?;
    let ph = call1(&mut b, mbody, prod, mps[0], f_arr())?;
    let ha = call1(&mut b, mbody, cons_plain, ph, f_int())?;
    let hb = call1(&mut b, mbody, cons_idx, ph, f_int())?;
    let (_, t1) = b.emit_prim(mbody, PrimOp::Add, &[s3, sr], f_int(), sp())?;
    let (_, t2) = b.emit_prim(mbody, PrimOp::Add, &[ha, hb], f_int(), sp())?;
    let (_, res) = b.emit_prim(mbody, PrimOp::Add, &[t1, t2], f_int(), sp())?;
    b.set_region_results(mbody, &[res])?;
    b.set_entry(main_fid);
    let module = b.finish();

    let cfg = CrossFnFuseConfig::release();
    let roles = classify_module_collection_roles(&module, &cfg);
    assert_eq!(
        roles[0],
        CollectionRole::CollectionTransformer { param_idx: 0 }
    );
    assert_eq!(roles[2], CollectionRole::CollectionProducer);
    assert_eq!(
        roles[3],
        CollectionRole::CollectionConsumer { param_idx: 0 }
    );
    assert!(roles[0].is_producer() && roles[0].is_consumer());
    assert_eq!(roles[0].consumed_param(), Some(0));
    assert_eq!(roles[2].consumed_param(), None);

    let out = fuse_cross_function_collections(&module, &interner, &cfg)?;
    validate_module(&out.module)?;
    assert_eq!(out.stats.cross_fn_collections_fused, 3);
    assert!(out.stats.cross_fn_intermediate_arrays_eliminated >= 4);
    assert_eq!(out.stats.horizontal_fusions, 1);
    assert_eq!(out.stats.range_stream_hoists, 1);
    assert_eq!(out.stats.rollbacks, 0);
    let main_body = out.module.funcs.get(main_fid).ok_or("missing main")?.body;
    assert!(!has_array_push(&out.module, main_body));
    Ok(())
}

#[test]
fn audit_s2_trivial_gamma_refuses_fallible_unknown_and_impure_predicates()
-> Result<(), zed_zir::ZirError> {
    use crate::cross_fn_fuse::simplify::try_fold_trivial_gamma;
    use zed_hash::FastHashMap;
    use zed_intern::Interner;
    use zed_span::Span;
    use zed_zir::{EdgeFact, ModuleBuilder, ParamSpec, Purity, RegionKind, ZirType};

    let sp = Span::synthetic();
    let mut intern = Interner::new();
    let dz = intern.intern("divByZero");
    let cases = [
        (
            EdgeFact::typed(ZirType::Union(vec![ZirType::Bool, ZirType::Atom(Some(dz))])),
            false,
        ),
        (EdgeFact::default(), false),
        (
            EdgeFact {
                purity: Purity::Impure,
                ..EdgeFact::typed(ZirType::Bool)
            },
            false,
        ),
        (EdgeFact::typed(ZirType::Bool), true),
    ];
    let int_ps = [ParamSpec {
        name: None,
        fact: EdgeFact::typed(ZirType::Int),
    }];
    for (pred_fact, expect_fold) in cases {
        let mut b = ModuleBuilder::new();
        let (_, root, pv) = b.begin_function(
            intern.intern("g"),
            &[
                ParamSpec {
                    name: None,
                    fact: pred_fact,
                },
                int_ps[0].clone(),
            ],
            true,
            sp,
        )?;
        let (b0, p0) = b.create_region(RegionKind::GammaBranch, &int_ps)?;
        b.set_region_results(b0, &[p0[0]])?;
        let (b1, p1) = b.create_region(RegionKind::GammaBranch, &int_ps)?;
        b.set_region_results(b1, &[p1[0]])?;
        let (gnid, gouts) = b.emit_gamma(
            root,
            pv[0],
            &[pv[1]],
            &[b0, b1],
            &[EdgeFact::typed(ZirType::Int)],
            sp,
        )?;
        b.set_region_results(root, &gouts)?;
        let m = b.finish();
        let folded = match m.nodes.get(gnid).map(|n| n.kind) {
            Some(zed_zir::NodeKind::Gamma { branches }) => {
                try_fold_trivial_gamma(&m, gnid, branches, &FastHashMap::default())
            }
            _ => None,
        };
        assert_eq!(folded.is_some(), expect_fold);
    }
    Ok(())
}
