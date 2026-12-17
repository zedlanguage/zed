//! Targeted coverage tests (Part A) for Law M2c Map-to-Map pipelines
//! (`hoist_map_pipe.rs`), Gamma-branch & bare-Theta Map/Set producers
//! (`hoist_map_match.rs`, `hoist_map_emit.rs`), and multi-op `hoist_map.rs`.

#![forbid(unsafe_code)]

use zed_intern::{Interner, SymId};
use zed_num::CanonF64;
use zed_zir::builder::ModuleBuilder;
use zed_zir::{
    ConstVal, EdgeFact, ElseArm, FuncId, NodeKind, PrimOp, RegionKind, ZirModule, ZirType,
    validate_module,
};

use super::tests::{TestRes, c_int, call1, f_arr, f_bool, f_int, pspec, sp};
use super::{CrossFnFuseConfig, fuse_cross_function_collections};

fn f_map() -> EdgeFact {
    EdgeFact::typed(ZirType::Map(Box::new(ZirType::Int), Box::new(ZirType::Int)))
}
fn f_set() -> EdgeFact {
    EdgeFact::typed(ZirType::Set(Box::new(ZirType::Int)))
}
fn f_f64() -> EdgeFact {
    EdgeFact::typed(ZirType::F64)
}
fn count_prim(m: &ZirModule, fid: FuncId, target: PrimOp) -> usize {
    let Some(body) = m.funcs.get(fid).map(|f| f.body) else {
        return 0;
    };
    super::clone::collect_subtree_regions(m, body)
        .into_iter()
        .filter_map(|r| m.regions.get(r))
        .flat_map(|reg| reg.nodes.iter().copied())
        .filter(|&n| m.nodes.get(n).map(|x| x.kind) == Some(NodeKind::Prim(target)))
        .count()
}

/// Emits a guarded or bare Map producer with optional Gamma branch and optional MapRemove.
fn add_gamma_map_producer(
    b: &mut ModuleBuilder,
    sym: u32,
    bare_theta: bool,
    with_gamma: bool,
    captured_in_gamma: bool,
    gamma_remove: bool,
    pre_gamma_set: bool,
) -> Result<FuncId, Box<dyn std::error::Error>> {
    let (fid, body, ps) = b.begin_function(SymId(sym), &[pspec(1, f_int())], false, sp())?;
    let c0 = c_int(b, body, 0)?;
    let (_, empty_m) = b.emit_prim(body, PrimOp::MapMake, &[], f_map(), sp())?;
    let (tb, tp) = b.create_region(
        RegionKind::ThetaBody,
        &[pspec(2, f_int()), pspec(3, f_int()), pspec(4, f_map())],
    )?;
    let c1 = c_int(b, tb, 1)?;
    let c2 = c_int(b, tb, 2)?;
    let (_, key) = b.emit_prim(tb, PrimOp::Add, &[tp[0], c1], f_int(), sp())?;
    let (_, val) = b.emit_prim(tb, PrimOp::Mul, &[tp[0], c2], f_int(), sp())?;
    let m_base = if pre_gamma_set {
        b.emit_prim(tb, PrimOp::MapSet, &[tp[2], key, val], f_map(), sp())?
            .1
    } else {
        tp[2]
    };
    let m_next = if with_gamma {
        let (_, eq) = b.emit_prim(tb, PrimOp::Eq, &[tp[0], c2], f_bool(), sp())?;
        if captured_in_gamma {
            let (b0, _) = b.create_region(RegionKind::GammaBranch, &[])?;
            b.set_region_results(b0, &[m_base])?;
            let (b1, _) = b.create_region(RegionKind::GammaBranch, &[])?;
            let (_, m1) = if gamma_remove {
                b.emit_prim(b1, PrimOp::MapRemove, &[m_base, key], f_map(), sp())?
            } else {
                b.emit_prim(b1, PrimOp::MapSet, &[m_base, key, val], f_map(), sp())?
            };
            b.set_region_results(b1, &[m1])?;
            b.emit_gamma(tb, eq, &[], &[b0, b1], &[f_map()], sp())?.1[0]
        } else {
            let (b0, p0) = b.create_region(RegionKind::GammaBranch, &[pspec(5, f_map())])?;
            b.set_region_results(b0, &[p0[0]])?;
            let (b1, p1) = b.create_region(RegionKind::GammaBranch, &[pspec(6, f_map())])?;
            let (_, m1) = if gamma_remove {
                b.emit_prim(b1, PrimOp::MapRemove, &[p1[0], key], f_map(), sp())?
            } else {
                b.emit_prim(b1, PrimOp::MapSet, &[p1[0], key, val], f_map(), sp())?
            };
            b.set_region_results(b1, &[m1])?;
            b.emit_gamma(tb, eq, &[m_base], &[b0, b1], &[f_map()], sp())?
                .1[0]
        }
    } else {
        b.emit_prim(tb, PrimOp::MapSet, &[m_base, key, val], f_map(), sp())?
            .1
    };
    let (_, ni) = b.emit_prim(tb, PrimOp::Add, &[tp[0], c1], f_int(), sp())?;
    let (_, cont) = b.emit_prim(tb, PrimOp::Lt, &[ni, tp[1]], f_bool(), sp())?;
    b.set_region_results(tb, &[cont, ni, tp[1], m_next])?;
    if bare_theta {
        let (_, touts) = b.emit_theta(
            body,
            tb,
            &[c0, ps[0], empty_m],
            &[f_int(), f_int(), f_map()],
            sp(),
        )?;
        b.set_region_results(body, &[touts[2]])?;
    } else {
        let (_, ok) = b.emit_prim(body, PrimOp::Lt, &[c0, ps[0]], f_bool(), sp())?;
        let (bz, pz) = b.create_region(
            RegionKind::GammaBranch,
            &[pspec(7, f_int()), pspec(8, f_map())],
        )?;
        b.set_region_results(bz, &[pz[1]])?;
        let (br, pr) = b.create_region(
            RegionKind::GammaBranch,
            &[pspec(9, f_int()), pspec(10, f_map())],
        )?;
        let c0r = c_int(b, br, 0)?;
        let (_, touts) = b.emit_theta(
            br,
            tb,
            &[c0r, pr[0], pr[1]],
            &[f_int(), f_int(), f_map()],
            sp(),
        )?;
        b.set_region_results(br, &[touts[2]])?;
        let (_, gouts) = b.emit_gamma(body, ok, &[ps[0], empty_m], &[bz, br], &[f_map()], sp())?;
        b.set_region_results(body, &[gouts[0]])?;
    }
    Ok(fid)
}

/// Emits Law M2c Map-to-Map transform consumer `m2 = transform(prod(n), k_off)` then `m2.len`.
fn add_m2c_pipeline_caller(
    b: &mut ModuleBuilder,
    sym: u32,
    prod_fid: FuncId,
    swap_order: bool,
) -> Result<FuncId, Box<dyn std::error::Error>> {
    let (fid, body, ps) = b.begin_function(
        SymId(sym),
        &[pspec(1, f_int()), pspec(2, f_int())],
        false,
        sp(),
    )?;
    let m1 = call1(b, body, prod_fid, ps[0], f_map())?;
    let c0 = c_int(b, body, 0)?;
    let (_, m2_init) = b.emit_prim(body, PrimOp::MapMake, &[], f_map(), sp())?;
    let (_, ks) = b.emit_prim(body, PrimOp::MapKeys, &[m1], f_arr(), sp())?;
    let (_, len) = b.emit_prim(body, PrimOp::ArrayLen, &[ks], f_int(), sp())?;
    let (_, cmp) = b.emit_prim(body, PrimOp::Lt, &[c0, len], f_bool(), sp())?;
    let (bz, pz) = b.create_region(
        RegionKind::GammaBranch,
        &[
            pspec(10, f_arr()),
            pspec(11, f_map()),
            pspec(12, f_map()),
            pspec(13, f_int()),
        ],
    )?;
    b.set_region_results(bz, &[pz[2]])?;
    let (br, pr) = b.create_region(
        RegionKind::GammaBranch,
        &[
            pspec(14, f_arr()),
            pspec(15, f_map()),
            pspec(16, f_map()),
            pspec(17, f_int()),
        ],
    )?;
    let c0r = c_int(b, br, 0)?;
    let (tb, tp) = b.create_region(
        RegionKind::ThetaBody,
        &[
            pspec(20, f_int()),
            pspec(21, f_arr()),
            pspec(22, f_map()),
            pspec(23, f_map()),
            pspec(24, f_int()),
        ],
    )?;
    let (_, k) = b.emit_prim(tb, PrimOp::ArrayGet, &[tp[1], tp[0]], f_int(), sp())?;
    let (_, v) = b.emit_prim(tb, PrimOp::MapGet, &[tp[2], k], f_int(), sp())?;
    let c3 = c_int(b, tb, 3)?;
    let (_, v_mul) = b.emit_prim(tb, PrimOp::Mul, &[v, c3], f_int(), sp())?;
    let (_, v_out) = b.emit_prim(tb, PrimOp::Add, &[v_mul, tp[4]], f_int(), sp())?;
    let (_, m2_next) = b.emit_prim(tb, PrimOp::MapSet, &[tp[3], k, v_out], f_map(), sp())?;
    let c1 = c_int(b, tb, 1)?;
    let (_, nj) = b.emit_prim(tb, PrimOp::Add, &[tp[0], c1], f_int(), sp())?;
    let (_, klen) = b.emit_prim(tb, PrimOp::ArrayLen, &[tp[1]], f_int(), sp())?;
    let (_, cont) = b.emit_prim(tb, PrimOp::Lt, &[nj, klen], f_bool(), sp())?;
    b.set_region_results(tb, &[cont, nj, tp[1], tp[2], m2_next, tp[4]])?;
    let (_, touts) = b.emit_theta(
        br,
        tb,
        &[c0r, pr[0], pr[1], pr[2], pr[3]],
        &[f_int(), f_arr(), f_map(), f_map(), f_int()],
        sp(),
    )?;
    b.set_region_results(br, &[touts[3]])?;
    let (_, gouts) = b.emit_gamma(
        body,
        cmp,
        &[ks, m1, m2_init, ps[1]],
        &[bz, br],
        &[f_map()],
        sp(),
    )?;
    let (_, out_len) = b.emit_prim(body, PrimOp::MapLen, &[gouts[0]], f_int(), sp())?;
    b.set_region_results(body, &[out_len])?;
    let _ = swap_order;
    Ok(fid)
}

#[test]
fn cov_law_m2c_map_pipeline_linear_gamma_and_bare_theta() -> TestRes {
    let mut interner = Interner::new();
    let _nf = interner.intern("notFound");
    let _em = interner.intern("empty");
    let mut b = ModuleBuilder::new();
    let p_lin = add_gamma_map_producer(&mut b, 10, false, false, false, false, false)?;
    let p_gam = add_gamma_map_producer(&mut b, 11, false, true, false, false, false)?;
    let p_bare = add_gamma_map_producer(&mut b, 12, true, false, false, false, false)?;
    let c_lin = add_m2c_pipeline_caller(&mut b, 20, p_lin, false)?;
    let c_gam = add_m2c_pipeline_caller(&mut b, 21, p_gam, false)?;
    let c_bare = add_m2c_pipeline_caller(&mut b, 22, p_bare, false)?;

    // Also test Gamma with pre-gamma set + remove & captured-in-gamma under MapContains
    let p_cap_rem = add_gamma_map_producer(&mut b, 13, false, true, true, true, true)?;
    let (c_cap, body_c, ps_c) = b.begin_function(
        SymId(23),
        &[pspec(1, f_int()), pspec(2, f_int())],
        false,
        sp(),
    )?;
    let mc = call1(&mut b, body_c, p_cap_rem, ps_c[0], f_map())?;
    let (_, has) = b.emit_prim(body_c, PrimOp::MapContains, &[mc, ps_c[1]], f_bool(), sp())?;
    b.set_region_results(body_c, &[has])?;

    // Also test ElseHandle(MapGet) with F64 value type + captured-in-gamma producer
    let (p_f64, bf, psf) = b.begin_function(SymId(14), &[pspec(1, f_int())], false, sp())?;
    let mf64 = EdgeFact::typed(ZirType::Map(Box::new(ZirType::Int), Box::new(ZirType::F64)));
    let c0f = c_int(&mut b, bf, 0)?;
    let (_, em_f) = b.emit_prim(bf, PrimOp::MapMake, &[], mf64.clone(), sp())?;
    let (tbf, tpf) = b.create_region(
        RegionKind::ThetaBody,
        &[pspec(2, f_int()), pspec(3, f_int()), pspec(4, mf64.clone())],
    )?;
    let fv = b
        .emit_const(tbf, ConstVal::F64(CanonF64::new(1.5)), f_f64(), sp())?
        .1;
    let (_, mf1) = b.emit_prim(
        tbf,
        PrimOp::MapSet,
        &[tpf[2], tpf[0], fv],
        mf64.clone(),
        sp(),
    )?;
    let c1f = c_int(&mut b, tbf, 1)?;
    let (_, nif) = b.emit_prim(tbf, PrimOp::Add, &[tpf[0], c1f], f_int(), sp())?;
    let (_, cf) = b.emit_prim(tbf, PrimOp::Lt, &[nif, tpf[1]], f_bool(), sp())?;
    b.set_region_results(tbf, &[cf, nif, tpf[1], mf1])?;
    let (_, tfo) = b.emit_theta(
        bf,
        tbf,
        &[c0f, psf[0], em_f],
        &[f_int(), f_int(), mf64.clone()],
        sp(),
    )?;
    b.set_region_results(bf, &[tfo[2]])?;

    let (c_f64, bcf, pscf) = b.begin_function(
        SymId(24),
        &[pspec(1, f_int()), pspec(2, f_int())],
        false,
        sp(),
    )?;
    let m_f = call1(&mut b, bcf, p_f64, pscf[0], mf64.clone())?;
    let (eb, ebp) = b.create_region(
        RegionKind::ElseBody,
        &[pspec(30, mf64.clone()), pspec(31, f_int())],
    )?;
    let (_, g_f) = b.emit_prim(eb, PrimOp::MapGet, &[ebp[0], ebp[1]], f_f64(), sp())?;
    b.set_region_results(eb, &[g_f])?;
    let (eh, _) = b.create_region(
        RegionKind::ElseHandler,
        &[
            pspec(32, EdgeFact::unknown()),
            pspec(33, mf64.clone()),
            pspec(34, f_int()),
        ],
    )?;
    let fz = b
        .emit_const(eh, ConstVal::F64(CanonF64::new(0.0)), f_f64(), sp())?
        .1;
    b.set_region_results(eh, &[fz])?;
    let nf_sym = interner.get("notFound").ok_or("nf")?;
    let (_, eout) = b.emit_else_handle(
        bcf,
        eb,
        &[ElseArm {
            atom: nf_sym,
            handler: eh,
        }],
        None,
        &[m_f, pscf[1]],
        &[f_f64()],
        sp(),
    )?;
    b.set_region_results(bcf, &[eout[0]])?;

    let m = b.finish();
    validate_module(&m)?;
    let stats =
        fuse_cross_function_collections(&m, &interner, &CrossFnFuseConfig::default())?.stats;
    validate_module(&m)?;
    assert_eq!(
        count_prim(&m, c_lin, PrimOp::MapMake),
        1,
        "c_lin M2c must eliminate m1"
    );
    assert_eq!(
        count_prim(&m, c_gam, PrimOp::MapMake),
        1,
        "c_gam M2c must eliminate m1"
    );
    assert_eq!(
        count_prim(&m, c_bare, PrimOp::MapMake),
        1,
        "c_bare M2c must eliminate m1"
    );
    assert_eq!(
        count_prim(&m, c_cap, PrimOp::MapMake),
        0,
        "c_cap Gamma+Remove must fuse"
    );
    assert_eq!(
        count_prim(&m, c_f64, PrimOp::MapMake),
        0,
        "c_f64 bare-Theta+F64 MapGet must fuse"
    );
    assert!(
        stats.cross_fn_intermediate_maps_eliminated >= 5,
        "stats={stats:?}"
    );
    Ok(())
}

#[test]
fn cov_gamma_set_producer_and_bare_theta_set_fusion() -> TestRes {
    let mut interner = Interner::new();
    let _em = interner.intern("empty");
    let mut b = ModuleBuilder::new();
    // Guarded Set producer with Gamma + pre-gamma insert + remove
    let (ps_fid, body, ps) = b.begin_function(SymId(30), &[pspec(1, f_int())], false, sp())?;
    let c0 = c_int(&mut b, body, 0)?;
    let (_, empty_s) = b.emit_prim(body, PrimOp::SetMake, &[], f_set(), sp())?;
    let (tb, tp) = b.create_region(
        RegionKind::ThetaBody,
        &[pspec(2, f_int()), pspec(3, f_int()), pspec(4, f_set())],
    )?;
    let c1 = c_int(&mut b, tb, 1)?;
    let c2 = c_int(&mut b, tb, 2)?;
    let (_, s1) = b.emit_prim(tb, PrimOp::SetInsert, &[tp[2], tp[0]], f_set(), sp())?;
    let (_, eq) = b.emit_prim(tb, PrimOp::Eq, &[tp[0], c2], f_bool(), sp())?;
    let (b0, p0) = b.create_region(RegionKind::GammaBranch, &[pspec(5, f_set())])?;
    b.set_region_results(b0, &[p0[0]])?;
    let (b1, p1) = b.create_region(RegionKind::GammaBranch, &[pspec(6, f_set())])?;
    let (_, s2) = b.emit_prim(b1, PrimOp::SetRemove, &[p1[0], tp[0]], f_set(), sp())?;
    b.set_region_results(b1, &[s2])?;
    let (_, s_next) = b.emit_gamma(tb, eq, &[s1], &[b0, b1], &[f_set()], sp())?;
    let (_, ni) = b.emit_prim(tb, PrimOp::Add, &[tp[0], c1], f_int(), sp())?;
    let (_, cont) = b.emit_prim(tb, PrimOp::Lt, &[ni, tp[1]], f_bool(), sp())?;
    b.set_region_results(tb, &[cont, ni, tp[1], s_next[0]])?;
    let (_, touts) = b.emit_theta(
        body,
        tb,
        &[c0, ps[0], empty_s],
        &[f_int(), f_int(), f_set()],
        sp(),
    )?;
    b.set_region_results(body, &[touts[2]])?;

    let (caller, cb, cps) = b.begin_function(
        SymId(31),
        &[pspec(1, f_int()), pspec(2, f_int())],
        false,
        sp(),
    )?;
    let s = call1(&mut b, cb, ps_fid, cps[0], f_set())?;
    let (_, has) = b.emit_prim(cb, PrimOp::SetContains, &[s, cps[1]], f_bool(), sp())?;
    b.set_region_results(cb, &[has])?;

    let m = b.finish();
    validate_module(&m)?;
    let stats =
        fuse_cross_function_collections(&m, &interner, &CrossFnFuseConfig::default())?.stats;
    validate_module(&m)?;
    assert_eq!(count_prim(&m, caller, PrimOp::SetMake), 0);
    assert!(stats.set_fusions >= 1, "stats={stats:?}");
    Ok(())
}
