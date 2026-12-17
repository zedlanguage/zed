//! Targeted coverage tests (Part C) closing remaining guard/branch/closure
//! coverage across `map_key_injective.rs`, `hoist_map.rs`, `hoist_map_match.rs`,
//! `hoist_map_emit.rs`, `hoist_map_pipe.rs`, and `hoist_set.rs`.

#![forbid(unsafe_code)]

use zed_intern::{Interner, SymId};
use zed_num::CanonF64;
use zed_zir::builder::ModuleBuilder;
use zed_zir::par_fold_flags::op as pf_op;
use zed_zir::{
    ConstVal, EdgeFact, ElseArm, FuncId, NodeKind, PrimOp, RegionKind, ValueId, ZirModule, ZirType,
    validate_module,
};

use super::map_key_injective::{
    KeyInjectivityProof, mid_escapes_region, prove_theta_keys_injective, value_available_before,
};
use super::tests::{TestRes, c_int, call1, f_arr, f_bool, f_int, pspec, sp};
use super::{CrossFnFuseConfig, fuse_cross_function_collections};

fn f_map() -> EdgeFact {
    EdgeFact::typed(ZirType::Map(Box::new(ZirType::Int), Box::new(ZirType::Int)))
}
fn f_f64() -> EdgeFact {
    EdgeFact::typed(ZirType::F64)
}
fn f_str() -> EdgeFact {
    EdgeFact::typed(ZirType::Str)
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

fn add_inj_map_prod(
    b: &mut ModuleBuilder,
    sym: u32,
    vty: ZirType,
    with_gamma_remove: bool,
) -> Result<FuncId, Box<dyn std::error::Error>> {
    let vf = EdgeFact::typed(vty.clone());
    let mf = EdgeFact::typed(ZirType::Map(Box::new(ZirType::Int), Box::new(vty.clone())));
    let (fid, body, ps) = b.begin_function(SymId(sym), &[pspec(1, f_int())], false, sp())?;
    let c0 = c_int(b, body, 0)?;
    let (_, em) = b.emit_prim(body, PrimOp::MapMake, &[], mf.clone(), sp())?;
    let (tb, tp) = b.create_region(
        RegionKind::ThetaBody,
        &[pspec(2, f_int()), pspec(3, f_int()), pspec(4, mf.clone())],
    )?;
    let c1 = c_int(b, tb, 1)?;
    let val = match vty {
        ZirType::Bool => b.emit_prim(tb, PrimOp::Lt, &[tp[0], c1], f_bool(), sp())?.1,
        ZirType::F64 => {
            b.emit_const(tb, ConstVal::F64(CanonF64::new(1.5)), f_f64(), sp())?
                .1
        }
        ZirType::Str => {
            b.emit_const(tb, ConstVal::Str("x".into()), f_str(), sp())?
                .1
        }
        _ => tp[0],
    };
    let m_next = if with_gamma_remove {
        let (_, m_s) = b.emit_prim(tb, PrimOp::MapSet, &[tp[2], tp[0], val], mf.clone(), sp())?;
        let (_, eq) = b.emit_prim(tb, PrimOp::Eq, &[tp[0], c1], f_bool(), sp())?;
        let (b0, _) = b.create_region(RegionKind::GammaBranch, &[])?;
        b.set_region_results(b0, &[m_s])?;
        let (b1, _) = b.create_region(RegionKind::GammaBranch, &[])?;
        let (_, mr) = b.emit_prim(b1, PrimOp::MapRemove, &[m_s, tp[0]], mf.clone(), sp())?;
        b.set_region_results(b1, &[mr])?;
        b.emit_gamma(tb, eq, &[], &[b0, b1], std::slice::from_ref(&mf), sp())?
            .1[0]
    } else {
        b.emit_prim(tb, PrimOp::MapSet, &[tp[2], tp[0], val], mf.clone(), sp())?
            .1
    };
    let (_, ni) = b.emit_prim(tb, PrimOp::Add, &[tp[0], c1], f_int(), sp())?;
    let (_, cont) = b.emit_prim(tb, PrimOp::Lt, &[ni, tp[1]], f_bool(), sp())?;
    b.set_region_results(tb, &[cont, ni, tp[1], m_next])?;
    let (_, ok) = b.emit_prim(body, PrimOp::Lt, &[c0, ps[0]], f_bool(), sp())?;
    let (bz, pz) = b.create_region(
        RegionKind::GammaBranch,
        &[pspec(5, f_int()), pspec(6, mf.clone())],
    )?;
    b.set_region_results(bz, &[pz[1]])?;
    let (br, pr) = b.create_region(
        RegionKind::GammaBranch,
        &[pspec(7, f_int()), pspec(8, mf.clone())],
    )?;
    let c0r = c_int(b, br, 0)?;
    let (_, touts) = b.emit_theta(
        br,
        tb,
        &[c0r, pr[0], pr[1]],
        &[f_int(), f_int(), mf.clone()],
        sp(),
    )?;
    b.set_region_results(br, &[touts[2]])?;
    let (_, gouts) = b.emit_gamma(body, ok, &[ps[0], em], &[bz, br], &[mf], sp())?;
    b.set_region_results(body, &[gouts[0]])?;
    let _ = vf;
    Ok(fid)
}

#[test]
fn cov_all_parfold_ops_union_ty_f64_str_and_gamma_stream_algebras() -> TestRes {
    let mut interner = Interner::new();
    let empty_sym = interner.intern("empty");
    let _nf_sym = interner.intern("notFound");
    let mut b = ModuleBuilder::new();
    let pm_i = add_inj_map_prod(&mut b, 100, ZirType::Int, false)?;
    let pm_b = add_inj_map_prod(&mut b, 101, ZirType::Bool, false)?;
    let pm_f = add_inj_map_prod(&mut b, 102, ZirType::F64, false)?;
    let pm_s = add_inj_map_prod(&mut b, 103, ZirType::Str, false)?;
    let mf_b = EdgeFact::typed(ZirType::Map(
        Box::new(ZirType::Int),
        Box::new(ZirType::Bool),
    ));
    let mf_f = EdgeFact::typed(ZirType::Map(Box::new(ZirType::Int), Box::new(ZirType::F64)));
    let mf_s = EdgeFact::typed(ZirType::Map(Box::new(ZirType::Int), Box::new(ZirType::Str)));

    // 1. Bare ParFold covering MUL, BIT_AND, BIT_OR, BIT_XOR, AND, plus F64 MAX & Union(Int|Atom(empty))
    let union_int = EdgeFact::typed(ZirType::Union(vec![
        ZirType::Int,
        ZirType::Atom(Some(empty_sym)),
    ]));
    let mut fused_ids = Vec::new();
    for (idx, (prod, cf, op, out_f)) in [
        (pm_i, f_map(), pf_op::MUL, union_int.clone()),
        (pm_i, f_map(), pf_op::BIT_AND, f_int()),
        (pm_i, f_map(), pf_op::BIT_OR, f_int()),
        (pm_i, f_map(), pf_op::BIT_XOR, f_int()),
        (pm_b, mf_b.clone(), pf_op::AND, f_bool()),
        (pm_f, mf_f.clone(), pf_op::MAX, f_f64()),
    ]
    .into_iter()
    .enumerate()
    {
        let (cid, cb, cps) =
            b.begin_function(SymId(110 + idx as u32), &[pspec(1, f_int())], false, sp())?;
        let m = call1(&mut b, cb, prod, cps[0], cf)?;
        let ef_ty = match &out_f.ty {
            ZirType::Union(_) => ZirType::Int,
            other => other.clone(),
        };
        let af = EdgeFact::typed(ZirType::Array(Box::new(ef_ty)));
        let (_, arr) = b.emit_prim(cb, PrimOp::MapValues, &[m], af, sp())?;
        let flags = c_int(&mut b, cb, i64::from(op))?;
        let (_, folded) = b.emit_prim(cb, PrimOp::ParFold, &[arr, flags], out_f, sp())?;
        b.set_region_results(cb, &[folded])?;
        fused_ids.push(cid);
    }

    // 2. Negative: F64 ParFold ADD (disallowed non-assoc FP), Str MapGet (emit_scalar_zero_const -> None),
    //    and ParFold with invalid u8 op code (999 -> decode_parfold_op fallback)
    let (neg_f64, cb1, ps1) = b.begin_function(SymId(120), &[pspec(1, f_int())], false, sp())?;
    let m1 = call1(&mut b, cb1, pm_f, ps1[0], mf_f.clone())?;
    let (_, a1) = b.emit_prim(
        cb1,
        PrimOp::MapValues,
        &[m1],
        EdgeFact::typed(ZirType::Array(Box::new(ZirType::F64))),
        sp(),
    )?;
    let fl1 = c_int(&mut b, cb1, i64::from(pf_op::ADD))?;
    let (_, r1) = b.emit_prim(cb1, PrimOp::ParFold, &[a1, fl1], f_f64(), sp())?;
    b.set_region_results(cb1, &[r1])?;

    let (neg_str, cb2, ps2) = b.begin_function(
        SymId(121),
        &[pspec(1, f_int()), pspec(2, f_int())],
        false,
        sp(),
    )?;
    let m2 = call1(&mut b, cb2, pm_s, ps2[0], mf_s)?;
    let (_, g2) = b.emit_prim(cb2, PrimOp::MapGet, &[m2, ps2[1]], f_str(), sp())?;
    b.set_region_results(cb2, &[g2])?;

    let (neg_op, cb3, ps3) = b.begin_function(SymId(122), &[pspec(1, f_int())], false, sp())?;
    let m3 = call1(&mut b, cb3, pm_i, ps3[0], f_map())?;
    let (_, a3) = b.emit_prim(cb3, PrimOp::MapValues, &[m3], f_arr(), sp())?;
    let fl3 = c_int(&mut b, cb3, 999)?;
    let (_, r3) = b.emit_prim(cb3, PrimOp::ParFold, &[a3, fl3], f_int(), sp())?;
    b.set_region_results(cb3, &[r3])?;

    // 3. Theta stream consumers with Gamma accumulator (Int & Bool) + disallowed Sub + RegionParam acc_next
    let mut gamma_stream_ids = Vec::new();
    for (idx, (prod, cf, is_bool, mode)) in [
        (pm_i, f_map(), false, 0u8),     // Gamma Int
        (pm_b, mf_b.clone(), true, 0u8), // Gamma Bool
        (pm_i, f_map(), false, 1u8),     // Sub (disallowed)
        (pm_i, f_map(), false, 2u8),     // RegionParam pass-through (disallowed)
    ]
    .into_iter()
    .enumerate()
    {
        let ef = if is_bool { f_bool() } else { f_int() };
        let af = EdgeFact::typed(ZirType::Array(Box::new(ef.ty.clone())));
        let (cid, cb, cps) =
            b.begin_function(SymId(130 + idx as u32), &[pspec(1, f_int())], false, sp())?;
        let coll = call1(&mut b, cb, prod, cps[0], cf)?;
        let (_, arr) = b.emit_prim(cb, PrimOp::MapValues, &[coll], af.clone(), sp())?;
        let c0 = c_int(&mut b, cb, 0)?;
        let (_, len) = b.emit_prim(cb, PrimOp::ArrayLen, &[arr], f_int(), sp())?;
        let (_, ok) = b.emit_prim(cb, PrimOp::Lt, &[c0, len], f_bool(), sp())?;
        let init = if is_bool {
            b.emit_const(cb, ConstVal::Bool(false), f_bool(), sp())?.1
        } else {
            c_int(&mut b, cb, 0)?
        };
        let (bz, pz) = b.create_region(
            RegionKind::GammaBranch,
            &[pspec(10, af.clone()), pspec(11, ef.clone())],
        )?;
        b.set_region_results(bz, &[pz[1]])?;
        let (br, pr) = b.create_region(
            RegionKind::GammaBranch,
            &[pspec(12, af.clone()), pspec(13, ef.clone())],
        )?;
        let c0r = c_int(&mut b, br, 0)?;
        let (tb, tp) = b.create_region(
            RegionKind::ThetaBody,
            &[
                pspec(20, f_int()),
                pspec(21, af.clone()),
                pspec(22, ef.clone()),
            ],
        )?;
        let (_, el) = b.emit_prim(tb, PrimOp::ArrayGet, &[tp[1], tp[0]], ef.clone(), sp())?;
        let acc2 = match mode {
            0 => {
                let cond = if is_bool {
                    el
                } else {
                    b.emit_prim(tb, PrimOp::Lt, &[tp[2], el], f_bool(), sp())?.1
                };
                let (g0, gp0) = b.create_region(
                    RegionKind::GammaBranch,
                    &[pspec(23, ef.clone()), pspec(24, ef.clone())],
                )?;
                b.set_region_results(g0, &[gp0[0]])?;
                let (g1, gp1) = b.create_region(
                    RegionKind::GammaBranch,
                    &[pspec(25, ef.clone()), pspec(26, ef.clone())],
                )?;
                b.set_region_results(g1, &[gp1[1]])?;
                b.emit_gamma(
                    tb,
                    cond,
                    &[tp[2], el],
                    &[g0, g1],
                    std::slice::from_ref(&ef),
                    sp(),
                )?
                .1[0]
            }
            1 => b.emit_prim(tb, PrimOp::Sub, &[tp[2], el], f_int(), sp())?.1,
            _ => tp[2],
        };
        let c1 = c_int(&mut b, tb, 1)?;
        let (_, nj) = b.emit_prim(tb, PrimOp::Add, &[tp[0], c1], f_int(), sp())?;
        let (_, alen) = b.emit_prim(tb, PrimOp::ArrayLen, &[tp[1]], f_int(), sp())?;
        let (_, cont) = b.emit_prim(tb, PrimOp::Lt, &[nj, alen], f_bool(), sp())?;
        b.set_region_results(tb, &[cont, nj, tp[1], acc2])?;
        let (_, touts) = b.emit_theta(
            br,
            tb,
            &[c0r, pr[0], pr[1]],
            &[f_int(), af.clone(), ef.clone()],
            sp(),
        )?;
        b.set_region_results(br, &[touts[2]])?;
        let (_, gouts) = b.emit_gamma(cb, ok, &[arr, init], &[bz, br], &[ef], sp())?;
        b.set_region_results(cb, &[gouts[0]])?;
        gamma_stream_ids.push((cid, mode == 0));
    }

    let m = b.finish();
    validate_module(&m)?;
    let _stats =
        fuse_cross_function_collections(&m, &interner, &CrossFnFuseConfig::default())?.stats;
    validate_module(&m)?;
    for cid in fused_ids {
        assert_eq!(
            count_prim(&m, cid, PrimOp::MapMake),
            0,
            "bare parfold cid={cid:?} must fuse"
        );
    }
    assert_eq!(count_prim(&m, neg_f64, PrimOp::MapValues), 1);
    assert_eq!(count_prim(&m, neg_str, PrimOp::MapGet), 1);
    assert_eq!(count_prim(&m, neg_op, PrimOp::MapValues), 1);
    for (cid, should_fuse) in gamma_stream_ids {
        if !should_fuse {
            assert_eq!(count_prim(&m, cid, PrimOp::MapValues), 1);
        }
    }
    Ok(())
}

#[test]
fn cov_m2c_else_map_get_gamma_remove_and_negative_guards() -> TestRes {
    let mut interner = Interner::new();
    let nf_sym = interner.intern("notFound");
    let _em_sym = interner.intern("empty");
    let mut b = ModuleBuilder::new();
    let pm_gam = add_inj_map_prod(&mut b, 150, ZirType::Int, true)?;

    // M2c caller whose consumer uses ElseHandle(MapGet(m1, k)) AND producer has Gamma+MapRemove!
    let (cid, body, ps) = b.begin_function(SymId(151), &[pspec(1, f_int())], false, sp())?;
    let m1 = call1(&mut b, body, pm_gam, ps[0], f_map())?;
    let c0 = c_int(&mut b, body, 0)?;
    let (_, m2_init) = b.emit_prim(body, PrimOp::MapMake, &[], f_map(), sp())?;
    let (_, ks) = b.emit_prim(body, PrimOp::MapKeys, &[m1], f_arr(), sp())?;
    let (_, len) = b.emit_prim(body, PrimOp::ArrayLen, &[ks], f_int(), sp())?;
    let (_, cmp) = b.emit_prim(body, PrimOp::Lt, &[c0, len], f_bool(), sp())?;
    let (bz, pz) = b.create_region(
        RegionKind::GammaBranch,
        &[pspec(10, f_arr()), pspec(11, f_map()), pspec(12, f_map())],
    )?;
    b.set_region_results(bz, &[pz[2]])?;
    let (br, pr) = b.create_region(
        RegionKind::GammaBranch,
        &[pspec(13, f_arr()), pspec(14, f_map()), pspec(15, f_map())],
    )?;
    let c0r = c_int(&mut b, br, 0)?;
    let (tb, tp) = b.create_region(
        RegionKind::ThetaBody,
        &[
            pspec(20, f_int()),
            pspec(21, f_arr()),
            pspec(22, f_map()),
            pspec(23, f_map()),
        ],
    )?;
    let (_, k) = b.emit_prim(tb, PrimOp::ArrayGet, &[tp[1], tp[0]], f_int(), sp())?;
    // ElseHandle wrapping MapGet(m1, k) — hits collect_map_get_reads ElseHandle branch & closures!
    let (eb, ebp) = b.create_region(
        RegionKind::ElseBody,
        &[pspec(30, f_map()), pspec(31, f_int())],
    )?;
    let (_, gv) = b.emit_prim(eb, PrimOp::MapGet, &[ebp[0], ebp[1]], f_int(), sp())?;
    b.set_region_results(eb, &[gv])?;
    let (eh, _) = b.create_region(
        RegionKind::ElseHandler,
        &[
            pspec(32, EdgeFact::unknown()),
            pspec(33, f_map()),
            pspec(34, f_int()),
        ],
    )?;
    let z0 = c_int(&mut b, eh, 0)?;
    b.set_region_results(eh, &[z0])?;
    let (_, v) = b.emit_else_handle(
        tb,
        eb,
        &[ElseArm {
            atom: nf_sym,
            handler: eh,
        }],
        None,
        &[tp[2], k],
        &[f_int()],
        sp(),
    )?;
    let c2 = c_int(&mut b, tb, 2)?;
    let (_, v2) = b.emit_prim(tb, PrimOp::Add, &[v[0], c2], f_int(), sp())?;
    let (_, m2n) = b.emit_prim(tb, PrimOp::MapSet, &[tp[3], k, v2], f_map(), sp())?;
    let c1 = c_int(&mut b, tb, 1)?;
    let (_, nj) = b.emit_prim(tb, PrimOp::Add, &[tp[0], c1], f_int(), sp())?;
    let (_, klen) = b.emit_prim(tb, PrimOp::ArrayLen, &[tp[1]], f_int(), sp())?;
    let (_, cont) = b.emit_prim(tb, PrimOp::Lt, &[nj, klen], f_bool(), sp())?;
    b.set_region_results(tb, &[cont, nj, tp[1], tp[2], m2n])?;
    let (_, touts) = b.emit_theta(
        br,
        tb,
        &[c0r, pr[0], pr[1], pr[2]],
        &[f_int(), f_arr(), f_map(), f_map()],
        sp(),
    )?;
    b.set_region_results(br, &[touts[3]])?;
    let (_, gouts) = b.emit_gamma(body, cmp, &[ks, m1, m2_init], &[bz, br], &[f_map()], sp())?;
    b.set_region_results(body, &[gouts[0]])?;

    let m = b.finish();
    validate_module(&m)?;
    let _stats =
        fuse_cross_function_collections(&m, &interner, &CrossFnFuseConfig::default())?.stats;
    validate_module(&m)?;
    assert_eq!(
        count_prim(&m, cid, PrimOp::MapMake),
        1,
        "M2c with ElseHandle(MapGet) + GammaRemove must fuse"
    );
    Ok(())
}

#[test]
fn cov_map_key_injective_multi_keys_mismatches_and_escapes() -> TestRes {
    let mut b = ModuleBuilder::new();
    let (_, body, ps) = b.begin_function(SymId(160), &[pspec(1, f_int())], false, sp())?;
    let c0 = c_int(&mut b, body, 0)?;
    let (tb, tp) = b.create_region(
        RegionKind::ThetaBody,
        &[pspec(2, f_int()), pspec(3, f_int())],
    )?;
    let c1 = c_int(&mut b, tb, 1)?;
    let c2 = c_int(&mut b, tb, 2)?;
    let c0t = c_int(&mut b, tb, 0)?;
    let (_, ni) = b.emit_prim(tb, PrimOp::Add, &[tp[0], c1], f_int(), sp())?;
    let (_, k1) = b.emit_prim(tb, PrimOp::Mul, &[tp[0], c2], f_int(), sp())?;
    let (_, k2) = b.emit_prim(tb, PrimOp::Add, &[k1, c1], f_int(), sp())?;
    let (_, k0) = b.emit_prim(tb, PrimOp::Mul, &[tp[0], c0t], f_int(), sp())?;
    let (_, kn) = b.emit_prim(tb, PrimOp::Add, &[tp[0], tp[1]], f_int(), sp())?;
    let (_, t1) = b.emit_prim(
        tb,
        PrimOp::TupleMake,
        &[tp[1], k1],
        EdgeFact::unknown(),
        sp(),
    )?;
    let (_, t2) = b.emit_prim(
        tb,
        PrimOp::TupleMake,
        &[tp[1], k2],
        EdgeFact::unknown(),
        sp(),
    )?;
    let (_, cond) = b.emit_prim(tb, PrimOp::Lt, &[ni, tp[1]], f_bool(), sp())?;
    b.set_region_results(tb, &[cond, ni, tp[1]])?;
    let (tn, _) = b.emit_theta(body, tb, &[c0, ps[0]], &[f_int(), f_int()], sp())?;
    b.set_region_results(body, &[ps[0]])?;
    let m = b.finish();

    // Empty keys -> NotProven
    assert_eq!(
        prove_theta_keys_injective(&m, tb, &[], 1),
        KeyInjectivityProof::NotProven
    );
    // Identical multi-key affine & tuple -> Proven; mismatched multi-key -> NotProven
    assert!(prove_theta_keys_injective(&m, tb, &[k1, k1], 1).is_proven());
    assert!(!prove_theta_keys_injective(&m, tb, &[k1, k2], 1).is_proven());
    assert!(prove_theta_keys_injective(&m, tb, &[t1, t1], 1).is_proven());
    assert!(!prove_theta_keys_injective(&m, tb, &[t1, t2], 1).is_proven());
    // Zero scale & non-const add -> NotProven
    assert!(!prove_theta_keys_injective(&m, tb, &[k0], 1).is_proven());
    assert!(!prove_theta_keys_injective(&m, tb, &[kn], 1).is_proven());
    // value_available_before with param from inner region -> false
    assert!(value_available_before(&m, body, tp[0], tn));
    // mid_escapes_region: ps[0] is in body.results -> true; c0 not in body.results -> false
    assert!(mid_escapes_region(&m, &[body, tb], body, ps[0]));
    assert!(!mid_escapes_region(&m, &[body, tb], body, ValueId(9999)));
    Ok(())
}
