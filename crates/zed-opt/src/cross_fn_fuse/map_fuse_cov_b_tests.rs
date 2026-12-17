//! Targeted coverage tests (Part B) for `hoist_set.rs` (bare ParFold, Theta
//! stream consumers across all associative/idempotent ops, F64/Bool scalar zero
//! consts) and `map_key_injective.rs` (Sub/Gamma IV steps, RangeGet, Tuple keys,
//! affine overflow/depth guards, `value_available_before`).

#![forbid(unsafe_code)]

use zed_intern::{Interner, SymId};
use zed_num::CanonF64;
use zed_zir::builder::ModuleBuilder;
use zed_zir::par_fold_flags::op as pf_op;
use zed_zir::{
    ConstVal, EdgeFact, FuncId, NodeKind, PrimOp, RegionKind, ZirModule, ZirType, validate_module,
};

use super::map_key_injective::{
    KeyInjectivityProof, prove_theta_keys_injective, value_available_before,
};
use super::tests::{TestRes, c_int, call1, f_bool, f_int, pspec, sp};
use super::{CrossFnFuseConfig, fuse_cross_function_collections};

fn f_map() -> EdgeFact {
    EdgeFact::typed(ZirType::Map(Box::new(ZirType::Int), Box::new(ZirType::Int)))
}
fn f_set() -> EdgeFact {
    EdgeFact::typed(ZirType::Set(Box::new(ZirType::Int)))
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
    bool_vals: bool,
) -> Result<FuncId, Box<dyn std::error::Error>> {
    let vty = if bool_vals {
        ZirType::Bool
    } else {
        ZirType::Int
    };
    let vf = EdgeFact::typed(vty.clone());
    let mf = EdgeFact::typed(ZirType::Map(Box::new(ZirType::Int), Box::new(vty)));
    let (fid, body, ps) = b.begin_function(SymId(sym), &[pspec(1, f_int())], false, sp())?;
    let c0 = c_int(b, body, 0)?;
    let (_, em) = b.emit_prim(body, PrimOp::MapMake, &[], mf.clone(), sp())?;
    let (tb, tp) = b.create_region(
        RegionKind::ThetaBody,
        &[pspec(2, f_int()), pspec(3, f_int()), pspec(4, mf.clone())],
    )?;
    let c1 = c_int(b, tb, 1)?;
    let val = if bool_vals {
        b.emit_prim(tb, PrimOp::Lt, &[tp[0], c1], f_bool(), sp())?.1
    } else {
        tp[0]
    };
    let (_, m1) = b.emit_prim(tb, PrimOp::MapSet, &[tp[2], tp[0], val], mf.clone(), sp())?;
    let (_, ni) = b.emit_prim(tb, PrimOp::Add, &[tp[0], c1], f_int(), sp())?;
    let (_, cont) = b.emit_prim(tb, PrimOp::Lt, &[ni, tp[1]], f_bool(), sp())?;
    b.set_region_results(tb, &[cont, ni, tp[1], m1])?;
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

fn add_inj_set_prod(b: &mut ModuleBuilder, sym: u32) -> Result<FuncId, Box<dyn std::error::Error>> {
    let (fid, body, ps) = b.begin_function(SymId(sym), &[pspec(1, f_int())], false, sp())?;
    let c0 = c_int(b, body, 0)?;
    let (_, es) = b.emit_prim(body, PrimOp::SetMake, &[], f_set(), sp())?;
    let (tb, tp) = b.create_region(
        RegionKind::ThetaBody,
        &[pspec(2, f_int()), pspec(3, f_int()), pspec(4, f_set())],
    )?;
    let c1 = c_int(b, tb, 1)?;
    let (_, s1) = b.emit_prim(tb, PrimOp::SetInsert, &[tp[2], tp[0]], f_set(), sp())?;
    let (_, ni) = b.emit_prim(tb, PrimOp::Add, &[tp[0], c1], f_int(), sp())?;
    let (_, cont) = b.emit_prim(tb, PrimOp::Lt, &[ni, tp[1]], f_bool(), sp())?;
    b.set_region_results(tb, &[cont, ni, tp[1], s1])?;
    let (_, ok) = b.emit_prim(body, PrimOp::Lt, &[c0, ps[0]], f_bool(), sp())?;
    let (bz, pz) = b.create_region(
        RegionKind::GammaBranch,
        &[pspec(5, f_int()), pspec(6, f_set())],
    )?;
    b.set_region_results(bz, &[pz[1]])?;
    let (br, pr) = b.create_region(
        RegionKind::GammaBranch,
        &[pspec(7, f_int()), pspec(8, f_set())],
    )?;
    let c0r = c_int(b, br, 0)?;
    let (_, touts) = b.emit_theta(
        br,
        tb,
        &[c0r, pr[0], pr[1]],
        &[f_int(), f_int(), f_set()],
        sp(),
    )?;
    b.set_region_results(br, &[touts[2]])?;
    let (_, gouts) = b.emit_gamma(body, ok, &[ps[0], es], &[bz, br], &[f_set()], sp())?;
    b.set_region_results(body, &[gouts[0]])?;
    Ok(fid)
}

/// Emits a guarded Theta consumer over `proj(prod(n))` reducing with `red_op`.
fn add_theta_stream_consumer(
    b: &mut ModuleBuilder,
    sym: u32,
    prod: FuncId,
    coll_fact: EdgeFact,
    proj: PrimOp,
    red_op: PrimOp,
    bool_elem: bool,
) -> Result<FuncId, Box<dyn std::error::Error>> {
    let ef = if bool_elem { f_bool() } else { f_int() };
    let af = EdgeFact::typed(ZirType::Array(Box::new(ef.ty.clone())));
    let (fid, body, ps) = b.begin_function(SymId(sym), &[pspec(1, f_int())], false, sp())?;
    let coll = call1(b, body, prod, ps[0], coll_fact)?;
    let (_, arr) = b.emit_prim(body, proj, &[coll], af.clone(), sp())?;
    let c0 = c_int(b, body, 0)?;
    let (_, len) = b.emit_prim(body, PrimOp::ArrayLen, &[arr], f_int(), sp())?;
    let (_, ok) = b.emit_prim(body, PrimOp::Lt, &[c0, len], f_bool(), sp())?;
    let init_acc = if bool_elem {
        b.emit_const(body, ConstVal::Bool(false), f_bool(), sp())?.1
    } else {
        c_int(b, body, 0)?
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
    let c0r = c_int(b, br, 0)?;
    let (tb, tp) = b.create_region(
        RegionKind::ThetaBody,
        &[
            pspec(20, f_int()),
            pspec(21, af.clone()),
            pspec(22, ef.clone()),
        ],
    )?;
    let (_, el) = b.emit_prim(tb, PrimOp::ArrayGet, &[tp[1], tp[0]], ef.clone(), sp())?;
    let (_, acc2) = b.emit_prim(tb, red_op, &[tp[2], el], ef.clone(), sp())?;
    let c1 = c_int(b, tb, 1)?;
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
    let (_, gouts) = b.emit_gamma(body, ok, &[arr, init_acc], &[bz, br], &[ef], sp())?;
    b.set_region_results(body, &[gouts[0]])?;
    Ok(fid)
}

#[test]
fn cov_bare_parfold_and_theta_stream_consumers_all_algebras() -> TestRes {
    let mut interner = Interner::new();
    let _em = interner.intern("empty");
    let mut b = ModuleBuilder::new();
    let pm = add_inj_map_prod(&mut b, 40, false)?;
    let pm_bool = add_inj_map_prod(&mut b, 41, true)?;
    let ps_id = add_inj_set_prod(&mut b, 42)?;
    let mf_bool = EdgeFact::typed(ZirType::Map(
        Box::new(ZirType::Int),
        Box::new(ZirType::Bool),
    ));

    // 1. Bare ParFold (without ElseHandle) on MapValues, MapKeys, SetToArray
    let mut bare_callers = Vec::new();
    for (idx, (prod, cf, proj, op)) in [
        (pm, f_map(), PrimOp::MapValues, pf_op::ADD),
        (pm, f_map(), PrimOp::MapKeys, pf_op::MAX),
        (ps_id, f_set(), PrimOp::SeqOrderedValues, pf_op::MIN),
        (pm_bool, mf_bool.clone(), PrimOp::MapValues, pf_op::OR),
    ]
    .into_iter()
    .enumerate()
    {
        let (cid, cb, cps) =
            b.begin_function(SymId(50 + idx as u32), &[pspec(1, f_int())], false, sp())?;
        let coll = call1(&mut b, cb, prod, cps[0], cf)?;
        let ef = if op == pf_op::OR { f_bool() } else { f_int() };
        let af = EdgeFact::typed(ZirType::Array(Box::new(ef.ty.clone())));
        let (_, arr) = b.emit_prim(cb, proj, &[coll], af, sp())?;
        let flags = c_int(&mut b, cb, i64::from(op))?;
        let (_, folded) = b.emit_prim(cb, PrimOp::ParFold, &[arr, flags], ef, sp())?;
        b.set_region_results(cb, &[folded])?;
        bare_callers.push((cid, proj == PrimOp::SeqOrderedValues));
    }

    // 2. Theta stream consumers across Add, Mul, Min, Max, BitAnd, BitOr, BitXor, And, Or
    let mut theta_callers = Vec::new();
    for (idx, (prod, cf, proj, op, is_bool)) in [
        (pm, f_map(), PrimOp::MapValues, PrimOp::Add, false),
        (pm, f_map(), PrimOp::MapValues, PrimOp::Mul, false),
        (pm, f_map(), PrimOp::MapKeys, PrimOp::BitAnd, false),
        (pm, f_map(), PrimOp::MapKeys, PrimOp::BitOr, false),
        (pm, f_map(), PrimOp::MapValues, PrimOp::BitXor, false),
        (
            pm_bool,
            mf_bool.clone(),
            PrimOp::MapValues,
            PrimOp::And,
            true,
        ),
        (
            pm_bool,
            mf_bool.clone(),
            PrimOp::MapValues,
            PrimOp::Or,
            true,
        ),
        (ps_id, f_set(), PrimOp::SeqOrderedValues, PrimOp::Add, false),
    ]
    .into_iter()
    .enumerate()
    {
        let cid = add_theta_stream_consumer(&mut b, 60 + idx as u32, prod, cf, proj, op, is_bool)?;
        theta_callers.push((cid, proj == PrimOp::SeqOrderedValues));
    }

    let m = b.finish();
    validate_module(&m)?;
    let stats =
        fuse_cross_function_collections(&m, &interner, &CrossFnFuseConfig::default())?.stats;
    validate_module(&m)?;
    for (cid, is_set) in bare_callers.into_iter().chain(theta_callers) {
        let target = if is_set {
            PrimOp::SetMake
        } else {
            PrimOp::MapMake
        };
        assert_eq!(count_prim(&m, cid, target), 0, "cid={cid:?} failed to fuse");
    }
    assert!(
        stats.cross_fn_collections_fused >= 12 && stats.set_fusions >= 2,
        "stats={stats:?}"
    );
    Ok(())
}

#[test]
fn cov_map_key_injective_sub_gamma_tuple_range_and_available_before() -> TestRes {
    // 1. Sub IV step + Tuple key (n, 3*i - 5) + RangeGet key + Gamma IV step
    let mut b = ModuleBuilder::new();
    let f_rng = EdgeFact::typed(ZirType::Range(Box::new(ZirType::Int)));
    let (fid, body, ps) = b.begin_function(
        SymId(80),
        &[pspec(1, f_int()), pspec(2, f_rng.clone())],
        false,
        sp(),
    )?;
    let c0 = c_int(&mut b, body, 0)?;
    let (n_before, v_before) = b.emit_prim(body, PrimOp::Add, &[ps[0], c0], f_int(), sp())?;
    let (n_after, v_after) = b.emit_prim(body, PrimOp::Add, &[v_before, c0], f_int(), sp())?;
    // Theta A: Sub step + Tuple key
    let (tb_a, tp_a) = b.create_region(
        RegionKind::ThetaBody,
        &[pspec(10, f_int()), pspec(11, f_int())],
    )?;
    let c1a = c_int(&mut b, tb_a, 1)?;
    let c3a = c_int(&mut b, tb_a, 3)?;
    let c5a = c_int(&mut b, tb_a, 5)?;
    let (_, ni_a) = b.emit_prim(tb_a, PrimOp::Sub, &[tp_a[0], c1a], f_int(), sp())?;
    let (_, mul_a) = b.emit_prim(tb_a, PrimOp::Mul, &[c3a, tp_a[0]], f_int(), sp())?;
    let (_, aff_a) = b.emit_prim(tb_a, PrimOp::Sub, &[mul_a, c5a], f_int(), sp())?;
    let (_, tup_a) = b.emit_prim(
        tb_a,
        PrimOp::TupleMake,
        &[tp_a[1], aff_a],
        EdgeFact::unknown(),
        sp(),
    )?;
    let (_, cond_a) = b.emit_prim(tb_a, PrimOp::Gt, &[ni_a, c1a], f_bool(), sp())?;
    b.set_region_results(tb_a, &[cond_a, ni_a, tp_a[1]])?;
    let _ = b.emit_theta(body, tb_a, &[c0, ps[0]], &[f_int(), f_int()], sp())?;

    // Theta B: Gamma IV step + RangeGet key + F64 const (non-int)
    let (tb_b, tp_b) = b.create_region(
        RegionKind::ThetaBody,
        &[pspec(20, f_int()), pspec(21, f_rng.clone())],
    )?;
    let c1b = c_int(&mut b, tb_b, 1)?;
    let (_, cond_b) = b.emit_prim(tb_b, PrimOp::Lt, &[tp_b[0], c1b], f_bool(), sp())?;
    let (g0, gp0) = b.create_region(RegionKind::GammaBranch, &[pspec(22, f_int())])?;
    let o0 = c_int(&mut b, g0, 1)?;
    let (_, s0) = b.emit_prim(g0, PrimOp::Add, &[o0, gp0[0]], f_int(), sp())?;
    b.set_region_results(g0, &[s0])?;
    let (g1, gp1) = b.create_region(RegionKind::GammaBranch, &[pspec(23, f_int())])?;
    let o1 = c_int(&mut b, g1, 1)?;
    let (_, s1) = b.emit_prim(g1, PrimOp::Add, &[gp1[0], o1], f_int(), sp())?;
    b.set_region_results(g1, &[s1])?;
    let (_, ni_b) = b.emit_gamma(tb_b, cond_b, &[tp_b[0]], &[g0, g1], &[f_int()], sp())?;
    let (_, rkey) = b.emit_prim(tb_b, PrimOp::RangeGet, &[tp_b[1], tp_b[0]], f_int(), sp())?;
    let (_, fconst) = b.emit_const(
        tb_b,
        ConstVal::F64(CanonF64::new(2.0)),
        EdgeFact::typed(ZirType::F64),
        sp(),
    )?;
    b.set_region_results(tb_b, &[cond_b, ni_b[0], tp_b[1]])?;
    let _ = b.emit_theta(body, tb_b, &[c0, ps[1]], &[f_int(), f_rng], sp())?;
    b.set_region_results(body, &[v_after])?;
    let m = b.finish();
    let _ = fid;

    assert!(prove_theta_keys_injective(&m, tb_a, &[tup_a], 1).is_proven());
    assert_eq!(
        prove_theta_keys_injective(&m, tb_b, &[rkey], 1),
        KeyInjectivityProof::DirectIv {
            iv_slot: 0,
            stride: 1
        }
    );
    assert!(!prove_theta_keys_injective(&m, tb_b, &[fconst], 1).is_proven());
    assert!(!prove_theta_keys_injective(&m, tb_b, &[rkey], 2).is_proven());
    assert!(value_available_before(&m, body, v_before, n_after));
    assert!(!value_available_before(&m, body, v_after, n_before));
    assert!(value_available_before(&m, body, ps[0], n_before));
    Ok(())
}
