//! Unit tests for Algebraic Map & Set Cross-Function Fusion (`Phase UMP-4`:
//! Laws M1, M2a, M2b, M2c, M3, key injectivity, and fail-closed negative controls).

#![forbid(unsafe_code)]

use zed_intern::{Interner, SymId};
use zed_num::CanonF64;
use zed_zir::builder::ModuleBuilder;
use zed_zir::par_fold_flags::op as pf_op;
use zed_zir::{
    ConstVal, EdgeFact, ElseArm, FuncId, NodeKind, PrimOp, RegionKind, ValueId, ZirModule, ZirType,
    validate_module,
};

use super::map_key_injective::{KeyInjectivityProof, prove_theta_keys_injective};
use super::tests::{TestRes, c_int, call1, f_arr, f_bool, f_int, pspec, sp};
use super::{CrossFnFuseConfig, fuse_cross_function_collections};

fn f_map() -> EdgeFact {
    EdgeFact::typed(ZirType::Map(Box::new(ZirType::Int), Box::new(ZirType::Int)))
}

fn f_set() -> EdgeFact {
    EdgeFact::typed(ZirType::Set(Box::new(ZirType::Int)))
}

fn count_prim_in_func(module: &ZirModule, fid: FuncId, target: PrimOp) -> usize {
    let Some(body) = module.funcs.get(fid).map(|f| f.body) else {
        return 0;
    };
    super::clone::collect_subtree_regions(module, body)
        .into_iter()
        .filter_map(|r| module.regions.get(r))
        .flat_map(|reg| reg.nodes.iter().copied())
        .filter(|&n| module.nodes.get(n).map(|x| x.kind) == Some(NodeKind::Prim(target)))
        .count()
}

#[derive(Clone, Copy)]
enum KeyKind {
    Direct,
    Affine,
    Modulo,
    Tuple,
}

/// Emits a guarded `for i in 0..<n` Map producer `build(n) -> Map[int, int]`.
fn add_map_producer(
    b: &mut ModuleBuilder,
    sym: u32,
    key_kind: KeyKind,
    with_remove: bool,
) -> Result<FuncId, Box<dyn std::error::Error>> {
    let kf = match key_kind {
        KeyKind::Tuple => EdgeFact::typed(ZirType::Tuple(vec![ZirType::Int, ZirType::Int])),
        _ => f_int(),
    };
    let mf = EdgeFact::typed(ZirType::Map(
        Box::new(kf.ty.clone()),
        Box::new(ZirType::Int),
    ));
    let (fid, body, ps) = b.begin_function(SymId(sym), &[pspec(1, f_int())], false, sp())?;
    let c0 = c_int(b, body, 0)?;
    let (_, empty) = b.emit_prim(body, PrimOp::MapMake, &[], mf.clone(), sp())?;
    let (_, gt0) = b.emit_prim(body, PrimOp::Lt, &[c0, ps[0]], f_bool(), sp())?;

    let (br_z, pz) = b.create_region(RegionKind::GammaBranch, &[pspec(2, mf.clone())])?;
    b.set_region_results(br_z, &[pz[0]])?;

    let (br_r, pr) = b.create_region(RegionKind::GammaBranch, &[pspec(3, mf.clone())])?;
    let (tb, tps) = b.create_region(
        RegionKind::ThetaBody,
        &[pspec(4, f_int()), pspec(5, mf.clone())],
    )?;
    let (i_v, m_v) = (tps[0], tps[1]);
    let k_v = match key_kind {
        KeyKind::Direct => i_v,
        KeyKind::Affine => {
            let c2 = c_int(b, tb, 2)?;
            let c1 = c_int(b, tb, 1)?;
            let (_, mul) = b.emit_prim(tb, PrimOp::Mul, &[i_v, c2], f_int(), sp())?;
            b.emit_prim(tb, PrimOp::Add, &[mul, c1], f_int(), sp())?.1
        }
        KeyKind::Modulo => {
            let c7 = c_int(b, tb, 7)?;
            b.emit_prim(tb, PrimOp::Mod, &[i_v, c7], f_int(), sp())?.1
        }
        KeyKind::Tuple => {
            let cz = c_int(b, tb, 0)?;
            b.emit_prim(tb, PrimOp::TupleMake, &[i_v, cz], kf, sp())?.1
        }
    };
    let c3 = c_int(b, tb, 3)?;
    let (_, val_v) = b.emit_prim(tb, PrimOp::Mul, &[i_v, c3], f_int(), sp())?;
    let (_, m1) = b.emit_prim(tb, PrimOp::MapSet, &[m_v, k_v, val_v], mf.clone(), sp())?;
    let m_next = if with_remove {
        let c5 = c_int(b, tb, 5)?;
        b.emit_prim(tb, PrimOp::MapRemove, &[m1, c5], mf.clone(), sp())?
            .1
    } else {
        m1
    };
    let c1 = c_int(b, tb, 1)?;
    let (_, i_next) = b.emit_prim(tb, PrimOp::Add, &[i_v, c1], f_int(), sp())?;
    let (_, cont) = b.emit_prim(tb, PrimOp::Lt, &[i_next, ps[0]], f_bool(), sp())?;
    b.set_region_results(tb, &[cont, i_next, m_next])?;

    let (_, touts) = b.emit_theta(br_r, tb, &[c0, pr[0]], &[f_int(), mf.clone()], sp())?;
    b.set_region_results(br_r, &[touts[1]])?;
    let (_, gouts) = b.emit_gamma(body, gt0, &[empty], &[br_z, br_r], &[mf], sp())?;
    b.set_region_results(body, &[gouts[0]])?;
    Ok(fid)
}

/// Emits a guarded `for i in 0..<n` Set producer `build_set(n) -> Set[int]`.
fn add_set_producer(
    b: &mut ModuleBuilder,
    sym: u32,
    modulo: bool,
    with_remove: bool,
) -> Result<FuncId, Box<dyn std::error::Error>> {
    let (fid, body, ps) = b.begin_function(SymId(sym), &[pspec(1, f_int())], false, sp())?;
    let c0 = c_int(b, body, 0)?;
    let (_, empty) = b.emit_prim(body, PrimOp::SetMake, &[], f_set(), sp())?;
    let (_, gt0) = b.emit_prim(body, PrimOp::Lt, &[c0, ps[0]], f_bool(), sp())?;

    let (br_z, pz) = b.create_region(RegionKind::GammaBranch, &[pspec(2, f_set())])?;
    b.set_region_results(br_z, &[pz[0]])?;

    let (br_r, pr) = b.create_region(RegionKind::GammaBranch, &[pspec(3, f_set())])?;
    let (tb, tps) = b.create_region(
        RegionKind::ThetaBody,
        &[pspec(4, f_int()), pspec(5, f_set())],
    )?;
    let k_v = if modulo {
        let c7 = c_int(b, tb, 7)?;
        b.emit_prim(tb, PrimOp::Mod, &[tps[0], c7], f_int(), sp())?
            .1
    } else {
        tps[0]
    };
    let (_, s1) = b.emit_prim(tb, PrimOp::SetInsert, &[tps[1], k_v], f_set(), sp())?;
    let s_next = if with_remove {
        let c4 = c_int(b, tb, 4)?;
        b.emit_prim(tb, PrimOp::SetRemove, &[s1, c4], f_set(), sp())?
            .1
    } else {
        s1
    };
    let c1 = c_int(b, tb, 1)?;
    let (_, i_next) = b.emit_prim(tb, PrimOp::Add, &[tps[0], c1], f_int(), sp())?;
    let (_, cont) = b.emit_prim(tb, PrimOp::Lt, &[i_next, ps[0]], f_bool(), sp())?;
    b.set_region_results(tb, &[cont, i_next, s_next])?;

    let (_, touts) = b.emit_theta(br_r, tb, &[c0, pr[0]], &[f_int(), f_set()], sp())?;
    b.set_region_results(br_r, &[touts[1]])?;
    let (_, gouts) = b.emit_gamma(body, gt0, &[empty], &[br_z, br_r], &[f_set()], sp())?;
    b.set_region_results(body, &[gouts[0]])?;
    Ok(fid)
}

#[test]
fn law_m1_map_contains_else_get_and_bare_get_fuse_with_zero_mapmake() -> TestRes {
    let mut interner = Interner::new();
    let nf = interner.intern("notFound");

    // M1a: MapContains with MapRemove
    let mut b = ModuleBuilder::new();
    let prod = add_map_producer(&mut b, 10, KeyKind::Direct, true)?;
    let (caller, cbody, cps) = b.begin_function(
        SymId(11),
        &[pspec(1, f_int()), pspec(2, f_int())],
        false,
        sp(),
    )?;
    let m = call1(&mut b, cbody, prod, cps[0], f_map())?;
    let (_, has) = b.emit_prim(cbody, PrimOp::MapContains, &[m, cps[1]], f_bool(), sp())?;
    b.set_region_results(cbody, &[has])?;
    let res =
        fuse_cross_function_collections(&b.finish(), &interner, &CrossFnFuseConfig::release())?;
    validate_module(&res.module)?;
    assert_eq!(count_prim_in_func(&res.module, caller, PrimOp::MapMake), 0);
    assert!(res.stats.map_point_query_fusions >= 1);
    assert!(res.stats.cross_fn_intermediate_maps_eliminated >= 1);

    // M1b: ElseHandle(MapGet) with MapRemove
    let mut b = ModuleBuilder::new();
    let prod = add_map_producer(&mut b, 12, KeyKind::Affine, true)?;
    let (caller, cbody, cps) = b.begin_function(
        SymId(13),
        &[pspec(1, f_int()), pspec(2, f_int())],
        false,
        sp(),
    )?;
    let m = call1(&mut b, cbody, prod, cps[0], f_map())?;
    let (ebody, _) = b.create_region(RegionKind::ElseBody, &[])?;
    let (_, gv) = b.emit_prim(ebody, PrimOp::MapGet, &[m, cps[1]], f_int(), sp())?;
    b.set_region_results(ebody, &[gv])?;
    let (hreg, _) = b.create_region(RegionKind::ElseHandler, &[pspec(9, f_int())])?;
    let cm1 = c_int(&mut b, hreg, -1)?;
    b.set_region_results(hreg, &[cm1])?;
    let arm = [ElseArm {
        atom: nf,
        handler: hreg,
    }];
    let (_, evs) = b.emit_else_handle(cbody, ebody, &arm, None, &[], &[f_int()], sp())?;
    b.set_region_results(cbody, &[evs[0]])?;
    let res =
        fuse_cross_function_collections(&b.finish(), &interner, &CrossFnFuseConfig::release())?;
    validate_module(&res.module)?;
    assert_eq!(count_prim_in_func(&res.module, caller, PrimOp::MapMake), 0);
    assert!(res.stats.map_point_query_fusions >= 1);

    // M1b: Bare MapGet without ElseHandle
    let mut b = ModuleBuilder::new();
    let prod = add_map_producer(&mut b, 14, KeyKind::Direct, false)?;
    let (caller, cbody, cps) = b.begin_function(
        SymId(15),
        &[pspec(1, f_int()), pspec(2, f_int())],
        false,
        sp(),
    )?;
    let m = call1(&mut b, cbody, prod, cps[0], f_map())?;
    let (_, gv) = b.emit_prim(cbody, PrimOp::MapGet, &[m, cps[1]], f_int(), sp())?;
    b.set_region_results(cbody, &[gv])?;
    let res =
        fuse_cross_function_collections(&b.finish(), &interner, &CrossFnFuseConfig::release())?;
    validate_module(&res.module)?;
    assert_eq!(count_prim_in_func(&res.module, caller, PrimOp::MapMake), 0);
    Ok(())
}

#[test]
fn law_m2a_m2b_injective_and_idempotent_streams_and_negative_controls() -> TestRes {
    let mut interner = Interner::new();
    let empty_sym = interner.intern("empty");

    // M2a: Affine injective MapLen -> fused (0 MapMake)
    let mut b = ModuleBuilder::new();
    let prod = add_map_producer(&mut b, 20, KeyKind::Affine, false)?;
    let (caller, cbody, cps) = b.begin_function(SymId(21), &[pspec(1, f_int())], false, sp())?;
    let m = call1(&mut b, cbody, prod, cps[0], f_map())?;
    let (_, len) = b.emit_prim(cbody, PrimOp::MapLen, &[m], f_int(), sp())?;
    b.set_region_results(cbody, &[len])?;
    let res =
        fuse_cross_function_collections(&b.finish(), &interner, &CrossFnFuseConfig::release())?;
    validate_module(&res.module)?;
    assert_eq!(count_prim_in_func(&res.module, caller, PrimOp::MapMake), 0);
    assert!(res.stats.map_injective_stream_fusions >= 1);

    // Negative control: Modulo (i % 7) MapLen -> MUST NOT fuse
    let mut b = ModuleBuilder::new();
    let prod = add_map_producer(&mut b, 22, KeyKind::Modulo, false)?;
    let (_caller, cbody, cps) = b.begin_function(SymId(23), &[pspec(1, f_int())], false, sp())?;
    let m = call1(&mut b, cbody, prod, cps[0], f_map())?;
    let (_, len) = b.emit_prim(cbody, PrimOp::MapLen, &[m], f_int(), sp())?;
    b.set_region_results(cbody, &[len])?;
    let res =
        fuse_cross_function_collections(&b.finish(), &interner, &CrossFnFuseConfig::release())?;
    assert_eq!(res.stats.cross_fn_intermediate_maps_eliminated, 0);

    // Negative control: MapRemove + MapLen -> MUST NOT fuse
    let mut b = ModuleBuilder::new();
    let prod = add_map_producer(&mut b, 24, KeyKind::Direct, true)?;
    let (_caller, cbody, cps) = b.begin_function(SymId(25), &[pspec(1, f_int())], false, sp())?;
    let m = call1(&mut b, cbody, prod, cps[0], f_map())?;
    let (_, len) = b.emit_prim(cbody, PrimOp::MapLen, &[m], f_int(), sp())?;
    b.set_region_results(cbody, &[len])?;
    let res =
        fuse_cross_function_collections(&b.finish(), &interner, &CrossFnFuseConfig::release())?;
    assert_eq!(res.stats.cross_fn_intermediate_maps_eliminated, 0);

    // M2a: MapValues ParFold(ADD) on injective keys -> fused (0 MapMake)
    let mut b = ModuleBuilder::new();
    let prod = add_map_producer(&mut b, 26, KeyKind::Direct, false)?;
    let (caller, cbody, cps) = b.begin_function(SymId(27), &[pspec(1, f_int())], false, sp())?;
    let m = call1(&mut b, cbody, prod, cps[0], f_map())?;
    let (_, vs) = b.emit_prim(cbody, PrimOp::MapValues, &[m], f_arr(), sp())?;
    let (ebody, _) = b.create_region(RegionKind::ElseBody, &[])?;
    let c_add = c_int(&mut b, ebody, i64::from(pf_op::ADD))?;
    let (_, pf) = b.emit_prim(ebody, PrimOp::ParFold, &[vs, c_add], f_int(), sp())?;
    b.set_region_results(ebody, &[pf])?;
    let (hreg, _) = b.create_region(RegionKind::ElseHandler, &[pspec(9, f_int())])?;
    let c0 = c_int(&mut b, hreg, 0)?;
    b.set_region_results(hreg, &[c0])?;
    let arm = [ElseArm {
        atom: empty_sym,
        handler: hreg,
    }];
    let (_, evs) = b.emit_else_handle(cbody, ebody, &arm, None, &[], &[f_int()], sp())?;
    b.set_region_results(cbody, &[evs[0]])?;
    let res =
        fuse_cross_function_collections(&b.finish(), &interner, &CrossFnFuseConfig::release())?;
    validate_module(&res.module)?;
    assert_eq!(count_prim_in_func(&res.module, caller, PrimOp::MapMake), 0);
    assert!(res.stats.map_injective_stream_fusions >= 1);

    // M2b: Non-injective (i % 7) MapKeys ParFold(MAX) -> fused (IdempotentFold)!
    let mut b = ModuleBuilder::new();
    let prod = add_map_producer(&mut b, 28, KeyKind::Modulo, false)?;
    let (caller, cbody, cps) = b.begin_function(SymId(29), &[pspec(1, f_int())], false, sp())?;
    let m = call1(&mut b, cbody, prod, cps[0], f_map())?;
    let (_, ks) = b.emit_prim(cbody, PrimOp::MapKeys, &[m], f_arr(), sp())?;
    let (ebody, _) = b.create_region(RegionKind::ElseBody, &[])?;
    let c_max = c_int(&mut b, ebody, i64::from(pf_op::MAX))?;
    let (_, pf) = b.emit_prim(ebody, PrimOp::ParFold, &[ks, c_max], f_int(), sp())?;
    b.set_region_results(ebody, &[pf])?;
    let (hreg, _) = b.create_region(RegionKind::ElseHandler, &[pspec(9, f_int())])?;
    let c0 = c_int(&mut b, hreg, 0)?;
    b.set_region_results(hreg, &[c0])?;
    let arm = [ElseArm {
        atom: empty_sym,
        handler: hreg,
    }];
    let (_, evs) = b.emit_else_handle(cbody, ebody, &arm, None, &[], &[f_int()], sp())?;
    b.set_region_results(cbody, &[evs[0]])?;
    let res =
        fuse_cross_function_collections(&b.finish(), &interner, &CrossFnFuseConfig::release())?;
    validate_module(&res.module)?;
    assert_eq!(count_prim_in_func(&res.module, caller, PrimOp::MapMake), 0);
    assert!(res.stats.map_idempotent_fusions >= 1);

    // Negative control: f64 ParFold(ADD) rejected even on injective keys
    let mut b = ModuleBuilder::new();
    let f_f64 = EdgeFact::typed(ZirType::F64);
    let prod = add_map_producer(&mut b, 30, KeyKind::Direct, false)?;
    let (_caller, cbody, cps) = b.begin_function(SymId(31), &[pspec(1, f_int())], false, sp())?;
    let m = call1(&mut b, cbody, prod, cps[0], f_map())?;
    let (_, vs) = b.emit_prim(cbody, PrimOp::MapValues, &[m], f_arr(), sp())?;
    let (ebody, _) = b.create_region(RegionKind::ElseBody, &[])?;
    let c_add = c_int(&mut b, ebody, i64::from(pf_op::ADD))?;
    let (_, pf) = b.emit_prim(ebody, PrimOp::ParFold, &[vs, c_add], f_f64.clone(), sp())?;
    b.set_region_results(ebody, &[pf])?;
    let (hreg, _) = b.create_region(RegionKind::ElseHandler, &[pspec(9, f_int())])?;
    let (_, fz) = b.emit_const(hreg, ConstVal::F64(CanonF64::new(0.0)), f_f64.clone(), sp())?;
    b.set_region_results(hreg, &[fz])?;
    let arm = [ElseArm {
        atom: empty_sym,
        handler: hreg,
    }];
    let (_, evs) = b.emit_else_handle(cbody, ebody, &arm, None, &[], &[f_f64], sp())?;
    b.set_region_results(cbody, &[evs[0]])?;
    let res =
        fuse_cross_function_collections(&b.finish(), &interner, &CrossFnFuseConfig::release())?;
    assert_eq!(res.stats.cross_fn_intermediate_maps_eliminated, 0);
    Ok(())
}

#[test]
fn law_m3_set_contains_len_and_ordered_values_and_injectivity_unit_cases() -> TestRes {
    let mut interner = Interner::new();
    let empty_sym = interner.intern("empty");

    // M3a: SetContains with SetRemove
    let mut b = ModuleBuilder::new();
    let prod = add_set_producer(&mut b, 40, false, true)?;
    let (caller, cbody, cps) = b.begin_function(
        SymId(41),
        &[pspec(1, f_int()), pspec(2, f_int())],
        false,
        sp(),
    )?;
    let s = call1(&mut b, cbody, prod, cps[0], f_set())?;
    let (_, has) = b.emit_prim(cbody, PrimOp::SetContains, &[s, cps[1]], f_bool(), sp())?;
    b.set_region_results(cbody, &[has])?;
    let res =
        fuse_cross_function_collections(&b.finish(), &interner, &CrossFnFuseConfig::release())?;
    validate_module(&res.module)?;
    assert_eq!(count_prim_in_func(&res.module, caller, PrimOp::SetMake), 0);
    assert!(res.stats.set_fusions >= 1);
    assert!(res.stats.cross_fn_intermediate_sets_eliminated >= 1);

    // M3b: Injective SetLen -> fused
    let mut b = ModuleBuilder::new();
    let prod = add_set_producer(&mut b, 42, false, false)?;
    let (caller, cbody, cps) = b.begin_function(SymId(43), &[pspec(1, f_int())], false, sp())?;
    let s = call1(&mut b, cbody, prod, cps[0], f_set())?;
    let (_, len) = b.emit_prim(cbody, PrimOp::SetLen, &[s], f_int(), sp())?;
    b.set_region_results(cbody, &[len])?;
    let res =
        fuse_cross_function_collections(&b.finish(), &interner, &CrossFnFuseConfig::release())?;
    validate_module(&res.module)?;
    assert_eq!(count_prim_in_func(&res.module, caller, PrimOp::SetMake), 0);
    assert!(res.stats.set_fusions >= 1);

    // M3c: Non-injective (i % 7) SeqOrderedValues ParFold(MIN) -> fused
    let mut b = ModuleBuilder::new();
    let prod = add_set_producer(&mut b, 44, true, false)?;
    let (caller, cbody, cps) = b.begin_function(SymId(45), &[pspec(1, f_int())], false, sp())?;
    let s = call1(&mut b, cbody, prod, cps[0], f_set())?;
    let (_, seq) = b.emit_prim(cbody, PrimOp::SeqOrderedValues, &[s], f_arr(), sp())?;
    let (ebody, _) = b.create_region(RegionKind::ElseBody, &[])?;
    let c_min = c_int(&mut b, ebody, i64::from(pf_op::MIN))?;
    let (_, pf) = b.emit_prim(ebody, PrimOp::ParFold, &[seq, c_min], f_int(), sp())?;
    b.set_region_results(ebody, &[pf])?;
    let (hreg, _) = b.create_region(RegionKind::ElseHandler, &[pspec(9, f_int())])?;
    let c0 = c_int(&mut b, hreg, 0)?;
    b.set_region_results(hreg, &[c0])?;
    let arm = [ElseArm {
        atom: empty_sym,
        handler: hreg,
    }];
    let (_, evs) = b.emit_else_handle(cbody, ebody, &arm, None, &[], &[f_int()], sp())?;
    b.set_region_results(cbody, &[evs[0]])?;
    let res =
        fuse_cross_function_collections(&b.finish(), &interner, &CrossFnFuseConfig::release())?;
    validate_module(&res.module)?;
    assert_eq!(count_prim_in_func(&res.module, caller, PrimOp::SetMake), 0);
    assert!(res.stats.set_fusions >= 1);

    // Direct KeyInjectivityProof checks for TupleIv and multi-insert rejection
    let mut b = ModuleBuilder::new();
    let prod = add_map_producer(&mut b, 46, KeyKind::Tuple, false)?;
    let m = b.finish();
    let fbody = m.funcs.get(prod).ok_or("missing func")?.body;
    let theta_body = super::clone::collect_subtree_regions(&m, fbody)
        .into_iter()
        .find(|&r| m.regions.get(r).map(|x| x.kind) == Some(RegionKind::ThetaBody))
        .ok_or("missing theta body")?;
    let map_set_key: ValueId = m
        .regions
        .get(theta_body)
        .ok_or("missing region")?
        .nodes
        .iter()
        .find_map(|&n| {
            (m.nodes.get(n).map(|x| x.kind) == Some(NodeKind::Prim(PrimOp::MapSet)))
                .then(|| m.node_inputs(n).and_then(|i| i.get(1).copied()))
                .flatten()
        })
        .ok_or("missing MapSet key")?;
    assert!(matches!(
        prove_theta_keys_injective(&m, theta_body, &[map_set_key], 1),
        KeyInjectivityProof::TupleIv { .. }
    ));
    assert_eq!(
        prove_theta_keys_injective(&m, theta_body, &[map_set_key], 2),
        KeyInjectivityProof::NotProven
    );
    Ok(())
}

#[test]
fn negative_controls_escaping_map_and_cryptosafe_caller_not_fused() -> TestRes {
    let interner = Interner::new();
    // 1. Escaping Map returned from caller
    let mut b = ModuleBuilder::new();
    let prod = add_map_producer(&mut b, 50, KeyKind::Direct, false)?;
    let (_caller, cbody, cps) = b.begin_function(SymId(51), &[pspec(1, f_int())], false, sp())?;
    let m = call1(&mut b, cbody, prod, cps[0], f_map())?;
    b.set_region_results(cbody, &[m])?;
    let res =
        fuse_cross_function_collections(&b.finish(), &interner, &CrossFnFuseConfig::release())?;
    assert_eq!(res.stats.cross_fn_intermediate_maps_eliminated, 0);

    // 2. @cryptosafe caller refuses fusion
    let mut b = ModuleBuilder::new();
    let prod = add_map_producer(&mut b, 52, KeyKind::Direct, false)?;
    let (caller, cbody, cps) = b.begin_function(
        SymId(53),
        &[pspec(1, f_int()), pspec(2, f_int())],
        false,
        sp(),
    )?;
    let m = call1(&mut b, cbody, prod, cps[0], f_map())?;
    let (_, has) = b.emit_prim(cbody, PrimOp::MapContains, &[m, cps[1]], f_bool(), sp())?;
    b.set_region_results(cbody, &[has])?;
    b.record_cryptosafe(caller);
    let res =
        fuse_cross_function_collections(&b.finish(), &interner, &CrossFnFuseConfig::release())?;
    assert_eq!(res.stats.cross_fn_intermediate_maps_eliminated, 0);
    Ok(())
}
