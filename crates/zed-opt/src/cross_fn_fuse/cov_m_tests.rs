//! Targeted unit tests covering [`super::hoist_parfold`], [`super::hoist_parfold_emit`],
//! [`super::hoist_zip`], and multi-param sibling-producer fusion in [`super::analyze`] /
//! [`super::sites`] / [`super::hoist`] (`Wave O24`).

#![forbid(unsafe_code)]

use std::error::Error;

use zed_intern::{Interner, SymId};
use zed_num::Int;
use zed_zir::builder::ModuleBuilder;
use zed_zir::par_fold_flags::{ParFoldFlags, carrier as pf_carrier, op as pf_op, policy as pf_pol};
use zed_zir::{
    ApplyTarget, ConstVal, EdgeFact, ElseArm, EmptyLevelPolicy, FuncId, IdSpan, LineageTransform,
    PrimOp, RegionId, RegionKind, ReindexEmitSpec, RemapMoveKind, ValueId,
    ZIR_INJECTIVITY_CATALOG_VERSION, ZirCatalogEntry, ZirEdgeInvertibility, ZirInjectivityCert,
    ZirType, ZirWitnessDetail, validate_module,
};

use super::hoist_parfold::is_else_parfold_use;
use super::tests::{TestRes, c_int, call1, f_arr, f_bool, f_int, pspec, sp};
use super::{CrossFnFuseConfig, fuse_cross_function_collections};

fn f_arr_bool() -> EdgeFact {
    EdgeFact::typed(ZirType::Array(Box::new(ZirType::Bool)))
}

fn f_map_int() -> EdgeFact {
    EdgeFact::typed(ZirType::Map(Box::new(ZirType::Int), Box::new(ZirType::Int)))
}

fn pf_flags(op: u8, carrier: u8, empty_returns_atom: bool) -> ParFoldFlags {
    ParFoldFlags {
        op,
        policy: pf_pol::CANONICAL_TREE,
        carrier,
        empty_returns_atom,
    }
}

/// Builds `for i in 0..<n { i * scale + bias }` as a guarded `Gamma(0 < n) -> Theta` producer.
fn add_range_producer_fn(
    b: &mut ModuleBuilder,
    sym: u32,
    scale: i64,
    bias: i64,
    alt_form: bool,
    filter_even: bool,
) -> Result<FuncId, Box<dyn Error>> {
    let (fid, root, ps) = b.begin_function(SymId(sym), &[pspec(1, f_int())], false, sp())?;
    let n = ps[0];
    let z = c_int(b, root, 0)?;
    let (_, empty) = b.emit_prim(root, PrimOp::ArrayMake, &[], f_arr(), sp())?;
    let (_, cond) = if alt_form {
        b.emit_prim(root, PrimOp::Gt, &[n, z], f_bool(), sp())?
    } else {
        b.emit_prim(root, PrimOp::Lt, &[z, n], f_bool(), sp())?
    };
    let g_specs = [pspec(2, f_arr()), pspec(3, f_int()), pspec(4, f_int())];
    let (br_e, pe) = b.create_region(RegionKind::GammaBranch, &g_specs)?;
    b.set_region_results(br_e, &[pe[0]])?;

    let (br_r, pr) = b.create_region(RegionKind::GammaBranch, &g_specs)?;
    let (th, tp) = b.create_region(RegionKind::ThetaBody, &g_specs)?;
    let (t_arr, t_i, t_n) = (tp[0], tp[1], tp[2]);
    let (ks, kb) = (c_int(b, th, scale)?, c_int(b, th, bias)?);
    let (_, prod) = b.emit_prim(th, PrimOp::Mul, &[t_i, ks], f_int(), sp())?;
    let (_, elem) = b.emit_prim(th, PrimOp::Add, &[prod, kb], f_int(), sp())?;
    let next_arr = if filter_even {
        let (c2, z0) = (c_int(b, th, 2)?, c_int(b, th, 0)?);
        let (_, rem) = b.emit_prim(th, PrimOp::Mod, &[elem, c2], f_int(), sp())?;
        let (_, ev) = b.emit_prim(th, PrimOp::Eq, &[rem, z0], f_bool(), sp())?;
        let (bf, fp0) = b.create_region(RegionKind::GammaBranch, &[pspec(5, f_arr())])?;
        b.set_region_results(bf, &[fp0[0]])?;
        let (bt, fp1) = b.create_region(RegionKind::GammaBranch, &[pspec(5, f_arr())])?;
        let (_, pushed) = b.emit_prim(bt, PrimOp::ArrayPush, &[fp1[0], elem], f_arr(), sp())?;
        b.set_region_results(bt, &[pushed])?;
        b.emit_gamma(th, ev, &[t_arr], &[bf, bt], &[f_arr()], sp())?
            .1[0]
    } else {
        b.emit_prim(th, PrimOp::ArrayPush, &[t_arr, elem], f_arr(), sp())?
            .1
    };
    let one = c_int(b, th, 1)?;
    let (_, next_i) = if alt_form {
        b.emit_prim(th, PrimOp::Add, &[one, t_i], f_int(), sp())?
    } else {
        b.emit_prim(th, PrimOp::Add, &[t_i, one], f_int(), sp())?
    };
    let (_, cont) = if alt_form {
        let (_, ni2) = b.emit_prim(th, PrimOp::Add, &[t_i, one], f_int(), sp())?;
        b.emit_prim(th, PrimOp::Gt, &[t_n, ni2], f_bool(), sp())?
    } else {
        b.emit_prim(th, PrimOp::Lt, &[next_i, t_n], f_bool(), sp())?
    };
    b.set_region_results(th, &[cont, next_arr, next_i, t_n])?;
    let (_, touts) = b.emit_theta(br_r, th, &pr, &[f_arr(), f_int(), f_int()], sp())?;
    b.set_region_results(br_r, &[touts[0]])?;
    let (_, gouts) = b.emit_gamma(root, cond, &[empty, z, n], &[br_e, br_r], &[f_arr()], sp())?;
    b.set_region_results(root, &[gouts[0]])?;
    Ok(fid)
}

/// Builds an unguarded `[bool]` producer `for i in 0..<n { i mod 2 == 0 }`.
fn add_bool_producer_fn(b: &mut ModuleBuilder, sym: u32) -> Result<FuncId, Box<dyn Error>> {
    let (fid, root, ps) = b.begin_function(SymId(sym), &[pspec(1, f_int())], false, sp())?;
    let n = ps[0];
    let z = c_int(b, root, 0)?;
    let (_, empty) = b.emit_prim(root, PrimOp::ArrayMake, &[], f_arr_bool(), sp())?;
    let specs = [pspec(2, f_arr_bool()), pspec(3, f_int()), pspec(4, f_int())];
    let (th, tp) = b.create_region(RegionKind::ThetaBody, &specs)?;
    let (c2, z0) = (c_int(b, th, 2)?, c_int(b, th, 0)?);
    let (_, rem) = b.emit_prim(th, PrimOp::Mod, &[tp[1], c2], f_int(), sp())?;
    let (_, ev) = b.emit_prim(th, PrimOp::Eq, &[rem, z0], f_bool(), sp())?;
    let (_, pushed) = b.emit_prim(th, PrimOp::ArrayPush, &[tp[0], ev], f_arr_bool(), sp())?;
    let one = c_int(b, th, 1)?;
    let (_, ni) = b.emit_prim(th, PrimOp::Add, &[tp[1], one], f_int(), sp())?;
    let (_, cont) = b.emit_prim(th, PrimOp::Lt, &[ni, tp[2]], f_bool(), sp())?;
    b.set_region_results(th, &[cont, pushed, ni, tp[2]])?;
    let (_, outs) = b.emit_theta(
        root,
        th,
        &[empty, z, n],
        &[f_arr_bool(), f_int(), f_int()],
        sp(),
    )?;
    b.set_region_results(root, &[outs[0]])?;
    Ok(fid)
}

/// Builds a consumer applying optional `Discard(even)` + `Reindex(id, x -> x*2)` + `ParFold`.
#[expect(clippy::too_many_arguments, reason = "test helper for ParFold matrix")]
fn add_parfold_consumer_fn(
    b: &mut ModuleBuilder,
    sym: u32,
    in_fact: EdgeFact,
    out_fact: EdgeFact,
    with_stages: bool,
    wrap_else: bool,
    flags: ParFoldFlags,
    empty_cv: ConstVal,
) -> Result<FuncId, Box<dyn Error>> {
    let (fid, root, ps) = b.begin_function(SymId(sym), &[pspec(1, in_fact)], false, sp())?;
    let mut cur = ps[0];
    if with_stages {
        let (fl, fp) = b.create_region(RegionKind::Lambda, &[pspec(2, f_int())])?;
        let (c2, z0) = (c_int(b, fl, 2)?, c_int(b, fl, 0)?);
        let (_, rem) = b.emit_prim(fl, PrimOp::Mod, &[fp[0], c2], f_int(), sp())?;
        let (_, pred) = b.emit_prim(fl, PrimOp::Eq, &[rem, z0], f_bool(), sp())?;
        b.set_region_results(fl, &[pred])?;
        let (_, fl_v) = b.emit_lambda(root, fl, 1, 1, &[], EdgeFact::unknown(), sp())?;
        cur = b
            .emit_discard(
                root,
                cur,
                fl_v,
                false,
                EmptyLevelPolicy::PreserveEmpty,
                None,
                f_map_int(),
                sp(),
            )?
            .1;

        let (idl, ip) = b.create_region(RegionKind::Lambda, &[pspec(3, f_int())])?;
        b.set_region_results(idl, &[ip[0]])?;
        let (_, id_v) = b.emit_lambda(root, idl, 1, 1, &[], EdgeFact::unknown(), sp())?;

        let (ml, mp) = b.create_region(RegionKind::Lambda, &[pspec(4, f_int())])?;
        let k2 = c_int(b, ml, 2)?;
        let (_, mv) = b.emit_prim(ml, PrimOp::Mul, &[mp[0], k2], f_int(), sp())?;
        b.set_region_results(ml, &[mv])?;
        let (_, ml_v) = b.emit_lambda(root, ml, 1, 1, &[], EdgeFact::unknown(), sp())?;
        let spec = ReindexEmitSpec {
            move_kind: RemapMoveKind::Repack,
            cert: ZirInjectivityCert {
                catalog_version: ZIR_INJECTIVITY_CATALOG_VERSION,
                entry: ZirCatalogEntry::Identity,
                invertibility: ZirEdgeInvertibility::Bijective,
                requires_collision_atom: false,
                digest: zed_hash::Digest([0; 32]),
                detail: ZirWitnessDetail::Identity,
                sub_witnesses: Vec::new(),
            },
            lineage: LineageTransform::Preserve,
            empty_level_policy: EmptyLevelPolicy::PreserveEmpty,
            may_collide: false,
            keypath: None,
        };
        cur = b
            .emit_reindex(root, cur, id_v, Some(ml_v), spec, f_map_int(), sp())?
            .1;
    }
    let fv = c_int(b, root, flags.encode())?;
    let res = if wrap_else {
        let (eb, _) = b.create_region(RegionKind::ElseBody, &[])?;
        let (_, pf) = b.emit_prim(eb, PrimOp::ParFold, &[cur, fv], out_fact.clone(), sp())?;
        b.set_region_results(eb, &[pf])?;
        let (eh, _) =
            b.create_region(RegionKind::ElseHandler, &[pspec(92, EdgeFact::unknown())])?;
        let (_, ev) = b.emit_const(eh, empty_cv, out_fact.clone(), sp())?;
        b.set_region_results(eh, &[ev])?;
        let arm = ElseArm {
            atom: SymId(90),
            handler: eh,
        };
        b.emit_else_handle(root, eb, &[arm], None, &[], &[out_fact], sp())?
            .1[0]
    } else {
        b.emit_prim(root, PrimOp::ParFold, &[cur, fv], out_fact, sp())?
            .1
    };
    b.set_region_results(root, &[res])?;
    Ok(fid)
}

/// Builds a 2-input zipped dot-product consumer reading `ArrayLen` + `ElseHandle(ArrayGet)`.
fn add_zip_dot_consumer_fn(b: &mut ModuleBuilder, sym: u32) -> Result<FuncId, Box<dyn Error>> {
    let (fid, root, ps) = b.begin_function(
        SymId(sym),
        &[pspec(1, f_arr()), pspec(2, f_arr())],
        false,
        sp(),
    )?;
    let (xs, ys) = (ps[0], ps[1]);
    let (_, lx) = b.emit_prim(root, PrimOp::ArrayLen, &[xs], f_int(), sp())?;
    let (_, ly) = b.emit_prim(root, PrimOp::ArrayLen, &[ys], f_int(), sp())?;
    let (_, lt) = b.emit_prim(root, PrimOp::Lt, &[lx, ly], f_bool(), sp())?;
    let specs = [pspec(3, f_int()), pspec(4, f_int())];
    let (bf, pf0) = b.create_region(RegionKind::GammaBranch, &specs)?;
    b.set_region_results(bf, &[pf0[1]])?;
    let (bt, pt0) = b.create_region(RegionKind::GammaBranch, &specs)?;
    b.set_region_results(bt, &[pt0[0]])?;
    let lim = b
        .emit_gamma(root, lt, &[lx, ly], &[bf, bt], &[f_int()], sp())?
        .1[0];
    let z = c_int(b, root, 0)?;
    let tspecs = [pspec(5, f_int()), pspec(6, f_int()), pspec(7, f_int())];
    let (th, tp) = b.create_region(RegionKind::ThetaBody, &tspecs)?;
    let mk_get = |b: &mut ModuleBuilder, arr: ValueId| -> Result<ValueId, Box<dyn Error>> {
        let (eb, _) = b.create_region(RegionKind::ElseBody, &[])?;
        let (_, g) = b.emit_prim(eb, PrimOp::ArrayGet, &[arr, tp[0]], f_int(), sp())?;
        b.set_region_results(eb, &[g])?;
        let (eh, _) =
            b.create_region(RegionKind::ElseHandler, &[pspec(92, EdgeFact::unknown())])?;
        let hz = c_int(b, eh, 0)?;
        b.set_region_results(eh, &[hz])?;
        let arm = ElseArm {
            atom: SymId(91),
            handler: eh,
        };
        Ok(
            b.emit_else_handle(th, eb, &[arm], None, &[], &[f_int()], sp())?
                .1[0],
        )
    };
    let a = mk_get(b, xs)?;
    let bv = mk_get(b, ys)?;
    let (_, ab) = b.emit_prim(th, PrimOp::Mul, &[a, bv], f_int(), sp())?;
    let (_, nacc) = b.emit_prim(th, PrimOp::Add, &[tp[1], ab], f_int(), sp())?;
    let one = c_int(b, th, 1)?;
    let (_, ni) = b.emit_prim(th, PrimOp::Add, &[tp[0], one], f_int(), sp())?;
    let (_, cont) = b.emit_prim(th, PrimOp::Lt, &[ni, tp[2]], f_bool(), sp())?;
    b.set_region_results(th, &[cont, ni, nacc, tp[2]])?;
    let (_, outs) = b.emit_theta(root, th, &[z, z, lim], &[f_int(), f_int(), f_int()], sp())?;
    b.set_region_results(root, &[outs[1]])?;
    Ok(fid)
}

#[test]
fn parfold_chain_ops_filtered_guarded_bare_and_bool() -> TestRes {
    let ops = [
        (
            pf_op::ADD,
            pf_carrier::INT,
            true,
            true,
            ConstVal::Int(Int::from(0)),
            false,
        ),
        (
            pf_op::MIN,
            pf_carrier::INT,
            false,
            true,
            ConstVal::Int(Int::from(99)),
            true,
        ),
        (
            pf_op::MAX,
            pf_carrier::INT,
            false,
            true,
            ConstVal::Int(Int::from(-9)),
            true,
        ),
        (
            pf_op::MUL,
            pf_carrier::INT,
            false,
            false,
            ConstVal::Int(Int::from(1)),
            false,
        ),
        (
            pf_op::BIT_AND,
            pf_carrier::INT,
            false,
            false,
            ConstVal::Int(Int::from(-1)),
            false,
        ),
        (
            pf_op::BIT_OR,
            pf_carrier::INT,
            false,
            false,
            ConstVal::Int(Int::from(0)),
            false,
        ),
        (
            pf_op::BIT_XOR,
            pf_carrier::INT,
            false,
            false,
            ConstVal::Int(Int::from(0)),
            false,
        ),
    ];
    for (idx, (op, carrier, stages, wrap_else, empty_cv, filt)) in ops.into_iter().enumerate() {
        let int = Interner::new();
        let mut b = ModuleBuilder::new();
        let p = add_range_producer_fn(&mut b, 10, 3, 1, false, filt)?;
        let c = add_parfold_consumer_fn(
            &mut b,
            20,
            f_arr(),
            f_int(),
            stages,
            wrap_else,
            pf_flags(op, carrier, wrap_else),
            empty_cv,
        )?;
        let (_, mr, ps) = b.begin_function(SymId(30), &[pspec(1, f_int())], false, sp())?;
        let mid = call1(&mut b, mr, p, ps[0], f_arr())?;
        let out = call1(&mut b, mr, c, mid, f_int())?;
        b.set_region_results(mr, &[out])?;
        let m = b.finish();
        let res = fuse_cross_function_collections(&m, &int, &CrossFnFuseConfig::release())?;
        validate_module(&res.module)?;
        assert!(
            res.stats.cross_fn_intermediate_arrays_eliminated >= 1,
            "case {idx} failed: {:?}",
            res.stats
        );
    }

    for op in [pf_op::AND, pf_op::OR] {
        let int = Interner::new();
        let mut b = ModuleBuilder::new();
        let p = add_bool_producer_fn(&mut b, 10)?;
        let c = add_parfold_consumer_fn(
            &mut b,
            20,
            f_arr_bool(),
            f_bool(),
            false,
            false,
            pf_flags(op, pf_carrier::BOOL, false),
            ConstVal::Bool(op == pf_op::AND),
        )?;
        let (_, mr, ps) = b.begin_function(SymId(30), &[pspec(1, f_int())], false, sp())?;
        let mid = call1(&mut b, mr, p, ps[0], f_arr_bool())?;
        let out = call1(&mut b, mr, c, mid, f_bool())?;
        b.set_region_results(mr, &[out])?;
        let m = b.finish();
        let res = fuse_cross_function_collections(&m, &int, &CrossFnFuseConfig::release())?;
        validate_module(&res.module)?;
        assert!(res.stats.cross_fn_intermediate_arrays_eliminated >= 1);
    }
    Ok(())
}

#[test]
fn parfold_negative_guards_and_else_helper() -> TestRes {
    let int = Interner::new();
    let mut b = ModuleBuilder::new();
    let p = add_range_producer_fn(&mut b, 10, 2, 1, false, false)?;
    let c_f64 = add_parfold_consumer_fn(
        &mut b,
        20,
        f_arr(),
        f_int(),
        false,
        true,
        pf_flags(pf_op::ADD, pf_carrier::F64, true),
        ConstVal::Int(Int::from(0)),
    )?;
    let c_atom = add_parfold_consumer_fn(
        &mut b,
        21,
        f_arr(),
        f_int(),
        false,
        false,
        pf_flags(pf_op::ADD, pf_carrier::INT, true),
        ConstVal::Int(Int::from(0)),
    )?;
    let (_, mr, ps) = b.begin_function(SymId(30), &[pspec(1, f_int())], false, sp())?;
    let m1 = call1(&mut b, mr, p, ps[0], f_arr())?;
    let r1 = call1(&mut b, mr, c_f64, m1, f_int())?;
    let m2 = call1(&mut b, mr, p, ps[0], f_arr())?;
    let r2 = call1(&mut b, mr, c_atom, m2, f_int())?;
    let (_, sum) = b.emit_prim(mr, PrimOp::Add, &[r1, r2], f_int(), sp())?;
    b.set_region_results(mr, &[sum])?;
    let m = b.finish();
    let res = fuse_cross_function_collections(&m, &int, &CrossFnFuseConfig::release())?;
    assert_eq!(res.stats.cross_fn_intermediate_arrays_eliminated, 0);
    assert!(!is_else_parfold_use(
        &m,
        RegionId(999),
        IdSpan::EMPTY,
        ps[0]
    ));
    Ok(())
}

#[test]
fn zip_dot_two_input_deforestation_and_sibling_guards() -> TestRes {
    let int = Interner::new();
    let mut b = ModuleBuilder::new();
    let pa = add_range_producer_fn(&mut b, 10, 2, 1, false, false)?;
    let pb = add_range_producer_fn(&mut b, 11, 3, 2, true, false)?;
    let zip = add_zip_dot_consumer_fn(&mut b, 20)?;
    let (_, mr, ps) = b.begin_function(SymId(30), &[pspec(1, f_int())], false, sp())?;
    let a = call1(&mut b, mr, pa, ps[0], f_arr())?;
    let bv = call1(&mut b, mr, pb, ps[0], f_arr())?;
    let dot = b
        .emit_apply(mr, ApplyTarget::Direct(zip), &[a, bv], &[f_int()], sp())?
        .1[0];
    b.set_region_results(mr, &[dot])?;
    let m = b.finish();
    let res = fuse_cross_function_collections(&m, &int, &CrossFnFuseConfig::release())?;
    validate_module(&res.module)?;
    assert_eq!(res.stats.cross_fn_collections_fused, 1);
    assert!(res.stats.cross_fn_intermediate_arrays_eliminated >= 2);

    // Negative control: filtered producer cannot be deforested as unconditional 0..<hi indexable.
    let mut b2 = ModuleBuilder::new();
    let pf = add_range_producer_fn(&mut b2, 10, 2, 1, false, true)?;
    let pb2 = add_range_producer_fn(&mut b2, 11, 3, 2, false, false)?;
    let zip2 = add_zip_dot_consumer_fn(&mut b2, 20)?;
    let (_, mr2, ps2) = b2.begin_function(SymId(30), &[pspec(1, f_int())], false, sp())?;
    let a2 = call1(&mut b2, mr2, pf, ps2[0], f_arr())?;
    let bv2 = call1(&mut b2, mr2, pb2, ps2[0], f_arr())?;
    let dot2 = b2
        .emit_apply(mr2, ApplyTarget::Direct(zip2), &[a2, bv2], &[f_int()], sp())?
        .1[0];
    b2.set_region_results(mr2, &[dot2])?;
    let m2 = b2.finish();
    let res2 = fuse_cross_function_collections(&m2, &int, &CrossFnFuseConfig::release())?;
    validate_module(&res2.module)?;
    assert_eq!(res2.stats.cross_fn_intermediate_arrays_eliminated, 1);
    Ok(())
}
