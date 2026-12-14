//! Second batch of targeted unit coverage tests closing `>= 95.0%` R/F/L on
//! [`super::analyze`], [`super::sites`], [`super::hoist_parfold`],
//! [`super::hoist_parfold_emit`], and [`super::hoist_zip`] (`Wave O24`).

#![forbid(unsafe_code)]

use std::error::Error;

use zed_intern::{Interner, SymId};
use zed_zir::builder::ModuleBuilder;
use zed_zir::par_fold_flags::{ParFoldFlags, carrier as pf_carrier, op as pf_op, policy as pf_pol};
use zed_zir::{
    ApplyTarget, ConstVal, EdgeFact, ElseArm, EmptyLevelPolicy, FuncId, LineageTransform, PrimOp,
    RegionKind, ReindexEmitSpec, RemapMoveKind, ValueId, ZIR_INJECTIVITY_CATALOG_VERSION,
    ZirCatalogEntry, ZirEdgeInvertibility, ZirInjectivityCert, ZirType, ZirWitnessDetail,
    validate_module,
};

use super::tests::{TestRes, c_int, call1, f_arr, f_bool, f_int, pspec, sp};
use super::{CrossFnFuseConfig, fuse_cross_function_collections};

pub(super) fn pf_flags(op: u8, carrier: u8, empty_returns_atom: bool) -> ParFoldFlags {
    ParFoldFlags {
        op,
        policy: pf_pol::CANONICAL_TREE,
        carrier,
        empty_returns_atom,
    }
}

pub(super) fn f_map_int() -> EdgeFact {
    EdgeFact::typed(ZirType::Map(Box::new(ZirType::Int), Box::new(ZirType::Int)))
}

fn id_reindex_spec() -> ReindexEmitSpec {
    ReindexEmitSpec {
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
    }
}

/// Builds `for i in start..<n { elem(i) }` with optional nested `Gamma` in `elem(i)`,
/// optional bad guard (`Eq` instead of `Lt`), and optional extra loop-carried dependency.
fn add_custom_range_producer(
    b: &mut ModuleBuilder,
    sym: u32,
    start_iv: i64,
    bad_guard: bool,
    nested_gamma_elem: bool,
    depend_on_extra_iv: bool,
    bad_cont: bool,
) -> Result<FuncId, Box<dyn Error>> {
    let (fid, root, ps) = b.begin_function(SymId(sym), &[pspec(1, f_int())], false, sp())?;
    let n = ps[0];
    let z = c_int(b, root, start_iv)?;
    let (_, empty) = b.emit_prim(root, PrimOp::ArrayMake, &[], f_arr(), sp())?;
    let (_, cond) = if bad_guard {
        b.emit_prim(root, PrimOp::Eq, &[z, n], f_bool(), sp())?
    } else {
        b.emit_prim(root, PrimOp::Lt, &[z, n], f_bool(), sp())?
    };
    let g_specs = [pspec(2, f_arr()), pspec(3, f_int()), pspec(4, f_int())];
    let (br_e, pe) = b.create_region(RegionKind::GammaBranch, &g_specs)?;
    b.set_region_results(br_e, &[pe[0]])?;

    let (br_r, pr) = b.create_region(RegionKind::GammaBranch, &g_specs)?;
    let (th, tp) = b.create_region(RegionKind::ThetaBody, &g_specs)?;
    let (t_arr, t_i, t_n) = (tp[0], tp[1], tp[2]);
    let elem = if nested_gamma_elem {
        // Reuses `t_i` twice (`t_i * t_i`) + pure nested `Gamma` + outer capture `n`.
        let (_, sq) = b.emit_prim(th, PrimOp::Mul, &[t_i, t_i], f_int(), sp())?;
        let k5 = c_int(b, th, 5)?;
        let (_, cmp) = b.emit_prim(th, PrimOp::Lt, &[t_i, k5], f_bool(), sp())?;
        let (bf, fp0) = b.create_region(RegionKind::GammaBranch, &[pspec(6, f_int())])?;
        let (_, bfv) = b.emit_prim(bf, PrimOp::Add, &[fp0[0], n], f_int(), sp())?;
        b.set_region_results(bf, &[bfv])?;
        let (bt, fp1) = b.create_region(RegionKind::GammaBranch, &[pspec(6, f_int())])?;
        b.set_region_results(bt, &[fp1[0]])?;
        b.emit_gamma(th, cmp, &[sq], &[bf, bt], &[f_int()], sp())?.1[0]
    } else if depend_on_extra_iv {
        b.emit_prim(th, PrimOp::Add, &[t_i, t_n], f_int(), sp())?.1
    } else {
        let k2 = c_int(b, th, 2)?;
        b.emit_prim(th, PrimOp::Mul, &[t_i, k2], f_int(), sp())?.1
    };
    let (_, pushed) = b.emit_prim(th, PrimOp::ArrayPush, &[t_arr, elem], f_arr(), sp())?;
    let one = c_int(b, th, 1)?;
    let (_, ni) = b.emit_prim(th, PrimOp::Add, &[t_i, one], f_int(), sp())?;
    let (_, cont) = if bad_cont {
        b.emit_prim(th, PrimOp::Eq, &[ni, t_n], f_bool(), sp())?
    } else {
        b.emit_prim(th, PrimOp::Lt, &[ni, t_n], f_bool(), sp())?
    };
    b.set_region_results(th, &[cont, pushed, ni, t_n])?;
    let (_, touts) = b.emit_theta(br_r, th, &pr, &[f_arr(), f_int(), f_int()], sp())?;
    b.set_region_results(br_r, &[touts[0]])?;
    let (_, gouts) = b.emit_gamma(root, cond, &[empty, z, n], &[br_e, br_r], &[f_arr()], sp())?;
    b.set_region_results(root, &[gouts[0]])?;
    Ok(fid)
}

/// Builds a 2-param consumer reading `ArrayLen` + `ElseHandle(ArrayGet)`.
fn add_two_param_reader(
    b: &mut ModuleBuilder,
    sym: u32,
    two_arms: bool,
    extra_body_op: bool,
) -> Result<FuncId, Box<dyn Error>> {
    let (fid, root, ps) = b.begin_function(
        SymId(sym),
        &[pspec(1, f_arr()), pspec(2, f_arr())],
        false,
        sp(),
    )?;
    let (xs, ys) = (ps[0], ps[1]);
    let (_, lx) = b.emit_prim(root, PrimOp::ArrayLen, &[xs], f_int(), sp())?;
    let (_, ly) = b.emit_prim(root, PrimOp::ArrayLen, &[ys], f_int(), sp())?;
    let z = c_int(b, root, 0)?;
    let mk_get = |b: &mut ModuleBuilder, arr: ValueId| -> Result<ValueId, Box<dyn Error>> {
        let (eb, _) = b.create_region(RegionKind::ElseBody, &[])?;
        let (_, g) = b.emit_prim(eb, PrimOp::ArrayGet, &[arr, z], f_int(), sp())?;
        let res = if extra_body_op {
            let k1 = c_int(b, eb, 1)?;
            b.emit_prim(eb, PrimOp::Add, &[g, k1], f_int(), sp())?.1
        } else {
            g
        };
        b.set_region_results(eb, &[res])?;
        let (eh1, _) =
            b.create_region(RegionKind::ElseHandler, &[pspec(92, EdgeFact::unknown())])?;
        let hz1 = c_int(b, eh1, 0)?;
        b.set_region_results(eh1, &[hz1])?;
        let mut arms = vec![ElseArm {
            atom: SymId(91),
            handler: eh1,
        }];
        if two_arms {
            let (eh2, _) =
                b.create_region(RegionKind::ElseHandler, &[pspec(93, EdgeFact::unknown())])?;
            let hz2 = c_int(b, eh2, 1)?;
            b.set_region_results(eh2, &[hz2])?;
            arms.push(ElseArm {
                atom: SymId(92),
                handler: eh2,
            });
        }
        Ok(
            b.emit_else_handle(root, eb, &arms, None, &[], &[f_int()], sp())?
                .1[0],
        )
    };
    let a = mk_get(b, xs)?;
    let bv = mk_get(b, ys)?;
    let (_, s1) = b.emit_prim(root, PrimOp::Add, &[lx, ly], f_int(), sp())?;
    let (_, s2) = b.emit_prim(root, PrimOp::Add, &[a, bv], f_int(), sp())?;
    let (_, out) = b.emit_prim(root, PrimOp::Add, &[s1, s2], f_int(), sp())?;
    b.set_region_results(root, &[out])?;
    Ok(fid)
}

#[test]
fn local_else_parfold_and_const_discard_branches() -> TestRes {
    // 1. Local `ElseHandle(ParFold)` directly in caller hits `sites::is_else_parfold_use`!
    let int = Interner::new();
    let mut b = ModuleBuilder::new();
    let p = add_custom_range_producer(&mut b, 10, 0, false, false, false, false)?;
    let (_, mr, ps) = b.begin_function(SymId(20), &[pspec(1, f_int())], false, sp())?;
    let mid = call1(&mut b, mr, p, ps[0], f_arr())?;
    let fv = c_int(
        &mut b,
        mr,
        pf_flags(pf_op::ADD, pf_carrier::INT, true).encode(),
    )?;
    let (eb, _) = b.create_region(RegionKind::ElseBody, &[])?;
    let (_, pf) = b.emit_prim(eb, PrimOp::ParFold, &[mid, fv], f_int(), sp())?;
    b.set_region_results(eb, &[pf])?;
    let (eh, _) = b.create_region(RegionKind::ElseHandler, &[pspec(92, EdgeFact::unknown())])?;
    let hz = c_int(&mut b, eh, 0)?;
    b.set_region_results(eh, &[hz])?;
    let arm = ElseArm {
        atom: SymId(90),
        handler: eh,
    };
    let out = b
        .emit_else_handle(mr, eb, &[arm], None, &[], &[f_int()], sp())?
        .1[0];
    b.set_region_results(mr, &[out])?;
    let m = b.finish();
    let res = fuse_cross_function_collections(&m, &int, &CrossFnFuseConfig::release())?;
    validate_module(&res.module)?;
    assert!(res.stats.cross_fn_intermediate_arrays_eliminated >= 1);

    // 2. Constant-true and constant-false `Discard` predicates hit `hoist_parfold_emit` const-bool folds!
    for keep_const in [true, false] {
        let mut b2 = ModuleBuilder::new();
        let p2 = add_custom_range_producer(&mut b2, 10, 0, false, false, false, false)?;
        let (c2, cr, cps) = b2.begin_function(SymId(11), &[pspec(1, f_arr())], false, sp())?;
        let (fl, _) = b2.create_region(RegionKind::Lambda, &[pspec(2, f_int())])?;
        let (_, kb) = b2.emit_const(fl, ConstVal::Bool(keep_const), f_bool(), sp())?;
        b2.set_region_results(fl, &[kb])?;
        let (_, fl_v) = b2.emit_lambda(cr, fl, 1, 1, &[], EdgeFact::unknown(), sp())?;
        let (_, filt) = b2.emit_discard(
            cr,
            cps[0],
            fl_v,
            false,
            EmptyLevelPolicy::PreserveEmpty,
            None,
            f_map_int(),
            sp(),
        )?;
        let fv2 = c_int(
            &mut b2,
            cr,
            pf_flags(pf_op::ADD, pf_carrier::INT, false).encode(),
        )?;
        let (_, pf2) = b2.emit_prim(cr, PrimOp::ParFold, &[filt, fv2], f_int(), sp())?;
        b2.set_region_results(cr, &[pf2])?;
        let (_, mr2, mps) = b2.begin_function(SymId(20), &[pspec(1, f_int())], false, sp())?;
        let mid2 = call1(&mut b2, mr2, p2, mps[0], f_arr())?;
        let out2 = call1(&mut b2, mr2, c2, mid2, f_int())?;
        b2.set_region_results(mr2, &[out2])?;
        let m2 = b2.finish();
        let res2 = fuse_cross_function_collections(&m2, &int, &CrossFnFuseConfig::release())?;
        validate_module(&res2.module)?;
        assert!(res2.stats.cross_fn_intermediate_arrays_eliminated >= 1);
    }
    Ok(())
}

#[test]
fn parfold_chain_rejection_edges() -> TestRes {
    let int = Interner::new();
    // Covers: non-identity Reindex key fn, bare ParFold(MIN) without identity, 2-arm ElseHandle,
    // non-const ElseHandle handler, and mismatched Bool empty_const on Int ParFold(ADD).
    for mode in 0..5 {
        let mut b = ModuleBuilder::new();
        let p = add_custom_range_producer(&mut b, 10, 0, false, false, false, false)?;
        let (c, cr, cps) = b.begin_function(SymId(11), &[pspec(1, f_arr())], false, sp())?;
        let mut cur = cps[0];
        let out = match mode {
            0 => {
                // Non-identity key lambda `x -> x + 1` on Reindex.
                let (kl, kp) = b.create_region(RegionKind::Lambda, &[pspec(2, f_int())])?;
                let k1 = c_int(&mut b, kl, 1)?;
                let (_, kv) = b.emit_prim(kl, PrimOp::Add, &[kp[0], k1], f_int(), sp())?;
                b.set_region_results(kl, &[kv])?;
                let (_, kl_v) = b.emit_lambda(cr, kl, 1, 1, &[], EdgeFact::unknown(), sp())?;
                let (vl, vp) = b.create_region(RegionKind::Lambda, &[pspec(3, f_int())])?;
                b.set_region_results(vl, &[vp[0]])?;
                let (_, vl_v) = b.emit_lambda(cr, vl, 1, 1, &[], EdgeFact::unknown(), sp())?;
                cur = b
                    .emit_reindex(
                        cr,
                        cur,
                        kl_v,
                        Some(vl_v),
                        id_reindex_spec(),
                        f_map_int(),
                        sp(),
                    )?
                    .1;
                let fv = c_int(
                    &mut b,
                    cr,
                    pf_flags(pf_op::ADD, pf_carrier::INT, false).encode(),
                )?;
                b.emit_prim(cr, PrimOp::ParFold, &[cur, fv], f_int(), sp())?
                    .1
            }
            1 => {
                // Bare ParFold(MIN) has no monoid identity without ElseHandle.
                let fv = c_int(
                    &mut b,
                    cr,
                    pf_flags(pf_op::MIN, pf_carrier::INT, false).encode(),
                )?;
                b.emit_prim(cr, PrimOp::ParFold, &[cur, fv], f_int(), sp())?
                    .1
            }
            2 => {
                // 2-arm ElseHandle around ParFold.
                let fv = c_int(
                    &mut b,
                    cr,
                    pf_flags(pf_op::ADD, pf_carrier::INT, true).encode(),
                )?;
                let (eb, _) = b.create_region(RegionKind::ElseBody, &[])?;
                let (_, pf) = b.emit_prim(eb, PrimOp::ParFold, &[cur, fv], f_int(), sp())?;
                b.set_region_results(eb, &[pf])?;
                let (h1, _) =
                    b.create_region(RegionKind::ElseHandler, &[pspec(92, EdgeFact::unknown())])?;
                let z1 = c_int(&mut b, h1, 0)?;
                b.set_region_results(h1, &[z1])?;
                let (h2, _) =
                    b.create_region(RegionKind::ElseHandler, &[pspec(93, EdgeFact::unknown())])?;
                let z2 = c_int(&mut b, h2, 1)?;
                b.set_region_results(h2, &[z2])?;
                let arms = [
                    ElseArm {
                        atom: SymId(90),
                        handler: h1,
                    },
                    ElseArm {
                        atom: SymId(91),
                        handler: h2,
                    },
                ];
                b.emit_else_handle(cr, eb, &arms, None, &[], &[f_int()], sp())?
                    .1[0]
            }
            3 => {
                // ElseHandle whose handler returns a non-const value (param).
                let fv = c_int(
                    &mut b,
                    cr,
                    pf_flags(pf_op::ADD, pf_carrier::INT, true).encode(),
                )?;
                let (eb, _) = b.create_region(RegionKind::ElseBody, &[])?;
                let (_, pf) = b.emit_prim(eb, PrimOp::ParFold, &[cur, fv], f_int(), sp())?;
                b.set_region_results(eb, &[pf])?;
                let (h1, hp) = b.create_region(RegionKind::ElseHandler, &[pspec(92, f_int())])?;
                b.set_region_results(h1, &[hp[0]])?;
                let arm = ElseArm {
                    atom: SymId(90),
                    handler: h1,
                };
                b.emit_else_handle(cr, eb, &[arm], None, &[], &[f_int()], sp())?
                    .1[0]
            }
            _ => {
                // Mismatched Bool empty_const on Int ParFold(ADD).
                let fv = c_int(
                    &mut b,
                    cr,
                    pf_flags(pf_op::ADD, pf_carrier::INT, true).encode(),
                )?;
                let (eb, _) = b.create_region(RegionKind::ElseBody, &[])?;
                let (_, pf) = b.emit_prim(eb, PrimOp::ParFold, &[cur, fv], f_int(), sp())?;
                b.set_region_results(eb, &[pf])?;
                let (h1, _) =
                    b.create_region(RegionKind::ElseHandler, &[pspec(92, EdgeFact::unknown())])?;
                let (_, kb) = b.emit_const(h1, ConstVal::Bool(false), f_bool(), sp())?;
                b.set_region_results(h1, &[kb])?;
                let arm = ElseArm {
                    atom: SymId(90),
                    handler: h1,
                };
                b.emit_else_handle(cr, eb, &[arm], None, &[], &[f_int()], sp())?
                    .1[0]
            }
        };
        b.set_region_results(cr, &[out])?;
        let (_, mr, mps) = b.begin_function(SymId(20), &[pspec(1, f_int())], false, sp())?;
        let mid = call1(&mut b, mr, p, mps[0], f_arr())?;
        let r = call1(&mut b, mr, c, mid, f_int())?;
        b.set_region_results(mr, &[r])?;
        let m = b.finish();
        let res = fuse_cross_function_collections(&m, &int, &CrossFnFuseConfig::release())?;
        assert_eq!(
            res.stats.cross_fn_intermediate_arrays_eliminated, 0,
            "mode {mode}"
        );
    }
    Ok(())
}

#[test]
fn zip_deforest_nested_gamma_and_negative_guards() -> TestRes {
    let int = Interner::new();
    // 1. Nested Gamma + reused subexpr + outer capture in elem slice succeeds!
    let mut b = ModuleBuilder::new();
    let p_ok = add_custom_range_producer(&mut b, 10, 0, false, true, false, false)?;
    let reader = add_two_param_reader(&mut b, 20, false, false)?;
    // Second arg is a caller param (non-producer) -> exercises `pull_sibling_producers` skip!
    let (_, mr, ps) = b.begin_function(
        SymId(30),
        &[pspec(1, f_int()), pspec(2, f_arr())],
        false,
        sp(),
    )?;
    let a = call1(&mut b, mr, p_ok, ps[0], f_arr())?;
    let out = b
        .emit_apply(
            mr,
            ApplyTarget::Direct(reader),
            &[a, ps[1]],
            &[f_int()],
            sp(),
        )?
        .1[0];
    b.set_region_results(mr, &[out])?;
    let m = b.finish();
    let res = fuse_cross_function_collections(&m, &int, &CrossFnFuseConfig::release())?;
    validate_module(&res.module)?;
    assert_eq!(res.stats.cross_fn_intermediate_arrays_eliminated, 1);

    // 2. Negative guards on `hoist_zip`: bad_guard, start_iv=1, depend_on_extra_iv, bad_cont,
    //    2-arm ElseHandle, extra body op in ElseHandle, and cryptosafe sibling producer.
    let neg_configs = [
        (1, false, false, false, false, false),
        (0, true, false, false, false, false),
        (0, false, true, false, false, false),
        (0, false, false, true, false, false),
        (0, false, false, false, true, false),
        (0, false, false, false, false, true),
    ];
    for (idx, (start_iv, bad_g, dep_extra, bad_c, two_a, extra_op)) in
        neg_configs.into_iter().enumerate()
    {
        let mut bn = ModuleBuilder::new();
        let pn = add_custom_range_producer(&mut bn, 10, start_iv, bad_g, false, dep_extra, bad_c)?;
        let rn = add_two_param_reader(&mut bn, 20, two_a, extra_op)?;
        let (_, mrn, psn) = bn.begin_function(
            SymId(30),
            &[pspec(1, f_int()), pspec(2, f_arr())],
            false,
            sp(),
        )?;
        let an = call1(&mut bn, mrn, pn, psn[0], f_arr())?;
        let outn = bn
            .emit_apply(
                mrn,
                ApplyTarget::Direct(rn),
                &[an, psn[1]],
                &[f_int()],
                sp(),
            )?
            .1[0];
        bn.set_region_results(mrn, &[outn])?;
        let mn = bn.finish();
        let resn = fuse_cross_function_collections(&mn, &int, &CrossFnFuseConfig::release())?;
        assert_eq!(
            resn.stats.cross_fn_intermediate_arrays_eliminated, 0,
            "neg {idx}"
        );
    }

    // 3. Sibling producer with `@cryptosafe` is skipped in `pull_sibling_producers`.
    let mut bc = ModuleBuilder::new();
    let pa = add_custom_range_producer(&mut bc, 10, 0, false, false, false, false)?;
    let (pb_crypto, pbr, pbps) = bc.begin_function(SymId(11), &[pspec(1, f_int())], true, sp())?;
    let (_, emp) = bc.emit_prim(pbr, PrimOp::ArrayMake, &[], f_arr(), sp())?;
    let (_, pushed) = bc.emit_prim(pbr, PrimOp::ArrayPush, &[emp, pbps[0]], f_arr(), sp())?;
    bc.set_region_results(pbr, &[pushed])?;
    let rc = add_two_param_reader(&mut bc, 20, false, false)?;
    let (_, mrc, psc) = bc.begin_function(SymId(30), &[pspec(1, f_int())], false, sp())?;
    let ac = call1(&mut bc, mrc, pa, psc[0], f_arr())?;
    let bc_val = call1(&mut bc, mrc, pb_crypto, psc[0], f_arr())?;
    let outc = bc
        .emit_apply(
            mrc,
            ApplyTarget::Direct(rc),
            &[ac, bc_val],
            &[f_int()],
            sp(),
        )?
        .1[0];
    bc.set_region_results(mrc, &[outc])?;
    let mc = bc.finish();
    let resc = fuse_cross_function_collections(&mc, &int, &CrossFnFuseConfig::release())?;
    validate_module(&resc.module)?;
    assert_eq!(resc.stats.cross_fn_intermediate_arrays_eliminated, 1);
    Ok(())
}
