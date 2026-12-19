//! Extended unit tests for nested inner-`Theta` producers (RLE decode),
//! collection-threaded `Gamma` producers, commutative/short-circuit consumer
//! continuations, and per-function `@cryptosafe` isolation in `rec_fuse`.

#![forbid(unsafe_code)]

use std::error::Error;
use std::slice::from_ref as sr;

use zed_intern::Interner;
use zed_num::Int;
use zed_span::Span;
use zed_verify::verify_sm_fuse_cert;
use zed_zir::{
    ConstVal, EdgeFact, ModuleBuilder, NodeKind, ParamSpec, PrimOp, RegionKind, ValueId, ZirModule,
    ZirType, validate_module,
};

use super::*;

type TestRes = Result<(), Box<dyn Error>>;

fn count_arr_ops(m: &ZirModule) -> usize {
    m.nodes
        .values()
        .filter(|n| {
            matches!(
                n.kind,
                NodeKind::Prim(
                    PrimOp::ArrayMake | PrimOp::ArrayPush | PrimOp::ArrayGet | PrimOp::ArrayLen
                )
            )
        })
        .count()
}

/// Appends a consumer loop with configurable continuation/guard forms.
#[expect(
    clippy::too_many_arguments,
    reason = "test builder parameterizes guard and continuation op forms"
)]
fn append_consumer(
    b: &mut ModuleBuilder,
    root: zed_zir::RegionId,
    mid: ValueId,
    zero: ValueId,
    one: ValueId,
    limit: ValueId,
    guard_kind: u8,
    cont_kind: u8,
) -> Result<ValueId, Box<dyn Error>> {
    let sp = Span::synthetic();
    let i_f = EdgeFact::typed(ZirType::Int);
    let b_f = EdgeFact::typed(ZirType::Bool);
    let (_, len) = b.emit_prim(root, PrimOp::ArrayLen, &[mid], i_f.clone(), sp)?;
    let (c_body, cp) = b.create_region(
        RegionKind::ThetaBody,
        &[
            ParamSpec::typed(None, ZirType::Int),
            ParamSpec::typed(None, ZirType::Int),
        ],
    )?;
    let (cj, csum) = (cp[0], cp[1]);
    let (_, item) = b.emit_prim(c_body, PrimOp::ArrayGet, &[mid, cj], i_f.clone(), sp)?;
    let (_, nsum) = b.emit_prim(c_body, PrimOp::Add, &[csum, item], i_f.clone(), sp)?;
    let (_, nj) = b.emit_prim(c_body, PrimOp::Add, &[cj, one], i_f.clone(), sp)?;
    let ccont = match cont_kind {
        // 0: Gt(len, nj)
        0 => {
            b.emit_prim(c_body, PrimOp::Gt, &[len, nj], b_f.clone(), sp)?
                .1
        }
        // 1: Ne(nj, len)
        1 => {
            b.emit_prim(c_body, PrimOp::Ne, &[nj, len], b_f.clone(), sp)?
                .1
        }
        // 2: Ne(len, nj)
        2 => {
            b.emit_prim(c_body, PrimOp::Ne, &[len, nj], b_f.clone(), sp)?
                .1
        }
        // 3: short-circuit Gamma(alive, [false, Lt(nj, len)])
        _ => {
            let (_, alive) = b.emit_prim(c_body, PrimOp::Lt, &[nsum, limit], b_f.clone(), sp)?;
            let (b0, _) = b.create_region(
                RegionKind::GammaBranch,
                &[ParamSpec::typed(None, ZirType::Int)],
            )?;
            let (_, fls) = b.emit_const(b0, ConstVal::Bool(false), b_f.clone(), sp)?;
            b.set_region_results(b0, &[fls])?;
            let (b1, b1p) = b.create_region(
                RegionKind::GammaBranch,
                &[ParamSpec::typed(None, ZirType::Int)],
            )?;
            let (_, lt) = b.emit_prim(b1, PrimOp::Lt, &[b1p[0], len], b_f.clone(), sp)?;
            b.set_region_results(b1, &[lt])?;
            b.emit_gamma(c_body, alive, &[nj], &[b0, b1], sr(&b_f), sp)?
                .1[0]
        }
    };
    b.set_region_results(c_body, &[ccont, nj, nsum])?;
    if guard_kind == 0 {
        let (_, couts) = b.emit_theta(root, c_body, &[zero, zero], &[i_f.clone(), i_f], sp)?;
        return Ok(couts[1]);
    }
    let guard_pred = match guard_kind {
        1..=3 => {
            let (op, a, c) = match guard_kind {
                1 => (PrimOp::Ne, len, zero),
                2 => (PrimOp::Ge, len, one),
                _ => (PrimOp::Le, one, len),
            };
            let (_, g) = b.emit_prim(root, op, &[a, c], b_f.clone(), sp)?;
            let (_, ia) = b.emit_prim(root, PrimOp::Lt, &[zero, limit], b_f.clone(), sp)?;
            b.emit_prim(root, PrimOp::And, &[g, ia], b_f.clone(), sp)?.1
        }
        // 4: Gamma(init_alive, [false, Gt(len, 0)])
        _ => {
            let (_, init_alive) = b.emit_prim(root, PrimOp::Lt, &[zero, limit], b_f.clone(), sp)?;
            let (gb0, _) = b.create_region(
                RegionKind::GammaBranch,
                &[ParamSpec::typed(None, ZirType::Int)],
            )?;
            let (_, fls) = b.emit_const(gb0, ConstVal::Bool(false), b_f.clone(), sp)?;
            b.set_region_results(gb0, &[fls])?;
            let (gb1, gb1p) = b.create_region(
                RegionKind::GammaBranch,
                &[ParamSpec::typed(None, ZirType::Int)],
            )?;
            let (_, gt0) = b.emit_prim(gb1, PrimOp::Gt, &[gb1p[0], zero], b_f.clone(), sp)?;
            b.set_region_results(gb1, &[gt0])?;
            b.emit_gamma(root, init_alive, &[len], &[gb0, gb1], sr(&b_f), sp)?
                .1[0]
        }
    };
    let (z_br, _) = b.create_region(RegionKind::GammaBranch, &[])?;
    b.set_region_results(z_br, &[zero, zero])?;
    let (r_br, _) = b.create_region(RegionKind::GammaBranch, &[])?;
    let (_, couts) = b.emit_theta(r_br, c_body, &[zero, zero], &[i_f.clone(), i_f.clone()], sp)?;
    b.set_region_results(r_br, &couts)?;
    let (_, gouts) = b.emit_gamma(
        root,
        guard_pred,
        &[],
        &[z_br, r_br],
        &[i_f.clone(), i_f],
        sp,
    )?;
    Ok(gouts[1])
}

/// Builds a producer with a nested inner `Theta` (RLE-decode burst emitter).
fn build_rle_inner_theta_pipeline(
    interner: &mut Interner,
    fallible_prod: bool,
    early_exit: bool,
) -> Result<ZirModule, Box<dyn Error>> {
    let sp = Span::synthetic();
    let i_f = EdgeFact::typed(ZirType::Int);
    let b_f = EdgeFact::typed(ZirType::Bool);
    let arr_ty = ZirType::Array(Box::new(ZirType::Int));
    let a_f = EdgeFact::typed(arr_ty.clone());
    let mut b = ModuleBuilder::new();
    let (root, rp) = b.create_region(
        RegionKind::Function,
        &[ParamSpec::typed(None, ZirType::Int)],
    )?;
    let n = rp[0];
    b.add_function(interner.intern("rle_pipe"), root, true, sp)?;
    let (_, zero) = b.emit_const(root, ConstVal::Int(Int::zero()), i_f.clone(), sp)?;
    let (_, one) = b.emit_const(root, ConstVal::Int(Int::one()), i_f.clone(), sp)?;
    let (_, three) = b.emit_const(root, ConstVal::Int(Int::from(3)), i_f.clone(), sp)?;
    let (_, limit) = b.emit_const(root, ConstVal::Int(Int::from(50)), i_f.clone(), sp)?;
    let (_, empty) = b.emit_prim(root, PrimOp::ArrayMake, &[], a_f.clone(), sp)?;

    let (p_body, pp) = b.create_region(
        RegionKind::ThetaBody,
        &[
            ParamSpec::typed(None, ZirType::Int),
            ParamSpec::typed(None, arr_ty.clone()),
        ],
    )?;
    let (pi, parr) = (pp[0], pp[1]);
    if fallible_prod {
        let _ = b.emit_prim(p_body, PrimOp::Div, &[pi, one], i_f.clone(), sp)?;
    }
    // Inner RLE burst Theta: repeat k = 0..3 pushing pi into inner_arr.
    let (in_body, ip) = b.create_region(
        RegionKind::ThetaBody,
        &[
            ParamSpec::typed(None, ZirType::Int),
            ParamSpec::typed(None, arr_ty.clone()),
        ],
    )?;
    let (ik, iarr) = (ip[0], ip[1]);
    let (_, iarr2) = b.emit_prim(in_body, PrimOp::ArrayPush, &[iarr, pi], a_f.clone(), sp)?;
    let (_, ik2) = b.emit_prim(in_body, PrimOp::Add, &[ik, one], i_f.clone(), sp)?;
    let (_, icont) = b.emit_prim(in_body, PrimOp::Lt, &[ik2, three], b_f.clone(), sp)?;
    b.set_region_results(in_body, &[icont, ik2, iarr2])?;
    let (_, in_outs) = b.emit_theta(
        p_body,
        in_body,
        &[zero, parr],
        &[i_f.clone(), a_f.clone()],
        sp,
    )?;
    let (_, pi2) = b.emit_prim(p_body, PrimOp::Add, &[pi, one], i_f.clone(), sp)?;
    let (_, pcont) = b.emit_prim(p_body, PrimOp::Lt, &[pi2, n], b_f.clone(), sp)?;
    b.set_region_results(p_body, &[pcont, pi2, in_outs[1]])?;
    let (_, pouts) = b.emit_theta(root, p_body, &[zero, empty], &[i_f.clone(), a_f], sp)?;

    let (gk, ck) = if early_exit { (4, 3) } else { (0, 0) };
    let res = append_consumer(&mut b, root, pouts[1], zero, one, limit, gk, ck)?;
    b.set_region_results(root, &[res])?;
    Ok(b.finish())
}

#[test]
fn nested_inner_theta_rle_fuses_with_and_without_short_circuit() -> TestRes {
    for (fallible, early_exit, expect_sc) in [
        (false, false, false),
        (false, true, true),
        (true, true, false),
    ] {
        let mut interner = Interner::new();
        let mut m = build_rle_inner_theta_pipeline(&mut interner, fallible, early_exit)?;
        let pre = m.clone();
        assert!(count_arr_ops(&pre) > 0);
        let res = fuse_state_machines(&mut m, &interner, &SmFuseConfig::release());
        assert_eq!(res.stats.intra_proc_fusions, 1);
        assert_eq!(res.stats.early_exit_short_circuits, usize::from(expect_sc));
        assert_eq!(count_arr_ops(&m), 0);
        validate_module(&m)?;
        verify_sm_fuse_cert(&pre, &m, &res.certs[0], &interner)?;
    }
    Ok(())
}

#[test]
fn gamma_threaded_coll_param_producer_and_guard_forms_fuse() -> TestRes {
    for (gk, ck) in [(1, 3), (2, 3), (3, 3), (4, 3), (0, 0), (0, 1), (0, 2)] {
        let mut interner = Interner::new();
        let sp = Span::synthetic();
        let i_f = EdgeFact::typed(ZirType::Int);
        let b_f = EdgeFact::typed(ZirType::Bool);
        let arr_ty = ZirType::Array(Box::new(ZirType::Int));
        let a_f = EdgeFact::typed(arr_ty.clone());
        let mut b = ModuleBuilder::new();
        let (root, rp) = b.create_region(
            RegionKind::Function,
            &[ParamSpec::typed(None, ZirType::Int)],
        )?;
        let n = rp[0];
        b.add_function(interner.intern("gamma_param_pipe"), root, true, sp)?;
        let (_, zero) = b.emit_const(root, ConstVal::Int(Int::zero()), i_f.clone(), sp)?;
        let (_, one) = b.emit_const(root, ConstVal::Int(Int::one()), i_f.clone(), sp)?;
        let (_, limit) = b.emit_const(root, ConstVal::Int(Int::from(50)), i_f.clone(), sp)?;
        let (_, empty) = b.emit_prim(root, PrimOp::ArrayMake, &[], a_f.clone(), sp)?;

        let (p_body, pp) = b.create_region(
            RegionKind::ThetaBody,
            &[
                ParamSpec::typed(None, ZirType::Int),
                ParamSpec::typed(None, arr_ty.clone()),
            ],
        )?;
        let (pi, parr) = (pp[0], pp[1]);
        let (_, pred) = b.emit_prim(p_body, PrimOp::Lt, &[pi, limit], b_f.clone(), sp)?;
        // Explicit Gamma-threaded coll parameter (forwarded in ins[1..]).
        let (g0, g0p) = b.create_region(
            RegionKind::GammaBranch,
            &[
                ParamSpec::typed(None, arr_ty.clone()),
                ParamSpec::typed(None, ZirType::Int),
            ],
        )?;
        b.set_region_results(g0, &[g0p[0], g0p[1]])?;
        let (g1, g1p) = b.create_region(
            RegionKind::GammaBranch,
            &[
                ParamSpec::typed(None, arr_ty.clone()),
                ParamSpec::typed(None, ZirType::Int),
            ],
        )?;
        let (_, p1) = b.emit_prim(g1, PrimOp::ArrayPush, &[g1p[0], g1p[1]], a_f.clone(), sp)?;
        let (_, p2) = b.emit_prim(g1, PrimOp::ArrayPush, &[p1, one], a_f.clone(), sp)?;
        b.set_region_results(g1, &[p2, g1p[1]])?;
        let (_, gouts) = b.emit_gamma(
            p_body,
            pred,
            &[parr, pi],
            &[g0, g1],
            &[a_f.clone(), i_f.clone()],
            sp,
        )?;
        let (_, pi2) = b.emit_prim(p_body, PrimOp::Add, &[gouts[1], one], i_f.clone(), sp)?;
        let (_, pcont) = b.emit_prim(p_body, PrimOp::Lt, &[pi2, n], b_f.clone(), sp)?;
        b.set_region_results(p_body, &[pcont, pi2, gouts[0]])?;
        let (_, pouts) = b.emit_theta(root, p_body, &[zero, empty], &[i_f.clone(), a_f], sp)?;

        let res = append_consumer(&mut b, root, pouts[1], zero, one, limit, gk, ck)?;
        b.set_region_results(root, &[res])?;
        let mut m = b.finish();
        let pre = m.clone();
        let out = fuse_state_machines(&mut m, &interner, &SmFuseConfig::release());
        assert_eq!(out.stats.intra_proc_fusions, 1, "gk={gk} ck={ck}");
        assert_eq!(count_arr_ops(&m), 0, "gk={gk} ck={ck}");
        validate_module(&m)?;
        verify_sm_fuse_cert(&pre, &m, &out.certs[0], &interner)?;
    }
    Ok(())
}

#[test]
fn inner_theta_negative_controls_fail_closed() -> TestRes {
    let sp = Span::synthetic();
    let i_f = EdgeFact::typed(ZirType::Int);
    let b_f = EdgeFact::typed(ZirType::Bool);
    let arr_ty = ZirType::Array(Box::new(ZirType::Int));
    let a_f = EdgeFact::typed(arr_ty.clone());

    // Modes: 0=free outer capture, 1=two coll slots, 2=bad inner op, 3=non-coll slot result,
    // 4=coll duplicated into extra slot. All must fail closed (0 fusions).
    for mode in 0u8..=4 {
        let mut interner = Interner::new();
        let mut b = ModuleBuilder::new();
        let (root, rp) = b.create_region(
            RegionKind::Function,
            &[ParamSpec::typed(None, ZirType::Int)],
        )?;
        let n = rp[0];
        b.add_function(interner.intern("bad_inner"), root, true, sp)?;
        let (_, zero) = b.emit_const(root, ConstVal::Int(Int::zero()), i_f.clone(), sp)?;
        let (_, one) = b.emit_const(root, ConstVal::Int(Int::one()), i_f.clone(), sp)?;
        let (_, limit) = b.emit_const(root, ConstVal::Int(Int::from(10)), i_f.clone(), sp)?;
        let (_, empty) = b.emit_prim(root, PrimOp::ArrayMake, &[], a_f.clone(), sp)?;
        let (p_body, pp) = b.create_region(
            RegionKind::ThetaBody,
            &[
                ParamSpec::typed(None, ZirType::Int),
                ParamSpec::typed(None, arr_ty.clone()),
            ],
        )?;
        let (pi, parr) = (pp[0], pp[1]);
        let mut in_params = vec![
            ParamSpec::typed(None, ZirType::Int),
            ParamSpec::typed(None, arr_ty.clone()),
        ];
        if mode == 1 || mode == 4 {
            in_params.push(ParamSpec::typed(None, arr_ty.clone()));
        }
        let (in_body, ip) = b.create_region(RegionKind::ThetaBody, &in_params)?;
        let (_, ik2) = b.emit_prim(in_body, PrimOp::Add, &[ip[0], one], i_f.clone(), sp)?;
        let (_, icont) = b.emit_prim(in_body, PrimOp::Lt, &[ik2, one], b_f.clone(), sp)?;
        let arr_res = match mode {
            0 => {
                b.emit_prim(in_body, PrimOp::ArrayPush, &[parr, pi], a_f.clone(), sp)?
                    .1
            }
            2 => {
                let _ = b.emit_prim(in_body, PrimOp::ArrayLen, &[ip[1]], i_f.clone(), sp)?;
                ip[1]
            }
            3 => empty,
            _ => {
                b.emit_prim(in_body, PrimOp::ArrayPush, &[ip[1], pi], a_f.clone(), sp)?
                    .1
            }
        };
        let (in_res, in_ins, in_of) = if mode == 1 || mode == 4 {
            let extra_in = if mode == 1 { parr } else { empty };
            let extra_out = if mode == 4 { arr_res } else { ip[2] };
            (
                vec![icont, ik2, arr_res, extra_out],
                vec![zero, parr, extra_in],
                vec![i_f.clone(), a_f.clone(), a_f.clone()],
            )
        } else {
            (
                vec![icont, ik2, arr_res],
                vec![zero, parr],
                vec![i_f.clone(), a_f.clone()],
            )
        };
        b.set_region_results(in_body, &in_res)?;
        let (_, in_outs) = b.emit_theta(p_body, in_body, &in_ins, &in_of, sp)?;
        let (_, pi2) = b.emit_prim(p_body, PrimOp::Add, &[pi, one], i_f.clone(), sp)?;
        let (_, pcont) = b.emit_prim(p_body, PrimOp::Lt, &[pi2, n], b_f.clone(), sp)?;
        b.set_region_results(p_body, &[pcont, pi2, in_outs[1]])?;
        let (_, pouts) = b.emit_theta(
            root,
            p_body,
            &[zero, empty],
            &[i_f.clone(), a_f.clone()],
            sp,
        )?;
        let res = append_consumer(&mut b, root, pouts[1], zero, one, limit, 0, 0)?;
        b.set_region_results(root, &[res])?;
        let mut m = b.finish();
        let out = fuse_state_machines(&mut m, &interner, &SmFuseConfig::release());
        assert_eq!(out.stats.total_fusions(), 0, "mode={mode}");
    }
    Ok(())
}

#[test]
fn rec_fuse_per_func_cryptosafe_isolates_only_marked_funcs() -> TestRes {
    use crate::rec_fuse::{RecFuseConfig, optimize_rec_fuse};

    let sp = Span::synthetic();
    let i_f = EdgeFact::typed(ZirType::Int);
    let b_f = EdgeFact::typed(ZirType::Bool);
    let arr_ty = ZirType::Array(Box::new(ZirType::Int));
    let a_f = EdgeFact::typed(arr_ty.clone());
    let mut interner = Interner::new();
    let mut b = ModuleBuilder::new();

    // Helper: build a canonical ThetaStreamToFold function.
    let mut add_stream_fn = |name: &str| -> Result<zed_zir::FuncId, Box<dyn Error>> {
        let (root, rp) = b.create_region(
            RegionKind::Function,
            &[ParamSpec::typed(None, ZirType::Int)],
        )?;
        let n = rp[0];
        let fid = b.add_function(interner.intern(name), root, true, sp)?;
        let (_, zero) = b.emit_const(root, ConstVal::Int(Int::zero()), i_f.clone(), sp)?;
        let (_, one) = b.emit_const(root, ConstVal::Int(Int::one()), i_f.clone(), sp)?;
        let (_, empty) = b.emit_prim(root, PrimOp::ArrayMake, &[], a_f.clone(), sp)?;
        let (pb, pp) = b.create_region(
            RegionKind::ThetaBody,
            &[
                ParamSpec::typed(None, ZirType::Int),
                ParamSpec::typed(None, arr_ty.clone()),
            ],
        )?;
        let (_, pushed) = b.emit_prim(pb, PrimOp::ArrayPush, &[pp[1], pp[0]], a_f.clone(), sp)?;
        let (_, ni) = b.emit_prim(pb, PrimOp::Add, &[pp[0], one], i_f.clone(), sp)?;
        let (_, pcont) = b.emit_prim(pb, PrimOp::Lt, &[ni, n], b_f.clone(), sp)?;
        b.set_region_results(pb, &[pcont, ni, pushed])?;
        let (_, pouts) = b.emit_theta(root, pb, &[zero, empty], &[i_f.clone(), a_f.clone()], sp)?;
        let (_, len) = b.emit_prim(root, PrimOp::ArrayLen, &[pouts[1]], i_f.clone(), sp)?;
        let (_, gt0) = b.emit_prim(root, PrimOp::Gt, &[len, zero], b_f.clone(), sp)?;
        let (br0, bp0) = b.create_region(
            RegionKind::GammaBranch,
            &[
                ParamSpec::typed(None, arr_ty.clone()),
                ParamSpec::typed(None, ZirType::Int),
                ParamSpec::typed(None, ZirType::Int),
            ],
        )?;
        b.set_region_results(br0, &[bp0[2]])?;
        let (br1, bp1) = b.create_region(
            RegionKind::GammaBranch,
            &[
                ParamSpec::typed(None, arr_ty.clone()),
                ParamSpec::typed(None, ZirType::Int),
                ParamSpec::typed(None, ZirType::Int),
            ],
        )?;
        let (_, c0) = b.emit_const(br1, ConstVal::Int(Int::zero()), i_f.clone(), sp)?;
        let (cb, cp) = b.create_region(
            RegionKind::ThetaBody,
            &[
                ParamSpec::typed(None, ZirType::Int),
                ParamSpec::typed(None, ZirType::Int),
            ],
        )?;
        let (_, c1) = b.emit_const(cb, ConstVal::Int(Int::one()), i_f.clone(), sp)?;
        let (_, el) = b.emit_prim(cb, PrimOp::ArrayGet, &[bp1[0], cp[0]], i_f.clone(), sp)?;
        let (_, nacc) = b.emit_prim(cb, PrimOp::Add, &[cp[1], el], i_f.clone(), sp)?;
        let (_, nj) = b.emit_prim(cb, PrimOp::Add, &[cp[0], c1], i_f.clone(), sp)?;
        let (_, cc) = b.emit_prim(cb, PrimOp::Lt, &[nj, bp1[1]], b_f.clone(), sp)?;
        b.set_region_results(cb, &[cc, nj, nacc])?;
        let (_, couts) = b.emit_theta(br1, cb, &[c0, bp1[2]], &[i_f.clone(), i_f.clone()], sp)?;
        b.set_region_results(br1, &[couts[1]])?;
        let (_, gouts) =
            b.emit_gamma(root, gt0, &[pouts[1], len, zero], &[br0, br1], sr(&i_f), sp)?;
        b.set_region_results(root, &[gouts[0]])?;
        Ok(fid)
    };

    let crypto_fid = add_stream_fn("secret_stream")?;
    let _plain_fid = add_stream_fn("plain_stream")?;
    let mut m = b.finish();
    m.cryptosafe_funcs.push(crypto_fid);

    let res = optimize_rec_fuse(&m, &interner, &RecFuseConfig::release())?;
    assert_eq!(res.stats.container_stage_fusions, 1);
    assert_eq!(res.stats.steps_applied, 1);
    Ok(())
}
