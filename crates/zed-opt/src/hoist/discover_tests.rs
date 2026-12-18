//! Unit tests for `discover_theta_invariant_plan` and `hoist_theta_invariants`.

#![forbid(unsafe_code)]
use zed_intern::Interner;
use zed_num::Int;
use zed_span::Span;
use zed_verify::{Grade, verify_hoist_cert};
use zed_zir::{ConstVal, EdgeFact, ModuleBuilder, ParamSpec, PortOp};

use super::*;
use crate::hoist::build_hoist_cert;

#[test]
fn discover_hoists_chains_lengths_offsets_projections_and_respects_barriers() {
    let mut interner = Interner::new();
    let sp = Span::synthetic();
    let s_stride = interner.intern("stride");
    let s_missing = interner.intern("missing");
    let s_port = interner.intern("io");
    let fi = EdgeFact::typed(ZirType::Int);
    let fb = EdgeFact::typed(ZirType::Bool);
    let fa = EdgeFact::typed(ZirType::Array(Box::new(ZirType::Int)));
    let fbs = EdgeFact::typed(ZirType::Bytes);
    let frec = EdgeFact::typed(ZirType::Record(vec![(s_stride, ZirType::Int)]));
    let ftup = EdgeFact::typed(ZirType::Tuple(vec![ZirType::Int, ZirType::Int]));
    let fstate = EdgeFact::typed(ZirType::State(s_port));

    let mut b = ModuleBuilder::new();
    let (fid, r_fn, fp) = b
        .begin_function(
            interner.intern("kernel"),
            &[
                ParamSpec::typed(None, ZirType::Int),
                ParamSpec::typed(None, ZirType::Array(Box::new(ZirType::Int))),
                ParamSpec::typed(None, ZirType::Bytes),
                ParamSpec::typed(None, ZirType::Record(vec![(s_stride, ZirType::Int)])),
                ParamSpec::typed(None, ZirType::Tuple(vec![ZirType::Int, ZirType::Int])),
            ],
            true,
            sp,
        )
        .expect("fn");
    b.set_entry(fid);
    let (_, c0_fn) = b
        .emit_const(r_fn, ConstVal::Int(Int::from(0)), fi.clone(), sp)
        .expect("c0");

    // Outer theta: [r, acc, arr, bs, rec, tup]
    let (r_out, op) = b
        .create_region(
            RegionKind::ThetaBody,
            &[
                ParamSpec::typed(None, ZirType::Int),
                ParamSpec::typed(None, ZirType::Int),
                ParamSpec::typed(None, ZirType::Array(Box::new(ZirType::Int))),
                ParamSpec::typed(None, ZirType::Bytes),
                ParamSpec::typed(None, ZirType::Record(vec![(s_stride, ZirType::Int)])),
                ParamSpec::typed(None, ZirType::Tuple(vec![ZirType::Int, ZirType::Int])),
            ],
        )
        .expect("r_out");
    let (n_c_out, v_c_out) = b
        .emit_const(r_out, ConstVal::Int(Int::from(3)), fi.clone(), sp)
        .expect("c3");
    let (_, v_c1_out) = b
        .emit_const(r_out, ConstVal::Int(Int::from(1)), fi.clone(), sp)
        .expect("c1");
    let (_, v_c0_out) = b
        .emit_const(r_out, ConstVal::Int(Int::from(0)), fi.clone(), sp)
        .expect("c0");
    // Inner theta: [c, inner_acc, r_inv, arr, bs, rec, tup, c_out_inv]
    let (r_in, ip) = b
        .create_region(
            RegionKind::ThetaBody,
            &[
                ParamSpec::typed(None, ZirType::Int),
                ParamSpec::typed(None, ZirType::Int),
                ParamSpec::typed(None, ZirType::Int),
                ParamSpec::typed(None, ZirType::Array(Box::new(ZirType::Int))),
                ParamSpec::typed(None, ZirType::Bytes),
                ParamSpec::typed(None, ZirType::Record(vec![(s_stride, ZirType::Int)])),
                ParamSpec::typed(None, ZirType::Tuple(vec![ZirType::Int, ZirType::Int])),
                ParamSpec::typed(None, ZirType::Int),
            ],
        )
        .expect("r_in");
    let (n_c7, v_c7) = b
        .emit_const(r_in, ConstVal::Int(Int::from(7)), fi.clone(), sp)
        .expect("c7");
    let (_, v_c1_in) = b
        .emit_const(r_in, ConstVal::Int(Int::from(1)), fi.clone(), sp)
        .expect("c1");
    let (_, v_c0_in) = b
        .emit_const(r_in, ConstVal::Int(Int::from(0)), fi.clone(), sp)
        .expect("c0");
    let (n_alen, v_alen) = b
        .emit_prim(r_in, PrimOp::ArrayLen, &[ip[3]], fi.clone(), sp)
        .expect("al");
    let (n_blen, v_blen) = b
        .emit_prim(r_in, PrimOp::BytesLen, &[ip[4]], fi.clone(), sp)
        .expect("bl");
    let (n_rget, v_rget) = b
        .emit_prim(r_in, PrimOp::RecordGet(s_stride), &[ip[5]], fi.clone(), sp)
        .expect("rg");
    let (n_tget, v_tget) = b
        .emit_prim(r_in, PrimOp::TupleGet(1), &[ip[6]], fi.clone(), sp)
        .expect("tg");
    // Fallible barriers that MUST stay inside inner loop when 0-trip unproven:
    let (n_oob_tg, v_oob_tg) = b
        .emit_prim(r_in, PrimOp::TupleGet(9), &[ip[6]], fi.clone(), sp)
        .expect("oob");
    let (n_miss_rg, v_miss_rg) = b
        .emit_prim(r_in, PrimOp::RecordGet(s_missing), &[ip[5]], fi.clone(), sp)
        .expect("mrg");
    let (n_div, v_div) = b
        .emit_prim(r_in, PrimOp::Div, &[v_rget, v_c7], fi.clone(), sp)
        .expect("div");
    // Pure chain: depth-0 base + depth-1 row offset
    let (_, v_s0) = b
        .emit_prim(r_in, PrimOp::Add, &[v_alen, v_blen], fi.clone(), sp)
        .expect("s0");
    let (_, v_s1) = b
        .emit_prim(r_in, PrimOp::Mul, &[v_rget, v_tget], fi.clone(), sp)
        .expect("s1");
    let (_, v_s2) = b
        .emit_prim(r_in, PrimOp::Add, &[v_s0, v_s1], fi.clone(), sp)
        .expect("s2");
    let (_, v_s3) = b
        .emit_prim(r_in, PrimOp::Add, &[v_s2, ip[7]], fi.clone(), sp)
        .expect("s3");
    let (n_row, v_row) = b
        .emit_prim(r_in, PrimOp::Mul, &[ip[2], v_s3], fi.clone(), sp)
        .expect("row");
    let (_, v_sum0) = b
        .emit_prim(r_in, PrimOp::Add, &[v_row, v_c7], fi.clone(), sp)
        .expect("sum0");
    let (_, v_sum1) = b
        .emit_prim(r_in, PrimOp::Add, &[v_sum0, v_oob_tg], fi.clone(), sp)
        .expect("sum1");
    let (_, v_sum2) = b
        .emit_prim(r_in, PrimOp::Add, &[v_sum1, v_miss_rg], fi.clone(), sp)
        .expect("sum2");
    let (_, v_sum3) = b
        .emit_prim(r_in, PrimOp::Add, &[v_sum2, v_div], fi.clone(), sp)
        .expect("sum3");
    let (_, v_acc_in) = b
        .emit_prim(r_in, PrimOp::Add, &[ip[1], v_sum3], fi.clone(), sp)
        .expect("ai");
    let (_, v_c_next) = b
        .emit_prim(r_in, PrimOp::Sub, &[ip[0], v_c1_in], fi.clone(), sp)
        .expect("cn");
    let (_, v_cont_in) = b
        .emit_prim(r_in, PrimOp::Gt, &[v_c_next, v_c0_in], fb.clone(), sp)
        .expect("ci");
    b.set_region_results(
        r_in,
        &[
            v_cont_in, v_c_next, v_acc_in, ip[2], ip[3], ip[4], ip[5], ip[6], ip[7],
        ],
    )
    .expect("in res");
    let (_, in_outs) = b
        .emit_theta(
            r_out,
            r_in,
            &[op[0], op[1], op[0], op[2], op[3], op[4], op[5], v_c_out],
            &[
                fi.clone(),
                fi.clone(),
                fi.clone(),
                fa.clone(),
                fbs.clone(),
                frec.clone(),
                ftup.clone(),
                fi.clone(),
            ],
            sp,
        )
        .expect("th_in");
    let (_, v_r_next) = b
        .emit_prim(r_out, PrimOp::Sub, &[op[0], v_c1_out], fi.clone(), sp)
        .expect("rn");
    let (_, v_cont_out) = b
        .emit_prim(r_out, PrimOp::Gt, &[v_r_next, v_c0_out], fb, sp)
        .expect("co");
    b.set_region_results(
        r_out,
        &[v_cont_out, v_r_next, in_outs[1], op[2], op[3], op[4], op[5]],
    )
    .expect("out res");
    let (_, out_outs) = b
        .emit_theta(
            r_fn,
            r_out,
            &[fp[0], c0_fn, fp[1], fp[2], fp[3], fp[4]],
            &[fi.clone(), fi.clone(), fa, fbs, frec, ftup],
            sp,
        )
        .expect("th_out");
    let _ = (fstate, PortOp::Read);
    b.set_region_results(r_fn, &[out_outs[1]]).expect("fn res");
    let module = b.finish();

    let empty = FastHashSet::default();
    let (outcome, plan) =
        hoist_theta_invariants(&module, &empty, &empty, &empty, &empty).expect("hoist");
    assert_eq!(outcome.report.refused_unsafe_count, 0);
    let hoisted_nodes: FastHashSet<NodeId> =
        outcome.report.witnesses.iter().map(|w| w.node).collect();
    for n in [n_c_out, n_c7, n_alen, n_blen, n_rget, n_tget, n_row] {
        assert!(hoisted_nodes.contains(&n), "expected {n:?} hoisted");
    }
    // Row offset hoists to depth 1; pure lengths & projections hoist to depth 0.
    let w_row = outcome
        .report
        .witnesses
        .iter()
        .find(|w| w.node == n_row)
        .expect("w_row");
    assert_eq!(w_row.to_depth, 1);
    let w_rget = outcome
        .report
        .witnesses
        .iter()
        .find(|w| w.node == n_rget)
        .expect("w_rget");
    assert_eq!(w_rget.to_depth, 0);
    // Unproven fallible nodes must NOT hoist.
    for blocked in [n_oob_tg, n_miss_rg, n_div] {
        assert!(
            !hoisted_nodes.contains(&blocked),
            "{blocked:?} must stay in loop"
        );
    }
    let cert = build_hoist_cert(&module, &outcome, &plan, &interner).expect("cert");
    let audit = verify_hoist_cert(&module, &outcome.module, &cert, &interner).expect("verify");
    assert_eq!(audit.grade, Grade::Proved);
    assert_eq!(audit.steps_verified, outcome.report.witnesses.len());

    // With discharged set, div hoists too; with secret/impure, n_alen is skipped.
    let mut discharged = FastHashSet::default();
    discharged.insert(n_div);
    let mut secret = FastHashSet::default();
    secret.insert(n_alen);
    let (out2, plan2) =
        hoist_theta_invariants(&module, &empty, &discharged, &secret, &empty).expect("hoist2");
    let h2: FastHashSet<NodeId> = out2.report.witnesses.iter().map(|w| w.node).collect();
    assert!(h2.contains(&n_div));
    assert!(!h2.contains(&n_alen));
    let cert2 = build_hoist_cert(&module, &out2, &plan2, &interner).expect("cert2");
    assert_eq!(
        verify_hoist_cert(&module, &out2.module, &cert2, &interner)
            .expect("v2")
            .grade,
        Grade::Proved
    );

    let pure_plan = crate::hoist::discover_pure_hoist_plan(&module);
    let pure_out = crate::hoist::hoist_pure_invariants(&module).expect("pure hoist");
    assert!(pure_out.report.hoisted_loop_invariant > 0);
    let pure_cert = build_hoist_cert(&module, &pure_out, &pure_plan, &interner).expect("pcert");
    assert_eq!(
        verify_hoist_cert(&module, &pure_out.module, &pure_cert, &interner)
            .expect("vp")
            .grade,
        Grade::Proved
    );
}

#[test]
fn verify_par_bool_full_scan_cryptosafe_barrier() -> Result<(), Box<dyn std::error::Error>> {
    let (mut intr, sp) = (Interner::new(), Span::synthetic());
    let (fi, fb) = (
        EdgeFact::typed(ZirType::Int),
        EdgeFact::typed(ZirType::Bool),
    );
    let mut b = ModuleBuilder::new();
    let (fid, r_fn, fp) = b.begin_function(
        intr.intern("pb"),
        &[ParamSpec::typed(None, ZirType::Int)],
        true,
        sp,
    )?;
    b.set_entry(fid);
    let (r_pb1, _) = b.create_region(RegionKind::ParBoolBranch, &[])?;
    let (r_th, tp) = b.create_region(
        RegionKind::ThetaBody,
        &[ParamSpec::typed(None, ZirType::Int)],
    )?;
    let (n_inv, v_inv) = b.emit_prim(r_th, PrimOp::Add, &[tp[0], tp[0]], fi.clone(), sp)?;
    let (_, v_k) = b.emit_prim(r_th, PrimOp::Gt, &[v_inv, tp[0]], fb.clone(), sp)?;
    b.set_region_results(r_th, &[v_k, tp[0]])?;
    let (_, to) = b.emit_theta(r_pb1, r_th, &[fp[0]], std::slice::from_ref(&fi), sp)?;
    let (_, v_b1) = b.emit_prim(r_pb1, PrimOp::Gt, &[to[0], fp[0]], fb.clone(), sp)?;
    b.set_region_results(r_pb1, &[v_b1])?;
    let (r_pb2, _) = b.create_region(RegionKind::ParBoolBranch, &[])?;
    let (_, v_b2) = b.emit_prim(r_pb2, PrimOp::Gt, &[fp[0], fp[0]], fb.clone(), sp)?;
    b.set_region_results(r_pb2, &[v_b2])?;
    let (_, v_pb) = b.emit_par_bool(
        r_fn,
        zed_zir::ParBoolOp::And,
        true,
        &[],
        &[r_pb1, r_pb2],
        fb,
        sp,
    )?;
    let (r_eb, _) = b.create_region(RegionKind::ElseBody, &[])?;
    b.set_region_results(r_eb, &[fp[0]])?;
    let (_, eh_o) =
        b.emit_else_handle(r_fn, r_eb, &[], None, &[], std::slice::from_ref(&fi), sp)?;
    let (r_pf1, _) = b.create_region(RegionKind::ParForkBranch, &[])?;
    b.set_region_results(r_pf1, &[eh_o[0]])?;
    let (r_pf2, _) = b.create_region(RegionKind::ParForkBranch, &[])?;
    b.set_region_results(r_pf2, &[fp[0]])?;
    let _ = b.emit_par_fork(
        r_fn,
        zed_zir::ParForkEmitSpec {
            join_mode: zed_zir::JoinMode::All,
            fork_mode: zed_zir::ForkMode::Inline,
            spec_arm_mask: 0,
            guard: None,
            forwarded_inputs: &[],
            branches: &[r_pf1, r_pf2],
            out_facts: &[fi.clone(), fi],
            branch_quanta: vec![
                zed_zir::WorkQuantum::new(1, 1, 0, 0, false),
                zed_zir::WorkQuantum::new(1, 1, 0, 0, false),
            ],
            spec_mem_headroom_pct: 0,
            cryptosafe: false,
        },
        sp,
    )?;
    b.set_region_results(r_fn, &[v_pb])?;
    let m = b.finish();
    let bh = zed_zir::alpha_hash_module(&m, &intr)?;
    let step = zed_verify::HoistStepCert {
        node: n_inv,
        from_region: r_th,
        to_region: r_pb1,
        from_depth: 1,
        to_depth: 0,
        kind: zed_verify::HoistStepKind::InitOnce,
        remapped_inputs: 2,
    };
    let cert = zed_verify::HoistCert {
        before_hash: bh,
        after_hash: bh,
        steps: vec![step],
        known_non_zero_trip_loops: vec![],
        discharged_fallible_nodes: vec![],
        cert_digest: zed_verify::compute_hoist_cert_digest(bh, bh, &[step], &[], &[]),
    };
    assert_eq!(
        verify_hoist_cert(&m, &m, &cert, &intr),
        Err(zed_verify::HoistCheckError::CryptosafeNode(n_inv))
    );
    Ok(())
}
