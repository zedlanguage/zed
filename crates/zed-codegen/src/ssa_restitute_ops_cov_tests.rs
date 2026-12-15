//! Multi-output `ElseHandle` JIT/AOT and `compute_self_tail_carried_params`
//! coverage tests for `ssa_restitute_ops.rs`.

#![forbid(unsafe_code)]

use zed_intern::Interner;
use zed_num::Int;
use zed_rt::{DEFAULT_STACK_LIMIT, OwnedWord, RtContext};
use zed_span::Span;
use zed_zir::ir::ValueDef;
use zed_zir::{
    ApplyTarget, DomainSummary, EdgeFact, ElseArm, IdSpan, IntInterval, ModuleBuilder, Node,
    NodeId, NodeKind, ParamSpec, PrimOp, RegionId, RegionKind, ShareRoots, ValueId, ValueOrigin,
    ZirType, plan_module_rc,
};

use crate::abi_map::AtomTable;
use crate::jit::{JitConfig, JitModule};
use crate::obj_emit::{AotConfig, emit_module_object, emit_module_object_with_share_roots};
use crate::{OptLevel, ssa_restitute_ops};

#[test]
fn multi_output_else_handle_releases_discarded_results_in_jit_and_aot() {
    let mut it = Interner::new();
    let sp = Span::synthetic();
    let err_a = it.intern("errCatch");
    let err_other = it.intern("errOther");
    let any = EdgeFact::unknown();
    let int_f = EdgeFact::typed(ZirType::Int).with_domain(DomainSummary::from_interval(
        IntInterval::closed(Int::from(0), Int::from(100)),
    ));
    let arr_f = EdgeFact::typed(ZirType::Array(Box::new(ZirType::Int)));
    let err_a_f = EdgeFact::typed(ZirType::Atom(Some(err_a)));
    let mut mb = ModuleBuilder::new();

    let (fid, root, ps) = mb
        .begin_function(
            it.intern("multi_else"),
            &[ParamSpec::new(any.clone()), ParamSpec::new(int_f.clone())],
            true,
            sp,
        )
        .expect("multi_else");
    mb.set_entry(fid);

    let (eb, _) = mb.create_region(RegionKind::ElseBody, &[]).expect("eb");
    let (_, body_arr) = mb
        .emit_prim(eb, PrimOp::ArrayMake, &[ps[1], ps[1]], arr_f.clone(), sp)
        .expect("body_arr");
    mb.set_region_results(eb, &[ps[0], body_arr, ps[1]])
        .expect("reb");

    let (eh, _) = mb
        .create_region(RegionKind::ElseHandler, &[ParamSpec::new(err_a_f)])
        .expect("eh");
    let (_, arm_arr) = mb
        .emit_prim(eh, PrimOp::ArrayMake, &[ps[1]], arr_f.clone(), sp)
        .expect("arm_arr");
    mb.set_region_results(eh, &[ps[1], arm_arr, ps[1]])
        .expect("reh");

    let (ed, _) = mb
        .create_region(RegionKind::ElseHandler, &[ParamSpec::new(any.clone())])
        .expect("ed");
    let (_, def_arr) = mb
        .emit_prim(
            ed,
            PrimOp::ArrayMake,
            &[ps[1], ps[1], ps[1]],
            arr_f.clone(),
            sp,
        )
        .expect("def_arr");
    mb.set_region_results(ed, &[ps[1], def_arr, ps[1]])
        .expect("red");

    let (_, outs) = mb
        .emit_else_handle(
            root,
            eb,
            &[ElseArm {
                atom: err_a,
                handler: eh,
            }],
            Some(ed),
            &[],
            &[any, arr_f, int_f.clone()],
            sp,
        )
        .expect("eh_node");
    let (_, len) = mb
        .emit_prim(root, PrimOp::ArrayLen, &[outs[1]], int_f.clone(), sp)
        .expect("len");
    let (_, tot) = mb
        .emit_prim(root, PrimOp::Add, &[len, outs[2]], int_f, sp)
        .expect("tot");
    mb.set_region_results(root, &[tot]).expect("rroot");

    let zir = mb.finish();
    let rc = plan_module_rc(&zir).expect("rc");
    let atoms = AtomTable::from_interner(&mut it);

    for proof in [true, false] {
        let obj = emit_module_object(
            &zir,
            &rc,
            None,
            Some(&it),
            &AotConfig {
                atoms,
                opt_level: OptLevel::Fast,
                enable_proof_opts: proof,
                ..AotConfig::default()
            },
        )
        .expect("aot_multi_else");
        assert!(!obj.bytes.is_empty());
    }
    for roots in [
        ShareRoots::new().with_parallel_func(fid),
        ShareRoots::new().with_shared_value(body_arr),
    ] {
        let sh_obj = emit_module_object_with_share_roots(
            &zir,
            &rc,
            None,
            Some(&it),
            &AotConfig {
                atoms,
                opt_level: OptLevel::Fast,
                ..AotConfig::default()
            },
            &roots,
        )
        .expect("sh_aot");
        assert!(!sh_obj.bytes.is_empty());
    }

    let jit = JitModule::compile(
        &zir,
        &rc,
        JitConfig {
            atoms,
            opt_level: OptLevel::Speed,
            enable_proof_opts: true,
        },
    )
    .expect("jit_multi");
    let mut ctx = RtContext::new(DEFAULT_STACK_LIMIT);
    let w5 = OwnedWord::int(5);
    let heap_ok = ctx.heap.alloc_array_owned(&[&w5]).expect("heap_ok");
    let bare_hit = OwnedWord::atom(err_a.0);
    let pay_hit = ctx
        .heap
        .alloc_atom_payload_owned(err_a.0, &w5)
        .expect("pay_hit");
    let bare_def = OwnedWord::atom(err_other.0);

    for (arg, want) in [
        (&w5, 7),
        (&heap_ok, 7),
        (&bare_hit, 6),
        (&pay_hit, 6),
        (&bare_def, 8),
    ] {
        let out = jit
            .call_by_name_owned(it.intern("multi_else"), &mut ctx, &[arg, &w5])
            .expect("call_multi");
        assert_eq!(out.as_int(), Some(want));
        ctx.heap.release(out).expect("rel_out");
    }
    ctx.heap.release(heap_ok).expect("rel_hok");
    ctx.heap.release(pay_hit).expect("rel_phit");
    assert_eq!(ctx.heap.live_objects(), 0);
}

#[test]
fn compute_self_tail_carried_params_covers_all_resolution_and_cycle_edges() {
    let mut it = Interner::new();
    let sp = Span::synthetic();
    let err_a = it.intern("tailErr");
    let b_f = EdgeFact::typed(ZirType::Bool);
    let i_f = EdgeFact::typed(ZirType::Int);
    let mut mb = ModuleBuilder::new();

    let (fid, body, ps) = mb
        .begin_function(
            it.intern("self_tail"),
            &[
                ParamSpec::new(i_f.clone()),
                ParamSpec::new(i_f.clone()),
                ParamSpec::new(i_f.clone()),
                ParamSpec::new(i_f.clone()),
                ParamSpec::new(i_f.clone()),
                ParamSpec::new(b_f),
            ],
            true,
            sp,
        )
        .expect("self_tail");

    // p0 via `LoadParam { index: 0 }`
    let (_, lp0) = mb.emit_load_param(body, 0, i_f.clone(), sp).expect("lp0");
    // p1 via `Gamma` forwarded input (`off == 1`)
    let (g0, gps0) = mb
        .create_region(RegionKind::GammaBranch, &[ParamSpec::new(i_f.clone())])
        .expect("g0");
    let (_, step4) = mb
        .emit_prim(g0, PrimOp::Add, &[ps[4], gps0[0]], i_f.clone(), sp)
        .expect("step4");
    let (ap_g0, go0) = mb
        .emit_apply(
            g0,
            ApplyTarget::Direct(fid),
            &[lp0, gps0[0], ps[2], ps[3], step4, ps[5]],
            std::slice::from_ref(&i_f),
            sp,
        )
        .expect("ap_g0");
    mb.set_region_results(g0, &go0).expect("rg0");

    // p2 via `ElseBody` (`off == 0`), p3 via `ElseHandler` & `default_arm` (`off == usize::MAX`)
    let (g1, _) = mb.create_region(RegionKind::GammaBranch, &[]).expect("g1");
    let (eb, ebps) = mb
        .create_region(
            RegionKind::ElseBody,
            &[ParamSpec::new(i_f.clone()), ParamSpec::new(i_f.clone())],
        )
        .expect("eb");
    let (ap_eb, ebo) = mb
        .emit_apply(
            eb,
            ApplyTarget::Direct(fid),
            &[lp0, ps[1], ebps[0], ebps[1], ps[3], ps[5]],
            std::slice::from_ref(&i_f),
            sp,
        )
        .expect("ap_eb");
    mb.set_region_results(eb, &ebo).expect("reb");

    let (eh, ehps) = mb
        .create_region(
            RegionKind::ElseHandler,
            &[
                ParamSpec::new(i_f.clone()),
                ParamSpec::new(i_f.clone()),
                ParamSpec::new(i_f.clone()),
            ],
        )
        .expect("eh");
    let (ap_eh, eho) = mb
        .emit_apply(
            eh,
            ApplyTarget::Direct(fid),
            &[lp0, ps[1], ehps[1], ehps[2], ehps[0], ps[5]],
            std::slice::from_ref(&i_f),
            sp,
        )
        .expect("ap_eh");
    mb.set_region_results(eh, &eho).expect("reh");

    let (ed, edps) = mb
        .create_region(
            RegionKind::ElseHandler,
            &[
                ParamSpec::new(i_f.clone()),
                ParamSpec::new(i_f.clone()),
                ParamSpec::new(i_f.clone()),
            ],
        )
        .expect("ed");
    let (ap_ed, edo) = mb
        .emit_apply(
            ed,
            ApplyTarget::Direct(fid),
            &[lp0, ps[1], edps[1], edps[2], edps[0], ps[5]],
            std::slice::from_ref(&i_f),
            sp,
        )
        .expect("ap_ed");
    mb.set_region_results(ed, &edo).expect("red");

    let (_, eout) = mb
        .emit_else_handle(
            g1,
            eb,
            &[ElseArm {
                atom: err_a,
                handler: eh,
            }],
            Some(ed),
            &[ps[2], ps[3]],
            std::slice::from_ref(&i_f),
            sp,
        )
        .expect("eh_g1");
    mb.set_region_results(g1, &eout).expect("rg1");
    let (_, gout) = mb
        .emit_gamma(
            body,
            ps[5],
            &[ps[1]],
            &[g0, g1],
            std::slice::from_ref(&i_f),
            sp,
        )
        .expect("gamma");
    mb.set_region_results(body, &gout).expect("rbody");

    let (det_r, det_ps) = mb
        .create_region(RegionKind::GammaBranch, &[ParamSpec::new(i_f.clone())])
        .expect("det_r");
    let (_, cyc_lp) = mb.emit_load_param(det_r, 0, i_f.clone(), sp).expect("cyc");
    let (_, oob_lp) = mb.emit_load_param(det_r, 99, i_f, sp).expect("oob_lp");
    mb.set_region_results(det_r, &[det_ps[0]]).expect("rdet");

    let mut m = mb.finish();
    assert_eq!(
        ssa_restitute_ops::compute_self_tail_carried_params(&m, body, &ps, &[]),
        vec![0, 1, 2, 3, 4, 5]
    );
    assert!(
        ssa_restitute_ops::compute_self_tail_carried_params(&m, body, &[], &[ap_g0]).is_empty()
    );
    assert_eq!(
        ssa_restitute_ops::compute_self_tail_carried_params(
            &m,
            body,
            &ps,
            &[ap_g0, ap_eb, ap_eh, ap_ed]
        ),
        vec![4]
    );

    // Defensive OOB & 65-step `LoadParam` cycle checks
    m.regions.get_mut(det_r).expect("det_mut").params[0] = cyc_lp;
    let oob_reg_lp = m.nodes.push(Node {
        kind: NodeKind::LoadParam { index: 0 },
        inputs: IdSpan::EMPTY,
        outputs: IdSpan::EMPTY,
        region: RegionId(99_999),
    });
    let v_oob_node = m.values.push(ValueDef {
        region: body,
        origin: ValueOrigin::NodeOutput {
            node: NodeId(99_999),
            index: 0,
        },
        name: None,
    });
    let v_oob_reg_lp = m.values.push(ValueDef {
        region: body,
        origin: ValueOrigin::NodeOutput {
            node: oob_reg_lp,
            index: 0,
        },
        name: None,
    });
    let v_bad_rparam = m.values.push(ValueDef {
        region: g1,
        origin: ValueOrigin::RegionParam {
            region: g1,
            index: 99,
        },
        name: None,
    });
    let rpool_start = u32::try_from(m.region_pool.len()).expect("u32");
    m.region_pool.push(RegionId(99_999));
    let bad_gamma = m.nodes.push(Node {
        kind: NodeKind::Gamma {
            branches: IdSpan::new(rpool_start, 1),
        },
        inputs: IdSpan::new(99_999, 1),
        outputs: IdSpan::EMPTY,
        region: body,
    });
    let bad_eh = m.nodes.push(Node {
        kind: NodeKind::ElseHandle {
            body: RegionId(99_999),
            arms: IdSpan::new(99_999, 1),
            default_arm: None,
        },
        inputs: IdSpan::EMPTY,
        outputs: IdSpan::EMPTY,
        region: body,
    });
    let v_bad_gamma_p = m.values.push(ValueDef {
        region: RegionId(99_999),
        origin: ValueOrigin::RegionParam {
            region: RegionId(99_999),
            index: 0,
        },
        name: None,
    });
    m.regions
        .get_mut(body)
        .expect("b_mut")
        .nodes
        .extend([bad_gamma, bad_eh, NodeId(99_999)]);

    let vstart = u32::try_from(m.value_pool.len()).expect("u32");
    let bad_args = [
        cyc_lp,
        oob_lp,
        v_oob_node,
        v_oob_reg_lp,
        det_ps[0],
        v_bad_rparam,
        v_bad_gamma_p,
        ValueId(99_999),
    ];
    m.value_pool.extend_from_slice(&bad_args);
    let syn_apply = m.nodes.push(Node {
        kind: NodeKind::Apply {
            target: ApplyTarget::Direct(fid),
        },
        inputs: IdSpan::new(vstart, u32::try_from(bad_args.len()).expect("len")),
        outputs: IdSpan::EMPTY,
        region: body,
    });
    let syn_params = [ps[0]; 8];
    assert_eq!(
        ssa_restitute_ops::compute_self_tail_carried_params(&m, body, &syn_params, &[syn_apply]),
        vec![0, 1, 2, 3, 4, 5, 6, 7]
    );
}
