use crate::{arr_f, bool_f, int_f, unk_f};
use zed_intern::Interner;
use zed_num::Int;
use zed_span::Span;
use zed_verify::{build_memory_plan_cert, verify_memory_plan_cert};
use zed_zir::{
    ConstVal, ElseArm, ModuleBuilder, ParamSpec, PrimOp, RcOp, RegionKind, plan_module_rc,
    plan_static_memory,
};

#[test]
fn arena_graph_covers_lambda_gamma_theta_else_handle_and_try_reuse() {
    let mut it = Interner::new();
    let sp = Span::synthetic();
    let mut mb = ModuleBuilder::new();
    let (r0, _) = mb.create_region(RegionKind::Function, &[]).unwrap();
    let c1 = mb
        .emit_const(r0, ConstVal::Int(Int::from(1)), int_f(), sp)
        .unwrap()
        .1;
    let arr_cap = mb
        .emit_prim(r0, PrimOp::ArrayMake, &[c1], arr_f(), sp)
        .unwrap()
        .1;
    let arr_dead = mb
        .emit_prim(r0, PrimOp::ArrayMake, &[c1], arr_f(), sp)
        .unwrap()
        .1;
    let _dead_len = mb
        .emit_prim(r0, PrimOp::ArrayLen, &[arr_dead], int_f(), sp)
        .unwrap()
        .1;
    let (n_reuse, _arr_reuse) = mb
        .emit_prim(r0, PrimOp::ArrayMake, &[c1], arr_f(), sp)
        .unwrap();

    // 1a. Lambda capturing RC (`arr_cap`) + non-RC (`b_flag: Bool`) inputs and returning an RC array.
    let b_flag = mb
        .emit_const(r0, ConstVal::Bool(false), bool_f(), sp)
        .unwrap()
        .1;
    let (r_lam, _) = mb
        .create_region(
            RegionKind::Lambda,
            &[ParamSpec::new(arr_f()), ParamSpec::new(bool_f())],
        )
        .unwrap();
    let l_c1 = mb
        .emit_const(r_lam, ConstVal::Int(Int::from(2)), int_f(), sp)
        .unwrap()
        .1;
    let l_arr = mb
        .emit_prim(r_lam, PrimOp::ArrayMake, &[l_c1], arr_f(), sp)
        .unwrap()
        .1;
    mb.set_region_results(r_lam, &[l_arr]).unwrap();
    let _lam = mb
        .emit_lambda(r0, r_lam, 0, 1, &[arr_cap, b_flag], unk_f(), sp)
        .unwrap()
        .1;

    // 1b. Lambda returning a non-RC Bool + PrimOp::ArrayGet returning a non-RC Bool.
    let (r_lam2, _) = mb.create_region(RegionKind::Lambda, &[]).unwrap();
    let l2_b = mb
        .emit_const(r_lam2, ConstVal::Bool(true), bool_f(), sp)
        .unwrap()
        .1;
    mb.set_region_results(r_lam2, &[l2_b]).unwrap();
    let _lam2 = mb
        .emit_lambda(r0, r_lam2, 0, 1, &[], unk_f(), sp)
        .unwrap()
        .1;
    let _ag = mb
        .emit_prim(r0, PrimOp::ArrayGet, &[arr_cap, c1], bool_f(), sp)
        .unwrap()
        .1;
    // Two consuming uses of `arr_cap` force `plan_module_rc` to emit `RcOp::Dup(arr_cap)` in `node_ops.pre`.
    let _p1 = mb
        .emit_prim(r0, PrimOp::ArrayPush, &[arr_cap, c1], arr_f(), sp)
        .unwrap()
        .1;
    let _p2 = mb
        .emit_prim(r0, PrimOp::ArrayPush, &[arr_cap, c1], arr_f(), sp)
        .unwrap()
        .1;

    // 2. Predicate-only Gamma (`ins.len() == 1`, zero forwarded inputs) returning RC array.
    let cond = mb
        .emit_const(r0, ConstVal::Bool(true), bool_f(), sp)
        .unwrap()
        .1;
    let (g0, _) = mb.create_region(RegionKind::GammaBranch, &[]).unwrap();
    let g0_c = mb
        .emit_const(g0, ConstVal::Int(Int::from(3)), int_f(), sp)
        .unwrap()
        .1;
    let g0_a = mb
        .emit_prim(g0, PrimOp::ArrayMake, &[g0_c], arr_f(), sp)
        .unwrap()
        .1;
    mb.set_region_results(g0, &[g0_a]).unwrap();
    let (g1, _) = mb.create_region(RegionKind::GammaBranch, &[]).unwrap();
    let g1_c = mb
        .emit_const(g1, ConstVal::Int(Int::from(4)), int_f(), sp)
        .unwrap()
        .1;
    let g1_a = mb
        .emit_prim(g1, PrimOp::ArrayMake, &[g1_c], arr_f(), sp)
        .unwrap()
        .1;
    mb.set_region_results(g1, &[g1_a]).unwrap();
    let g_out = mb
        .emit_gamma(r0, cond, &[], &[g0, g1], &[arr_f()], sp)
        .unwrap()
        .1[0];

    // 3. Condition-only Theta (`reg.results.len() == 1`).
    let (th, _) = mb.create_region(RegionKind::ThetaBody, &[]).unwrap();
    let th_cond = mb
        .emit_const(th, ConstVal::Bool(false), bool_f(), sp)
        .unwrap()
        .1;
    mb.set_region_results(th, &[th_cond]).unwrap();
    let _ = mb.emit_theta(r0, th, &[], &[], sp).unwrap();

    // 4. ElseHandle with RC body input/result, RC handler arm result, and RC default_arm result.
    let (eh_b, eh_ps) = mb
        .create_region(RegionKind::ElseBody, &[ParamSpec::new(arr_f())])
        .unwrap();
    mb.set_region_results(eh_b, &[eh_ps[0]]).unwrap();
    let (eh_h, _) = mb
        .create_region(
            RegionKind::ElseHandler,
            &[ParamSpec::new(unk_f()), ParamSpec::new(arr_f())],
        )
        .unwrap();
    let eh_hc = mb
        .emit_const(eh_h, ConstVal::Int(Int::from(5)), int_f(), sp)
        .unwrap()
        .1;
    let eh_ha = mb
        .emit_prim(eh_h, PrimOp::ArrayMake, &[eh_hc], arr_f(), sp)
        .unwrap()
        .1;
    mb.set_region_results(eh_h, &[eh_ha]).unwrap();
    let (eh_d, _) = mb
        .create_region(
            RegionKind::ElseHandler,
            &[ParamSpec::new(unk_f()), ParamSpec::new(arr_f())],
        )
        .unwrap();
    let eh_dc = mb
        .emit_const(eh_d, ConstVal::Int(Int::from(6)), int_f(), sp)
        .unwrap()
        .1;
    let eh_da = mb
        .emit_prim(eh_d, PrimOp::ArrayMake, &[eh_dc], arr_f(), sp)
        .unwrap()
        .1;
    mb.set_region_results(eh_d, &[eh_da]).unwrap();
    let eh_out = mb
        .emit_else_handle(
            r0,
            eh_b,
            &[ElseArm {
                atom: it.intern("err"),
                handler: eh_h,
            }],
            Some(eh_d),
            &[g_out],
            &[arr_f()],
            sp,
        )
        .unwrap()
        .1[0];

    let len_res = mb
        .emit_prim(r0, PrimOp::ArrayLen, &[eh_out], int_f(), sp)
        .unwrap()
        .1;
    mb.set_region_results(r0, &[len_res]).unwrap();
    let fid = mb.add_function(it.intern("main"), r0, true, sp).unwrap();
    mb.set_entry(fid);
    let m = mb.finish();

    let mut rc = plan_module_rc(&m).expect("rc");
    // Ensure a TryReuse op exists linking `arr_dead` -> `n_reuse` (replacing its Drop if needed).
    let has_reuse = rc
        .node_ops
        .get(n_reuse)
        .is_some_and(|o| o.pre.iter().any(|op| matches!(op, RcOp::TryReuse { .. })));
    if !has_reuse {
        for idx in 0..m.nodes.len() {
            if let Some(ops) = rc.node_ops.get_mut(zed_zir::NodeId(idx as u32)) {
                ops.post
                    .retain(|op| !matches!(op, RcOp::Drop(v) if *v == arr_dead));
                ops.pre
                    .retain(|op| !matches!(op, RcOp::Drop(v) if *v == arr_dead));
            }
        }
        if let Some(ops) = rc.node_ops.get_mut(n_reuse) {
            ops.pre.push(RcOp::TryReuse {
                from: arr_dead,
                target_node: n_reuse,
            });
        }
    }
    let mut plan = plan_static_memory(&m, &rc).expect("plan");
    plan.value_placement.insert(
        eh_out,
        zed_zir::StaticPlacement::RegionArena {
            enclosing_region: r0,
        },
    );
    let cert = build_memory_plan_cert(&m, &it, &plan).expect("cert");
    // `eh_out` is an ElseHandle join (not a fresh alloc), so arena verification runs VerifyFlowGraph::build and fails closed.
    assert!(verify_memory_plan_cert(&m, &it, &rc, &plan, &cert).is_err());
}
