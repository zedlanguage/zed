//! Targeted branch and edge-case tests covering nested loop-to-join exits,
//! forwarded contified lambdas, asymmetric binary-lifting LCA, multi-continuation
//! rejection, unsaturated calls, pure vs failing post-tail ops, and all join modes.

mod common;

use std::error::Error;

use common::{EvalVal, assert_contify_contract};
use zed_intern::Interner;
use zed_num::Int;
use zed_span::Span;
use zed_zir::{
    AliasClass, ApplyTarget, ConstVal, EdgeFact, ElseArm, ModuleBuilder, ParamSpec, PrimOp,
    RegionKind, ZirType,
};

type TestRes = Result<(), Box<dyn Error>>;

#[test]
fn loop_base_exiting_to_outer_join_and_pure_two_way_join_and_guarded_self_loop() -> TestRes {
    let mut interner = Interner::new();
    let syn = Span::synthetic();
    let int_f = EdgeFact::typed(ZirType::Int);
    let bool_f = EdgeFact::typed(ZirType::Bool);
    let unk_f = EdgeFact::typed(ZirType::Unknown);
    let fn_f = EdgeFact::typed(ZirType::Function {
        params: vec![ZirType::Int],
        results: vec![ZirType::Int],
    });

    // (1) Outer join `done_k` hosted at `r0` (called from `br_fast` and from `inner_loop` base case!),
    //     while `inner_loop` is a guarded single-lambda self-loop hosted inside `br_slow`
    //     (so `br_slow` has `has_direct_exit = true`, `multi_state = false` -> hits LoopBody->EnterGroup!).
    let mut b = ModuleBuilder::new();
    let (fid, r0, ps) = b.begin_function(
        interner.intern("loop_to_outer_join"),
        &[
            ParamSpec::new(bool_f.clone()),
            ParamSpec::new(bool_f.clone()),
            ParamSpec::new(int_f.clone()),
        ],
        true,
        syn,
    )?;
    b.set_entry(fid);

    let (dk_r, dkp) = b.create_region(RegionKind::Lambda, &[ParamSpec::new(int_f.clone())])?;
    let (_, c10) = b.emit_const(dk_r, ConstVal::Int(Int::from(10)), int_f.clone(), syn)?;
    let (_, dsum) = b.emit_prim(dk_r, PrimOp::Add, &[dkp[0], c10], int_f.clone(), syn)?;
    b.set_region_results(dk_r, &[dsum])?;
    let (_, dk_v) = b.emit_lambda(r0, dk_r, 1, 1, &[], fn_f.clone(), syn)?;

    // br_fast: calls `done_k(n + 1)`
    let (br_fast, _) = b.create_region(RegionKind::GammaBranch, &[])?;
    let (_, c1) = b.emit_const(br_fast, ConstVal::Int(Int::from(1)), int_f.clone(), syn)?;
    let (_, n1) = b.emit_prim(br_fast, PrimOp::Add, &[ps[2], c1], int_f.clone(), syn)?;
    let (_, fk_call) = b.emit_apply(
        br_fast,
        ApplyTarget::Indirect,
        &[dk_v, n1],
        std::slice::from_ref(&int_f),
        syn,
    )?;
    b.set_region_results(br_fast, &fk_call)?;

    // br_slow: defines `loop_fn(self, k) [done_k]` whose base calls `done_k(k)`!
    // Called from guarded Gamma inside br_slow: `if c2 { loop_fn(loop_fn, n) } else { n }`
    let (br_slow, _) = b.create_region(RegionKind::GammaBranch, &[])?;
    let (lr, lp) = b.create_region(
        RegionKind::Lambda,
        &[
            ParamSpec::new(unk_f.clone()),
            ParamSpec::new(int_f.clone()),
            ParamSpec::new(fn_f),
        ],
    )?;
    let (_, z) = b.emit_const(lr, ConstVal::Int(Int::from(0)), int_f.clone(), syn)?;
    let (_, eqz) = b.emit_prim(lr, PrimOp::Eq, &[lp[1], z], bool_f.clone(), syn)?;
    let (l_rec, _) = b.create_region(RegionKind::GammaBranch, &[])?;
    let (_, l1) = b.emit_const(l_rec, ConstVal::Int(Int::from(1)), int_f.clone(), syn)?;
    let (_, lk1) = b.emit_prim(l_rec, PrimOp::Sub, &[lp[1], l1], int_f.clone(), syn)?;
    let (_, lc) = b.emit_apply(
        l_rec,
        ApplyTarget::Indirect,
        &[lp[0], lp[0], lk1],
        std::slice::from_ref(&int_f),
        syn,
    )?;
    b.set_region_results(l_rec, &lc)?;
    let (l_base, _) = b.create_region(RegionKind::GammaBranch, &[])?;
    let (_, base_k) = b.emit_apply(
        l_base,
        ApplyTarget::Indirect,
        &[lp[2], lp[1]],
        std::slice::from_ref(&int_f),
        syn,
    )?;
    b.set_region_results(l_base, &base_k)?;
    let (_, lg) = b.emit_gamma(
        lr,
        eqz,
        &[],
        &[l_rec, l_base],
        std::slice::from_ref(&int_f),
        syn,
    )?;
    b.set_region_results(lr, &lg)?;
    let (_, loop_v) = b.emit_lambda(br_slow, lr, 2, 1, &[dk_v], unk_f, syn)?;

    // Multi-entry guarded single-lambda self-loop directly hosted at `br_slow`:
    // 1 arm returns directly (`has_direct_exit = true`), 2 arms call `loop_v` (`multi_state = false`)!
    let (s_dir, _) = b.create_region(RegionKind::GammaBranch, &[])?;
    b.set_region_results(s_dir, &[ps[2]])?;
    let (s_l0, _) = b.create_region(RegionKind::GammaBranch, &[])?;
    let (_, sl0) = b.emit_apply(
        s_l0,
        ApplyTarget::Indirect,
        &[loop_v, loop_v, ps[2]],
        std::slice::from_ref(&int_f),
        syn,
    )?;
    b.set_region_results(s_l0, &sl0)?;
    let (s_l1, _) = b.create_region(RegionKind::GammaBranch, &[])?;
    let (_, sl1) = b.emit_apply(
        s_l1,
        ApplyTarget::Indirect,
        &[loop_v, loop_v, ps[2]],
        std::slice::from_ref(&int_f),
        syn,
    )?;
    b.set_region_results(s_l1, &sl1)?;
    let (s_wrap, _) = b.create_region(RegionKind::GammaBranch, &[])?;
    let (_, sg_in) = b.emit_gamma(
        s_wrap,
        ps[1],
        &[],
        &[s_dir, s_l0],
        std::slice::from_ref(&int_f),
        syn,
    )?;
    b.set_region_results(s_wrap, &sg_in)?;
    let (_, sg_out) = b.emit_gamma(
        br_slow,
        ps[1],
        &[],
        &[s_wrap, s_l1],
        std::slice::from_ref(&int_f),
        syn,
    )?;
    b.set_region_results(br_slow, &sg_out)?;

    let (_, top_g) = b.emit_gamma(r0, ps[0], &[], &[br_fast, br_slow], &[int_f], syn)?;
    b.set_region_results(r0, &top_g)?;
    let module = b.finish();

    let (_, stats) = assert_contify_contract(
        &module,
        &interner,
        0,
        &[
            vec![EvalVal::Bool(false), EvalVal::Bool(false), EvalVal::Int(4)],
            vec![EvalVal::Bool(true), EvalVal::Bool(false), EvalVal::Int(4)],
            vec![EvalVal::Bool(true), EvalVal::Bool(true), EvalVal::Int(4)],
        ],
    )?;
    assert_eq!(stats.lambdas_contified, 2);
    assert_eq!(stats.theta_loops_created, 1);
    Ok(())
}

#[test]
fn pure_two_way_join_forwarded_lambdas_single_call_arg_and_asymmetric_lca() -> TestRes {
    let mut interner = Interner::new();
    let syn = Span::synthetic();
    let int_f = EdgeFact::typed(ZirType::Int);
    let bool_f = EdgeFact::typed(ZirType::Bool);
    let unk_f = EdgeFact::typed(ZirType::Unknown);
    let union_int_f = EdgeFact::typed(ZirType::Union(vec![ZirType::Int]));
    let err_sym = interner.intern("e");
    let atom_f = EdgeFact::typed(ZirType::Atom(Some(err_sym)));

    // Pure 2-way join (`!has_direct_exit`, `members.len() == 2` -> Bool tag, empty direct_facts),
    // with `k1` forwarded via `Gamma` forwarded param, `ElseHandle` forwarded param, `Theta`,
    // `SingleCall` receiving a contified lambda as a call argument, AND deep asymmetric LCA!
    let mut b = ModuleBuilder::new();
    let (fid, r0, ps) = b.begin_function(
        interner.intern("pure_two_way"),
        &[
            ParamSpec::new(bool_f.clone()),
            ParamSpec::new(bool_f.clone()),
            ParamSpec::new(int_f.clone()),
        ],
        true,
        syn,
    )?;
    b.set_entry(fid);

    // k1(a: Unknown | Int) -> a + 1
    let (k1_r, k1p) = b.create_region(RegionKind::Lambda, &[ParamSpec::new(unk_f.clone())])?;
    let (_, c1) = b.emit_const(k1_r, ConstVal::Int(Int::from(1)), int_f.clone(), syn)?;
    let (_, s1) = b.emit_prim(k1_r, PrimOp::Add, &[k1p[0], c1], int_f.clone(), syn)?;
    b.set_region_results(k1_r, &[s1])?;
    let (_, k1_v) = b.emit_lambda(r0, k1_r, 1, 1, &[], unk_f.clone(), syn)?;

    // k2(a: Union([Int]), extra: Int) -> a + extra  (tests join_zir_types Unknown + Union + 2-slot)
    let (k2_r, k2p) = b.create_region(
        RegionKind::Lambda,
        &[ParamSpec::new(union_int_f), ParamSpec::new(int_f.clone())],
    )?;
    let (_, s2) = b.emit_prim(k2_r, PrimOp::Add, &[k2p[0], k2p[1]], int_f.clone(), syn)?;
    b.set_region_results(k2_r, &[s2])?;
    let (_, k2_v) = b.emit_lambda(r0, k2_r, 2, 1, &[], unk_f.clone(), syn)?;

    // SingleCall `pass_through(k_arg, x) -> k_arg(x)` taking contified `k1_v` as call arg!
    let (pt_r, ptp) = b.create_region(
        RegionKind::Lambda,
        &[ParamSpec::new(unk_f.clone()), ParamSpec::new(int_f.clone())],
    )?;
    let (_, pt_call) = b.emit_apply(
        pt_r,
        ApplyTarget::Indirect,
        &[ptp[0], ptp[1]],
        std::slice::from_ref(&int_f),
        syn,
    )?;
    b.set_region_results(pt_r, &pt_call)?;
    let (_, pt_v) = b.emit_lambda(r0, pt_r, 2, 1, &[], unk_f.clone(), syn)?;

    // Preserved Theta carrying an integer slot (exercises preserved `step_theta` lowering).
    let (tb, tp) = b.create_region(RegionKind::ThetaBody, &[ParamSpec::new(int_f.clone())])?;
    let (_, stop) = b.emit_const(tb, ConstVal::Bool(false), bool_f.clone(), syn)?;
    let (_, dead_add) = b.emit_prim(
        tb,
        PrimOp::Add,
        &[tp[0], ps[2]],
        int_f.clone().with_alias(AliasClass::Region(r0)),
        syn,
    )?;
    b.set_region_results(tb, &[stop, dead_add])?;
    let (_, _th) = b.emit_theta(r0, tb, &[ps[2]], std::slice::from_ref(&int_f), syn)?;

    // Preserved non-tail ElseHandle with default_arm forwarding `k1_v`!
    let (eb, ep) = b.create_region(RegionKind::ElseBody, &[ParamSpec::new(unk_f.clone())])?;
    b.set_region_results(eb, &[ps[2]])?;
    let (eh, _) = b.create_region(
        RegionKind::ElseHandler,
        &[
            ParamSpec::new(atom_f.clone()),
            ParamSpec::new(unk_f.clone()),
        ],
    )?;
    b.set_region_results(eh, &[ps[2]])?;
    let (edef, _) = b.create_region(
        RegionKind::ElseHandler,
        &[ParamSpec::new(atom_f), ParamSpec::new(unk_f.clone())],
    )?;
    let _ = ep;
    b.set_region_results(edef, &[ps[2]])?;
    let (_, _eh_res) = b.emit_else_handle(
        r0,
        eb,
        &[ElseArm {
            atom: err_sym,
            handler: eh,
        }],
        Some(edef),
        &[k1_v],
        std::slice::from_ref(&int_f),
        syn,
    )?;

    // Deep asymmetric branches forwarding `k1_v` and `k2_v` to exercise binary-lifting LCA!
    let (br_deep, bdp) =
        b.create_region(RegionKind::GammaBranch, &[ParamSpec::new(unk_f.clone())])?;
    let (d1_a, _) = b.create_region(RegionKind::GammaBranch, &[])?;
    let (d2_a, _) = b.create_region(RegionKind::GammaBranch, &[])?;
    let (_, c_k1_deep) = b.emit_apply(
        d2_a,
        ApplyTarget::Indirect,
        &[bdp[0], ps[2]],
        std::slice::from_ref(&int_f),
        syn,
    )?;
    b.set_region_results(d2_a, &c_k1_deep)?;
    let (d2_b, _) = b.create_region(RegionKind::GammaBranch, &[])?;
    let (_, c_pt) = b.emit_apply(
        d2_b,
        ApplyTarget::Indirect,
        &[pt_v, bdp[0], ps[2]],
        std::slice::from_ref(&int_f),
        syn,
    )?;
    b.set_region_results(d2_b, &c_pt)?;
    let (_, g2) = b.emit_gamma(
        d1_a,
        ps[1],
        &[],
        &[d2_a, d2_b],
        std::slice::from_ref(&int_f),
        syn,
    )?;
    b.set_region_results(d1_a, &g2)?;
    let (d1_b, _) = b.create_region(RegionKind::GammaBranch, &[])?;
    let (_, c_k2_a) = b.emit_apply(
        d1_b,
        ApplyTarget::Indirect,
        &[k2_v, ps[2], ps[2]],
        std::slice::from_ref(&int_f),
        syn,
    )?;
    b.set_region_results(d1_b, &c_k2_a)?;
    let (_, g1) = b.emit_gamma(
        br_deep,
        ps[1],
        &[],
        &[d1_a, d1_b],
        std::slice::from_ref(&int_f),
        syn,
    )?;
    b.set_region_results(br_deep, &g1)?;

    let (br_shallow, bsp) = b.create_region(RegionKind::GammaBranch, &[ParamSpec::new(unk_f)])?;
    let (_, _lp_k) = b.emit_load_param(br_shallow, 0, EdgeFact::unknown(), syn)?;
    let (sh_0, _) = b.create_region(RegionKind::GammaBranch, &[])?;
    let (_, c_k1_sh) = b.emit_apply(
        sh_0,
        ApplyTarget::Indirect,
        &[bsp[0], ps[2]],
        std::slice::from_ref(&int_f),
        syn,
    )?;
    b.set_region_results(sh_0, &c_k1_sh)?;
    let (sh_1, _) = b.create_region(RegionKind::GammaBranch, &[])?;
    let (_, c_k2_b) = b.emit_apply(
        sh_1,
        ApplyTarget::Indirect,
        &[k2_v, ps[2], ps[2]],
        std::slice::from_ref(&int_f),
        syn,
    )?;
    b.set_region_results(sh_1, &c_k2_b)?;
    let (_, gs) = b.emit_gamma(
        br_shallow,
        ps[1],
        &[],
        &[sh_0, sh_1],
        std::slice::from_ref(&int_f),
        syn,
    )?;
    b.set_region_results(br_shallow, &gs)?;

    let (_, top_g) = b.emit_gamma(r0, ps[0], &[k1_v], &[br_deep, br_shallow], &[int_f], syn)?;
    b.set_region_results(r0, &top_g)?;
    let module = b.finish();

    let (_, stats) = assert_contify_contract(
        &module,
        &interner,
        0,
        &[
            vec![EvalVal::Bool(false), EvalVal::Bool(false), EvalVal::Int(6)],
            vec![EvalVal::Bool(false), EvalVal::Bool(true), EvalVal::Int(6)],
            vec![EvalVal::Bool(true), EvalVal::Bool(false), EvalVal::Int(6)],
            vec![EvalVal::Bool(true), EvalVal::Bool(true), EvalVal::Int(6)],
        ],
    )?;
    assert_eq!(stats.lambdas_contified, 3);
    assert_eq!(stats.single_call_inlined, 1);
    assert_eq!(stats.join_points_lowered, 2);
    Ok(())
}
