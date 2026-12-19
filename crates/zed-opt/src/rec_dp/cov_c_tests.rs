//! Focused coverage and JIT-parity tests for `mod.rs`, `emit.rs`,
//! `lower_1d.rs`, `lower_matrix.rs`, and `lower_nd.rs` (3D double-unanchored &
//! mixed-`sigma` `Phi(p)` wavefronts, transactional rollback, `Em` latching,
//! and fail-closed malformed-plan guards).

use zed_intern::{Interner, SymId};
use zed_zir::{
    ApplyTarget, ConstId, FuncId, IdSpan, ModuleBuilder, Node, NodeId, NodeKind, ParamSpec, PrimOp,
    RegionId, RegionKind, ValueId, ZirError, ZirModule, ZirType,
};

use super::affine_wf::solve_affine_wavefront;
use super::analyze::{DimPlan, DpMode, ElseKind, MatrixPlan, RecDpPlan};
use super::emit::{CallImpl, Em, clone_body, int_fact, param_map};
use super::lower_1d::{attach_ring_plan, lower_rolling};
use super::lower_matrix::lower_matrix;
use super::lower_nd::{Bounds, SlabReads, emit_phi, lower_slab};
use super::lower_tests::{Res, assert_jit_eq, b_f, call_self, emit_if, i_f, int_c, shift, sp};
use super::{RecDpConfig, RecDpError, RecDpStats, emit_in_domain, lower_plan, rec_dp_module};

fn build_3d_double_unanchored_and_mixed_phi(
    b: &mut ModuleBuilder,
    it: &mut Interner,
) -> Result<(SymId, SymId), Box<dyn std::error::Error>> {
    let ps3 = [
        ParamSpec::named(it.intern("i"), i_f()),
        ParamSpec::named(it.intern("j"), i_f()),
        ParamSpec::named(it.intern("k"), i_f()),
    ];
    // 1. `i <= 0` anchored, BOTH `j` and `k` unanchored (`Some(prev) => em.and(...)` in `SlabReads`).
    let s1 = it.intern("skew3_two_unanchored");
    let (f1, r1, p1) = b.begin_function(s1, &ps3, true, sp())?;
    let z1 = int_c(b, r1, 0)?;
    let le0 = b.emit_prim(r1, PrimOp::Le, &[p1[0], z1], b_f(), sp())?.1;
    let res1 = emit_if(
        b,
        r1,
        le0,
        |b, r| {
            let d = b.emit_prim(r, PrimOp::Sub, &[p1[1], p1[2]], i_f(), sp())?.1;
            shift(b, r, d, PrimOp::Add, 10)
        },
        |b, r| {
            let im1 = shift(b, r, p1[0], PrimOp::Sub, 1)?;
            let jp1 = shift(b, r, p1[1], PrimOp::Add, 1)?;
            let km1 = shift(b, r, p1[2], PrimOp::Sub, 1)?;
            let a = call_self(b, r, f1, &[im1, jp1, km1])?;
            let c = call_self(b, r, f1, &[im1, p1[1], p1[2]])?;
            Ok(b.emit_prim(r, PrimOp::Add, &[a, c], i_f(), sp())?.1)
        },
    )?;
    b.set_region_results(r1, &[res1])?;

    // 2. `i >= 3` anchored (`sigma = -1`) + `j <= 0` anchored (`sigma = +1`), `k` unanchored (`emit_phi`).
    let s2 = it.intern("mix3_phi");
    let (f2, r2, p2) = b.begin_function(s2, &ps3, true, sp())?;
    let (c3, c0) = (int_c(b, r2, 3)?, int_c(b, r2, 0)?);
    let ge3 = b.emit_prim(r2, PrimOp::Ge, &[p2[0], c3], b_f(), sp())?.1;
    let jle0 = b.emit_prim(r2, PrimOp::Le, &[p2[1], c0], b_f(), sp())?.1;
    let base = b.emit_prim(r2, PrimOp::Or, &[ge3, jle0], b_f(), sp())?.1;
    let res2 = emit_if(
        b,
        r2,
        base,
        |b, r| shift(b, r, p2[2], PrimOp::Add, 5),
        |b, r| {
            let ip1 = shift(b, r, p2[0], PrimOp::Add, 1)?;
            let jm1 = shift(b, r, p2[1], PrimOp::Sub, 1)?;
            let kp1 = shift(b, r, p2[2], PrimOp::Add, 1)?;
            let a = call_self(b, r, f2, &[ip1, jm1, kp1])?;
            let c = call_self(b, r, f2, &[ip1, p2[1], p2[2]])?;
            Ok(b.emit_prim(r, PrimOp::Add, &[a, c], i_f(), sp())?.1)
        },
    )?;
    b.set_region_results(r2, &[res2])?;
    Ok((s1, s2))
}

#[test]
fn slab_3d_double_unanchored_and_mixed_sigma_phi_match_jit() -> Res {
    let mut it = Interner::new();
    let mut b = ModuleBuilder::new();
    let (s1, s2) = build_3d_double_unanchored_and_mixed_phi(&mut b, &mut it)?;
    let before = b.finish();
    let mut after = before.clone();
    let st = rec_dp_module(&mut after, &it, &RecDpConfig::default())?;
    assert_eq!((st.wavefront_lowered, st.plans_attached), (2, 2));
    assert_jit_eq(&before, &after, &it, s1, &[3, -1, 2])?;
    assert_jit_eq(&before, &after, &it, s1, &[-1, 4, 5])?;
    assert_jit_eq(&before, &after, &it, s2, &[1, 2, -3])?;
    assert_jit_eq(&before, &after, &it, s2, &[4, 2, 1])?;
    Ok(())
}

#[test]
fn rec_dp_module_rolls_back_on_validation_failure() -> Res {
    let mut it = Interner::new();
    let mut b = ModuleBuilder::new();
    let ps1 = [ParamSpec::named(it.intern("n"), i_f())];
    let (fid, r0, p) = b.begin_function(it.intern("fib_rb"), &ps1, true, sp())?;
    let c1 = int_c(&mut b, r0, 1)?;
    let le1 = b.emit_prim(r0, PrimOp::Le, &[p[0], c1], b_f(), sp())?.1;
    let res = emit_if(
        &mut b,
        r0,
        le1,
        |_, _| Ok(p[0]),
        |b, r| {
            let (s1, s2) = (
                shift(b, r, p[0], PrimOp::Sub, 1)?,
                shift(b, r, p[0], PrimOp::Sub, 2)?,
            );
            let (v1, v2) = (call_self(b, r, fid, &[s1])?, call_self(b, r, fid, &[s2])?);
            Ok(b.emit_prim(r, PrimOp::Add, &[v1, v2], i_f(), sp())?.1)
        },
    )?;
    b.set_region_results(r0, &[res])?;
    let mut m = b.finish();
    m.entry = Some(FuncId(999));
    let snapshot = m.clone();
    let err = rec_dp_module(&mut m, &it, &RecDpConfig::default());
    assert!(matches!(
        err,
        Err(RecDpError::InvalidZir(ZirError::FuncOutOfBounds { .. }))
    ));
    assert_eq!(m, snapshot);
    Ok(())
}

fn sample_plan(func: FuncId, body: RegionId) -> RecDpPlan {
    let deps = vec![vec![1]];
    let shape = solve_affine_wavefront(1, &deps).expect("1d shape");
    RecDpPlan {
        func,
        body,
        calls: Vec::new(),
        deps,
        dims: vec![DimPlan {
            param: 0,
            sigma: 1,
            anchor: Some(0),
            max_lag: 1,
        }],
        shape,
        mode: DpMode::Rolling,
        else_kind: ElseKind::BaseDirect,
        result_fact: int_fact(),
    }
}

#[test]
fn emitter_latch_select_and_attach_guards() -> Res {
    let mut it = Interner::new();
    let sym = it.intern("em_fn");

    let mut b1 = ModuleBuilder::new();
    let mut em1 = Em::new(&mut b1, sp());
    let _ = em1.int(RegionId(999), 1);
    let _ = em1.int(RegionId(999), 2);
    assert!(matches!(em1.finish(()), Err(RecDpError::InvalidZir(_))));

    let mut b2 = ModuleBuilder::new();
    let mut em2 = Em::new(&mut b2, sp());
    em2.fail();
    em2.fail();
    assert_eq!(em2.finish(()), Err(RecDpError::Malformed));

    let mut b3 = ModuleBuilder::new();
    let (r3, _) = b3.create_region(RegionKind::Function, &[])?;
    let mut em3 = Em::new(&mut b3, sp());
    let bt = em3.bool_const(r3, true);
    let v0 = em3.int(r3, 7);
    assert!(
        em3.select(r3, bt, &[v0], 0..4, |_, _, _| Vec::new())
            .is_empty()
    );
    assert_eq!(em3.finish(()), Err(RecDpError::Malformed));

    let mut b4 = ModuleBuilder::new();
    let (r4, _) = b4.create_region(RegionKind::Function, &[])?;
    let mut em4 = Em::new(&mut b4, sp());
    let bt4 = em4.bool_const(r4, true);
    let v4 = em4.int(r4, 7);
    let _ = em4.select(r4, bt4, &[v4], 0..1, |_, _, _| Vec::new());
    assert!(!attach_ring_plan(
        &mut em4,
        (sym, ZirType::Int),
        (0, 2),
        None,
        &it
    ));
    assert_eq!(em4.finish(()), Err(RecDpError::Malformed));
    Ok(())
}

#[test]
fn emit_in_domain_and_lower_plan_malformed_guards() -> Res {
    let mut it = Interner::new();
    let mut b = ModuleBuilder::new();
    let sym = it.intern("em_fn");
    let (fid, body, ps) =
        b.begin_function(sym, &[ParamSpec::named(it.intern("n"), i_f())], true, sp())?;
    b.set_region_results(body, &[ps[0]])?;
    let src = b.finish();

    let mut plan = sample_plan(fid, body);
    plan.dims[0].param = 99;
    assert_eq!(param_map(&plan, &[ps[0]], &[ps[0]]), vec![ps[0]]);

    let mut b5 = ModuleBuilder::new();
    let (r5, _) = b5.create_region(RegionKind::Function, &[])?;
    let mut em5 = Em::new(&mut b5, sp());
    let _ = emit_in_domain(&mut em5, r5, &plan, &[]);
    assert_eq!(em5.finish(()), Err(RecDpError::Malformed));

    let mut m_empty_p = sample_plan(fid, body);
    m_empty_p.dims.clear();
    m_empty_p.mode = DpMode::Matrix(MatrixPlan {
        coeffs: vec![1],
        constant: 0,
        n0: 1,
    });
    let mut em5b = Em::new(&mut b5, sp());
    let _ = emit_in_domain(&mut em5b, r5, &m_empty_p, &[]);
    assert_eq!(em5b.finish(()), Err(RecDpError::Malformed));

    let mut unanch = sample_plan(fid, body);
    unanch.dims[0].anchor = None;
    let mut em5c = Em::new(&mut b5, sp());
    let _ = emit_in_domain(&mut em5c, r5, &unanch, &[ps[0]]);
    assert!(em5c.finish(()).is_ok());

    let mut st = RecDpStats::default();
    assert_eq!(
        lower_plan(&src, &mut b5, &plan, &it, &mut st),
        Err(RecDpError::Malformed)
    );
    let mut bad_fn = sample_plan(FuncId(99), body);
    assert_eq!(
        lower_plan(&src, &mut b5, &bad_fn, &it, &mut st),
        Err(RecDpError::Malformed)
    );
    bad_fn.func = fid;
    bad_fn.body = RegionId(99);
    assert!(matches!(
        lower_plan(&src, &mut b5, &bad_fn, &it, &mut st),
        Err(RecDpError::InvalidZir(_))
    ));
    Ok(())
}

fn check_clone_fails(src: &ZirModule, plan: &RecDpPlan, params: &[ValueId], calls: &CallImpl<'_>) {
    let mut dst_b = ModuleBuilder::new();
    let (dst_r, _) = dst_b
        .create_region(RegionKind::Function, &[])
        .expect("dst region");
    let mut em = Em::new(&mut dst_b, sp());
    let _ = clone_body(src, &mut em, plan, dst_r, params, calls);
    assert_eq!(em.finish(()), Err(RecDpError::Malformed));
}

#[test]
fn cloner_fails_closed_on_malformed_zir_nodes() -> Res {
    let mut it = Interner::new();
    let mut b = ModuleBuilder::new();
    let (fid, body, ps) =
        b.begin_function(it.intern("cl_fn"), &[ParamSpec::new(i_f())], true, sp())?;
    let (_, lp) = b.emit_load_param(body, 0, i_f(), sp())?;
    let (call_nid, couts) = b.emit_apply(body, ApplyTarget::Direct(fid), &[lp], &[i_f()], sp())?;
    b.set_region_results(body, &couts)?;
    let base = b.finish();
    let plan = sample_plan(fid, body);

    // 1. OOB body region, 2. Empty results, 3. Unregistered direct `Apply`, 4. OOB root `LoadParam`.
    check_clone_fails(
        &base,
        &sample_plan(fid, RegionId(99)),
        &ps,
        &CallImpl::Dummy(0),
    );
    let mut empty_res = base.clone();
    empty_res
        .regions
        .get_mut(body)
        .expect("body")
        .results
        .clear();
    check_clone_fails(&empty_res, &plan, &ps, &CallImpl::Dummy(0));
    check_clone_fails(&base, &plan, &ps, &CallImpl::Dummy(0));
    check_clone_fails(&base, &plan, &[], &CallImpl::Dummy(0));

    // 5. Insufficient `CallImpl::Registers`.
    let mut reg_plan = plan.clone();
    reg_plan.calls = vec![(call_nid, 0)];
    check_clone_fails(&base, &reg_plan, &ps, &CallImpl::Registers(&[]));

    // 6. Invalid `ConstId`, 0-input `Gamma`, and disallowed `ApplyTarget::Indirect`.
    for kind in [
        NodeKind::Const(ConstId(999)),
        NodeKind::Gamma {
            branches: IdSpan::EMPTY,
        },
        NodeKind::Apply {
            target: ApplyTarget::Indirect,
        },
    ] {
        let mut m = base.clone();
        let nid = m.nodes.push(Node {
            region: body,
            kind,
            inputs: IdSpan::EMPTY,
            outputs: IdSpan::EMPTY,
        });
        m.node_spans.push(sp());
        m.regions.get_mut(body).expect("body").nodes = vec![nid];
        check_clone_fails(&m, &plan, &ps, &CallImpl::Dummy(0));
    }

    // 7. Missing node ID in region and missing child region in `Gamma`.
    let mut bad_nid_m = base.clone();
    bad_nid_m.regions.get_mut(body).expect("body").nodes = vec![NodeId(999)];
    check_clone_fails(&bad_nid_m, &plan, &ps, &CallImpl::Dummy(0));

    let mut bad_child_m = base;
    bad_child_m.region_pool.push(RegionId(999));
    let gnid = bad_child_m.nodes.push(Node {
        region: body,
        kind: NodeKind::Gamma {
            branches: IdSpan::new(0, 1),
        },
        inputs: IdSpan::EMPTY,
        outputs: IdSpan::EMPTY,
    });
    bad_child_m.node_spans.push(sp());
    bad_child_m.regions.get_mut(body).expect("body").nodes = vec![gnid];
    check_clone_fails(&bad_child_m, &plan, &ps, &CallImpl::Dummy(0));
    Ok(())
}

fn run_malformed(f: impl FnOnce(&mut Em<'_>, RegionId)) {
    let mut mb = ModuleBuilder::new();
    let (r, _) = mb.create_region(RegionKind::Function, &[]).expect("reg");
    let mut em = Em::new(&mut mb, sp());
    f(&mut em, r);
    assert_eq!(em.finish(()), Err(RecDpError::Malformed));
}

#[test]
fn rolling_and_matrix_lowerers_fail_closed_on_malformed_plans() -> Res {
    let mut it = Interner::new();
    let mut b = ModuleBuilder::new();
    let (fid, body, ps) =
        b.begin_function(it.intern("ml_1d"), &[ParamSpec::new(i_f())], true, sp())?;
    b.set_region_results(body, &[ps[0]])?;
    let src = b.finish();
    let base = sample_plan(fid, body);

    run_malformed(|em, r| {
        let _ = lower_rolling(&src, em, &base, (r, &ps, &[]), &it);
    });
    let mut no_anch = base.clone();
    no_anch.dims[0].anchor = None;
    run_malformed(|em, r| {
        let _ = lower_rolling(&src, em, &no_anch, (r, &ps, &ps), &it);
    });
    let mut bad_f = base.clone();
    bad_f.func = FuncId(99);
    run_malformed(|em, r| {
        let _ = lower_rolling(&src, em, &bad_f, (r, &ps, &ps), &it);
    });

    let m_empty = MatrixPlan {
        coeffs: Vec::new(),
        constant: 0,
        n0: 1,
    };
    run_malformed(|em, r| {
        let _ = lower_matrix(&src, em, &base, &m_empty, (r, &ps, &ps));
    });
    let m_ovf = MatrixPlan {
        coeffs: vec![1],
        constant: 0,
        n0: i64::MIN,
    };
    run_malformed(|em, r| {
        let _ = lower_matrix(&src, em, &base, &m_ovf, (r, &ps, &ps));
    });
    Ok(())
}

#[test]
fn slab_lowerer_and_reads_fail_closed_on_malformed_plans() -> Res {
    let mut it = Interner::new();
    let mut b = ModuleBuilder::new();
    let (fid, body, ps) =
        b.begin_function(it.intern("ml_nd"), &[ParamSpec::new(i_f())], true, sp())?;
    b.set_region_results(body, &[ps[0]])?;
    let src = b.finish();
    let base = sample_plan(fid, body);

    run_malformed(|em, r| {
        let _ = lower_slab(&src, em, &base, (r, &ps, &ps), &it);
    });
    let mut slab_zero = base.clone();
    slab_zero.dims.push(slab_zero.dims[0]);
    slab_zero.dims[0].max_lag = 0;
    let p2 = [ps[0], ps[0]];
    run_malformed(|em, r| {
        let _ = lower_slab(&src, em, &slab_zero, (r, &ps, &p2), &it);
    });
    let mut slab_bad_f = base.clone();
    slab_bad_f.dims.push(slab_bad_f.dims[0]);
    slab_bad_f.deps = vec![vec![1, 0]];
    slab_bad_f.shape = solve_affine_wavefront(2, &slab_bad_f.deps).expect("2d");
    slab_bad_f.func = FuncId(99);
    run_malformed(|em, r| {
        let _ = lower_slab(&src, em, &slab_bad_f, (r, &ps, &p2), &it);
    });
    let mut no_anch = base;
    no_anch.dims[0].anchor = None;
    run_malformed(|em, r| {
        let _ = emit_phi(em, r, &no_anch, &ps);
    });
    let bounds = Bounds {
        lo: vec![ps[0], ps[0]],
        hi: vec![ps[0], ps[0]],
        stride: vec![ps[0], ps[0]],
        slab_len: ps[0],
    };
    let reads = SlabReads {
        plan: &slab_bad_f,
        cur: ps[0],
        prev: &[],
        off: ps[0],
        deltas: &[ps[0]],
        q: &p2,
        bounds: &bounds,
        dummy: 0,
    };
    run_malformed(|em, r| {
        let _ = reads.emit_read(em, r, 99);
    });
    run_malformed(|em, r| {
        let _ = reads.emit_read(em, r, 0);
    });
    Ok(())
}

pub(super) fn push_1d_gt(
    b: &mut ModuleBuilder,
    r: RegionId,
    vs: [ValueId; 3],
    tb: RegionId,
) -> Result<ValueId, Box<dyn std::error::Error>> {
    let [pred, lo, arr] = vs;
    let af = zed_zir::EdgeFact::typed(ZirType::Array(Box::new(ZirType::Int)));
    let (ez, ezp) = b.create_region(RegionKind::GammaBranch, &[ParamSpec::new(af.clone())])?;
    b.set_region_results(ez, &[ezp[0]])?;
    let (er, erp) = b.create_region(RegionKind::GammaBranch, &[ParamSpec::new(af.clone())])?;
    let to = b
        .emit_theta(er, tb, &[lo, erp[0]], &[i_f(), af.clone()], sp())?
        .1;
    b.set_region_results(er, &[to[1]])?;
    Ok(b.emit_gamma(r, pred, &[arr], &[ez, er], &[af], sp())?.1[0])
}

pub(super) fn push_r2_pre(
    b: &mut ModuleBuilder,
    body: RegionId,
    vs: [ValueId; 3],
    mode: u8,
) -> Result<ValueId, Box<dyn std::error::Error>> {
    let [n, c0, c1] = vs;
    let af = zed_zir::EdgeFact::typed(ZirType::Array(Box::new(ZirType::Int)));
    let pair = if mode == 1 { [c1, n] } else { [n, c1] };
    let st = b.emit_prim(body, PrimOp::Add, &pair, i_f(), sp())?.1;
    let mk = b
        .emit_prim(body, PrimOp::ArrayMake, &[], af.clone(), sp())?
        .1;
    let (tb, tbp) = b.create_region(
        RegionKind::ThetaBody,
        &[ParamSpec::new(i_f()), ParamSpec::new(af.clone())],
    )?;
    let nxt = b.emit_prim(tb, PrimOp::Add, &[tbp[0], c1], i_f(), sp())?.1;
    let cond = b.emit_prim(tb, PrimOp::Lt, &[nxt, st], b_f(), sp())?.1;
    let push = b
        .emit_prim(tb, PrimOp::ArrayPush, &[tbp[1], c0], af, sp())?
        .1;
    b.set_region_results(tb, &[cond, nxt, push])?;
    let st2 = b.emit_prim(body, PrimOp::Add, &pair, i_f(), sp())?.1;
    let gp = match mode {
        0 => b.emit_prim(body, PrimOp::Lt, &[c0, st2], b_f(), sp())?.1,
        2 => b.emit_prim(body, PrimOp::Ge, &[st2, c0], b_f(), sp())?.1,
        _ => b.emit_prim(body, PrimOp::Le, &[c1, st2], b_f(), sp())?.1,
    };
    push_1d_gt(b, body, [gp, c0, mk], tb)
}
