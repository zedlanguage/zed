//! Wave P4A: Certified multi-branch (`Gamma` / `ElseHandle`) Return SROA,
//! closed-world isolation, fail-closed `zed-verify` controls, and Core-0 PMU scaling.

#![forbid(unsafe_code)]

use std::error::Error;
use std::hint::black_box;
use std::sync::Mutex;

use zed_benchkit::{
    BenchError, BytesExpectation, CountingAllocator, PREFERRED_RATIO, WorkExpectation,
    check_scaling, check_scaling_fresh,
};
use zed_codegen::{JitConfig, JitModule, OptLevel};
use zed_intern::Interner;
use zed_num::Int;
use zed_opt::{InterprocSroaConfig, sroa_interproc_aggregates};
use zed_rt::RtContext;
use zed_span::Span;
use zed_verify::{
    Grade, InterprocSroaCertError, InterprocSroaEntry, InterprocSroaEntryKind, SroaAggShape,
    build_interproc_sroa_cert, verify_interproc_sroa_cert, verify_interproc_sroa_cert_with_mode,
};
use zed_zir::{
    ApplyTarget, ConstVal, EdgeFact, ElseArm, FuncId, ModuleBuilder, ParamSpec, PrimOp, RegionId,
    RegionKind, ValueId, ZirAdKind, ZirAdSite, ZirFfiPrim, ZirForeignImport, ZirLinalgOp,
    ZirLinalgTag, ZirModule, ZirType, plan_module_rc, validate_module, verify_rc_balance,
};
#[global_allocator]
static ALLOC: CountingAllocator = CountingAllocator;
static SERIAL: Mutex<()> = Mutex::new(());
type Res<T = ()> = Result<T, Box<dyn Error>>;
type B = ModuleBuilder;
type R = RegionId;
type V = ValueId;
fn fi() -> EdgeFact {
    EdgeFact::typed(ZirType::Int)
}
fn fb() -> EdgeFact {
    EdgeFact::typed(ZirType::Bool)
}
fn ft2() -> EdgeFact {
    EdgeFact::typed(ZirType::Tuple(vec![ZirType::Int, ZirType::Int]))
}
fn ci(b: &mut B, r: R, v: i64) -> Res<V> {
    Ok(
        b.emit_const(r, ConstVal::Int(Int::from(v)), fi(), Span::synthetic())?
            .1,
    )
}
fn pr(b: &mut B, r: R, op: PrimOp, ins: &[V], f: EdgeFact) -> Res<V> {
    Ok(b.emit_prim(r, op, ins, f, Span::synthetic())?.1)
}
fn t2_br(b: &mut B, f: impl FnOnce(&mut B, R, V) -> Res<(V, V)>) -> Res<R> {
    let (r, ps) = b.create_region(RegionKind::GammaBranch, &[ParamSpec::new(fi())])?;
    let (a, c) = f(b, r, ps[0])?;
    let t = pr(b, r, PrimOp::TupleMake, &[a, c], ft2())?;
    b.set_region_results(r, &[t])?;
    Ok(r)
}
fn add_main(b: &mut B, i: &mut Interner, cals: &[(FuncId, i64)], entry: bool) -> Res {
    let (mr, _) = b.create_region(RegionKind::Function, &[])?;
    let (mut acc, sp) = (ci(b, mr, 0)?, Span::synthetic());
    for &(cal, arg_v) in cals {
        let a = ci(b, mr, arg_v)?;
        let out = b.emit_apply(mr, ApplyTarget::Direct(cal), &[a], &[ft2()], sp)?;
        let x = pr(b, mr, PrimOp::TupleGet(0), &[out.1[0]], fi())?;
        let y = pr(b, mr, PrimOp::TupleGet(1), &[out.1[0]], fi())?;
        let s = pr(b, mr, PrimOp::Add, &[x, y], fi())?;
        acc = pr(b, mr, PrimOp::Add, &[acc, s], fi())?;
    }
    b.set_region_results(mr, &[acc])?;
    let mid = b.add_function(i.intern("main"), mr, true, sp)?;
    if entry {
        b.set_entry(mid);
    }
    Ok(())
}
fn run_sroa(m: &mut ZirModule, i: &Interner, c: &InterprocSroaConfig) -> Res<bool> {
    Ok(sroa_interproc_aggregates(m, i, c)?.stats.changed())
}
fn jit_cfg() -> JitConfig {
    JitConfig {
        opt_level: OptLevel::Fast,
        enable_proof_opts: true,
        ..JitConfig::default()
    }
}
fn build_nested_gamma(i: &mut Interner, exp: bool, entry: bool) -> Res<(ZirModule, FuncId)> {
    let (mut b, sp) = (B::new(), Span::synthetic());
    let (cr, cps) = b.create_region(RegionKind::Function, &[ParamSpec::new(fi())])?;
    let c0 = ci(&mut b, cr, 0)?;
    let cond0 = pr(&mut b, cr, PrimOp::Le, &[cps[0], c0], fb())?;
    let (be, bps) = b.create_region(RegionKind::GammaBranch, &[ParamSpec::new(fi())])?;
    let c128 = ci(&mut b, be, 128)?;
    let cond1 = pr(&mut b, be, PrimOp::Lt, &[bps[0], c128], fb())?;
    let slow = t2_br(&mut b, |b, r, v| {
        let k = ci(b, r, 128)?;
        Ok((pr(b, r, PrimOp::Add, &[v, k], fi())?, ci(b, r, 2)?))
    })?;
    let fast = t2_br(&mut b, |b, r, v| Ok((v, ci(b, r, 1)?)))?;
    let ig = b.emit_gamma(be, cond1, &[bps[0]], &[slow, fast], &[ft2()], sp)?;
    b.set_region_results(be, &[ig.1[0]])?;
    let bt = t2_br(&mut b, |b, r, _| {
        let z = ci(b, r, 0)?;
        Ok((z, z))
    })?;
    let og = b.emit_gamma(cr, cond0, &[cps[0]], &[be, bt], &[ft2()], sp)?;
    b.set_region_results(cr, &[og.1[0]])?;
    let cal = b.add_function(i.intern("dec_step"), cr, exp, sp)?;
    add_main(&mut b, i, &[(cal, 42), (cal, 200)], entry)?;
    Ok((b.finish(), cal))
}
fn build_else_handle(i: &mut Interner, with_default: bool) -> Res<ZirModule> {
    let (mut b, sp) = (B::new(), Span::synthetic());
    let (cr, cps) = b.create_region(RegionKind::Function, &[ParamSpec::new(fi())])?;
    let (eb, ebp) = b.create_region(RegionKind::ElseBody, &[ParamSpec::new(fi())])?;
    let c1 = ci(&mut b, eb, 1)?;
    let tb = pr(&mut b, eb, PrimOp::TupleMake, &[ebp[0], c1], ft2())?;
    b.set_region_results(eb, &[tb])?;
    let aps = [
        ParamSpec::new(EdgeFact::typed(ZirType::Atom(None))),
        ParamSpec::new(fi()),
    ];
    let mk_h = |b: &mut B, x: i64, y: i64| -> Res<R> {
        let (r, _) = b.create_region(RegionKind::ElseHandler, &aps)?;
        let (vx, vy) = (ci(b, r, x)?, ci(b, r, y)?);
        let t = pr(b, r, PrimOp::TupleMake, &[vx, vy], ft2())?;
        b.set_region_results(r, &[t])?;
        Ok(r)
    };
    let eh = mk_h(&mut b, 9, 1)?;
    let def = if with_default {
        Some(mk_h(&mut b, 1, 9)?)
    } else {
        None
    };
    let arms = [ElseArm {
        atom: i.intern("oob"),
        handler: eh,
    }];
    let res = b.emit_else_handle(cr, eb, &arms, def, &[cps[0]], &[ft2()], sp)?;
    b.set_region_results(cr, &[res.1[0]])?;
    let cal = b.add_function(i.intern("safe_pair"), cr, false, sp)?;
    add_main(&mut b, i, &[(cal, 17)], true)?;
    Ok(b.finish())
}
fn eval_jit_int(m: &ZirModule) -> Res<(i64, u64)> {
    validate_module(m)?;
    let rc = plan_module_rc(m)?;
    verify_rc_balance(m, &rc)?;
    let jit = JitModule::compile(m, &rc, jit_cfg())?;
    let mut ctx = RtContext::default();
    let before = ctx.heap.stats().total_allocs;
    let out = jit.call_func_owned(m.entry.ok_or("entry")?, &mut ctx, &[])?;
    let allocs = ctx.heap.stats().total_allocs.saturating_sub(before);
    let val = out.as_ref(&ctx.heap)?.as_int().ok_or("int")?;
    ctx.heap.release(out)?;
    assert_eq!(ctx.heap.live_objects(), 0);
    Ok((val, allocs))
}
#[test]
fn nested_gamma_and_else_handle_return_sroa_certified_and_zero_alloc() -> Res {
    let _g = SERIAL.lock().unwrap_or_else(|e| e.into_inner());
    let (mut i, rel) = (Interner::new(), InterprocSroaConfig::release());
    let (bg, _) = build_nested_gamma(&mut i, false, true)?;
    let dis = InterprocSroaConfig::disabled();
    let cap1 = InterprocSroaConfig {
        max_fields: 1,
        ..rel
    };
    assert!(!run_sroa(&mut bg.clone(), &i, &dis)? && !run_sroa(&mut bg.clone(), &i, &cap1)?);
    let (vp, ap) = eval_jit_int(&bg)?;
    assert!(vp == 373 && ap >= 2);
    let mut ag = bg.clone();
    let r = sroa_interproc_aggregates(&mut ag, &i, &rel)?;
    assert!(r.stats.returns_scalarized == 1 && r.stats.allocations_eliminated == 3);
    let c = r.cert.as_ref().ok_or("cert")?;
    assert_eq!(
        verify_interproc_sroa_cert(&bg, &ag, &i, c)?.grade,
        Grade::Proved
    );
    assert_eq!(eval_jit_int(&ag)?, (vp, 0));
    for wd in [true, false] {
        let be = build_else_handle(&mut i, wd)?;
        let mut ae = be.clone();
        let re = sroa_interproc_aggregates(&mut ae, &i, &rel)?;
        let ce = re.cert.as_ref().ok_or("c")?;
        assert_eq!(
            verify_interproc_sroa_cert(&be, &ae, &i, ce)?.grade,
            Grade::Proved
        );
        assert_eq!(eval_jit_int(&ae)?, (18, 0));
    }
    Ok(())
}
#[test]
fn closed_world_sibling_helpers_and_hardened_isolation_barriers() -> Res {
    let _g = SERIAL.lock().unwrap_or_else(|e| e.into_inner());
    let (mut i, rel) = (Interner::new(), InterprocSroaConfig::release());
    let cw = InterprocSroaConfig {
        closed_world: true,
        ..rel
    };
    let (before, callee) = build_nested_gamma(&mut i, true, true)?;
    assert!(!run_sroa(&mut before.clone(), &i, &rel)?);
    let mut m_cw = before.clone();
    let c = sroa_interproc_aggregates(&mut m_cw, &i, &cw)?
        .cert
        .ok_or("cw")?;
    let v = verify_interproc_sroa_cert_with_mode(&before, &m_cw, &i, &c, true)?;
    assert_eq!(v.grade, Grade::Proved);
    let iso = verify_interproc_sroa_cert(&before, &m_cw, &i, &c);
    assert!(matches!(
        iso,
        Err(InterprocSroaCertError::IsolationViolation { .. })
    ));
    assert!(!run_sroa(
        &mut build_nested_gamma(&mut i, true, false)?.0,
        &i,
        &cw
    )?);
    for kind in 0..4 {
        let (mut m, _) = build_nested_gamma(&mut i, true, true)?;
        match kind {
            0 => m.linalg_tags.push(ZirLinalgTag {
                func: callee,
                op: ZirLinalgOp::Dot { k: Some(4) },
                layout: None,
                dim_mismatch_atom: i.intern("d"),
                singular_atom: i.intern("s"),
            }),
            1 => m.ad_sites.push(ZirAdSite {
                func: FuncId(1),
                primal_func: callee,
                kind: ZirAdKind::Jvp,
                axis: 0,
                use_reals: false,
                kinks_zero: false,
                checkpoints: None,
                steps: None,
                lowered: false,
            }),
            2 => m.foreign_imports.push(ZirForeignImport {
                func: callee,
                library: "m".into(),
                symbol: "c_dec".into(),
                isolated: false,
                commutes_all: false,
                params: vec![ZirFfiPrim::I64],
                param_consumes: vec![false],
                ret: ZirFfiPrim::I64,
                ret_must_consume: false,
                release_symbol: None,
                lost_atom: u32::MAX,
                signal_atom: u32::MAX,
                exit_atom: u32::MAX,
                none_atom: u32::MAX,
                ret_refinement: None,
            }),
            _ => m.cryptosafe_funcs.push(FuncId(1)),
        }
        assert!(!run_sroa(&mut m, &i, &cw)?);
    }
    Ok(())
}
fn build_gamma_case(i: &mut Interner, mode: u8) -> Res<(ZirModule, FuncId)> {
    let (mut b, sp) = (B::new(), Span::synthetic());
    let (cr, cps) = b.create_region(RegionKind::Function, &[ParamSpec::new(fi())])?;
    let z = ci(&mut b, cr, 0)?;
    let arg_in = if mode == 6 { z } else { cps[0] };
    let cond = pr(&mut b, cr, PrimOp::Gt, &[arg_in, z], fb())?;
    let (b0, p0) = b.create_region(RegionKind::GammaBranch, &[ParamSpec::new(fi())])?;
    let v0 = if mode == 1 {
        b.emit_const(b0, ConstVal::Bool(true), fb(), sp)?.1
    } else {
        p0[0]
    };
    let z0 = ci(&mut b, b0, 0)?;
    let t0 = pr(&mut b, b0, PrimOp::TupleMake, &[v0, z0], ft2())?;
    let (b1, p1) = b.create_region(RegionKind::GammaBranch, &[ParamSpec::new(fi())])?;
    let z1 = ci(&mut b, b1, 0)?;
    let r1v = match mode {
        1 => {
            let sf = EdgeFact::typed(ZirType::Str);
            let sv = b.emit_const(b1, ConstVal::Str("hi".into()), sf, sp)?.1;
            pr(&mut b, b1, PrimOp::TupleMake, &[sv, z1], ft2())?
        }
        2 => pr(&mut b, b1, PrimOp::Add, &[p1[0], z1], fi())?,
        4 => z,
        8 => pr(&mut b, b1, PrimOp::TupleMake, &[z1, p1[0], z1], ft2())?,
        _ => pr(&mut b, b1, PrimOp::TupleMake, &[z1, p1[0]], ft2())?,
    };
    let (r0, r1, gf) = match mode {
        0 => (vec![t0, p0[0]], vec![r1v, z1], vec![ft2(), fi()]),
        5 => (vec![t0, t0], vec![r1v, r1v], vec![ft2(), ft2()]),
        _ => (vec![t0], vec![r1v], vec![ft2()]),
    };
    b.set_region_results(b0, &r0)?;
    b.set_region_results(b1, &r1)?;
    let go = b.emit_gamma(cr, cond, &[arg_in], &[b0, b1], &gf, sp)?.1;
    if mode == 3 {
        let _ = pr(&mut b, cr, PrimOp::TupleGet(0), &[go[0]], fi())?;
    }
    b.set_region_results(cr, &go)?;
    let cal = b.add_function(i.intern(&format!("case_{mode}")), cr, false, sp)?;
    let (mr, _) = b.create_region(RegionKind::Function, &[])?;
    let a = ci(&mut b, mr, 7)?;
    let out = if mode == 6 {
        a
    } else {
        let co = b.emit_apply(mr, ApplyTarget::Direct(cal), &[a], &gf, sp)?.1;
        if mode == 7 {
            co[0]
        } else {
            let g0 = pr(&mut b, mr, PrimOp::TupleGet(0), &[co[0]], fi())?;
            if mode == 0 {
                pr(&mut b, mr, PrimOp::Add, &[g0, co[1]], fi())?
            } else {
                g0
            }
        }
    };
    b.set_region_results(mr, &[out])?;
    let mid = b.add_function(i.intern("main"), mr, true, sp)?;
    b.set_entry(mid);
    Ok((b.finish(), cal))
}
#[test]
fn multiret_negative_controls_multi_output_and_forged_certs() -> Res {
    let _g = SERIAL.lock().unwrap_or_else(|e| e.into_inner());
    let (mut i, rel, sp) = (
        Interner::new(),
        InterprocSroaConfig::release(),
        Span::synthetic(),
    );
    let mut m0 = build_gamma_case(&mut i, 0)?.0;
    assert_eq!(
        sroa_interproc_aggregates(&mut m0, &i, &rel)?
            .stats
            .returns_scalarized,
        1
    );
    for mode in 1..=8 {
        let (mut m, cal) = build_gamma_case(&mut i, mode)?;
        let ch = run_sroa(&mut m, &i, &rel)?;
        assert!(mode == 5 || !ch, "mode {mode} changed");
        let specs: &[(bool, bool)] = match mode {
            2 | 3 | 7 => &[(true, false)],
            6 => &[(false, false), (false, true)],
            _ => &[],
        };
        for &(wc, tp) in specs {
            let mut b = B::new();
            let ps = vec![ParamSpec::new(fi()); 1 + usize::from(tp)];
            let (cr, cps) = b.create_region(RegionKind::Function, &ps)?;
            let z = ci(&mut b, cr, 0)?;
            let res = if tp { vec![cps[0]] } else { vec![cps[0], z] };
            b.set_region_results(cr, &res)?;
            let c = b.add_function(i.intern("cal"), cr, false, sp)?;
            let (mr, _) = b.create_region(RegionKind::Function, &[])?;
            let a = ci(&mut b, mr, 7)?;
            let out = if wc {
                b.emit_apply(mr, ApplyTarget::Direct(c), &[a], &[fi(), fi()], sp)?
                    .1[0]
            } else {
                a
            };
            b.set_region_results(mr, &[out])?;
            let mid = b.add_function(i.intern("main"), mr, true, sp)?;
            b.set_entry(mid);
            let after = b.finish();
            let shape = SroaAggShape::Tuple(2);
            let kind = if tp {
                InterprocSroaEntryKind::Param {
                    param_index: 0,
                    shape,
                }
            } else {
                InterprocSroaEntryKind::Return {
                    result_index: 0,
                    shape,
                }
            };
            let fg = build_interproc_sroa_cert(
                &m,
                &after,
                &i,
                vec![InterprocSroaEntry { func: cal, kind }],
            )?;
            assert!(verify_interproc_sroa_cert(&m, &after, &i, &fg).is_err());
        }
    }
    Ok(())
}
#[test]
fn pmu_scaling_multiret_sroa_verify_and_zero_alloc_jit() -> Res {
    let _g = SERIAL.lock().unwrap_or_else(|e| e.into_inner());
    let cw = InterprocSroaConfig {
        closed_world: true,
        ..InterprocSroaConfig::release()
    };
    let sp = Span::synthetic();
    let gen_n = |n: usize| -> (ZirModule, Interner) {
        let (mut i, mut b, mut cals) = (Interner::new(), B::new(), Vec::with_capacity(n));
        for k in 0..n {
            if let Ok((cr, cps)) = b.create_region(RegionKind::Function, &[ParamSpec::new(fi())])
                && let Ok(c128) = ci(&mut b, cr, 128)
                && let Ok(b0) = t2_br(&mut b, |b, r, v| Ok((v, ci(b, r, 2)?)))
                && let Ok(b1) = t2_br(&mut b, |b, r, v| Ok((v, ci(b, r, 1)?)))
                && let Ok(cond) = pr(&mut b, cr, PrimOp::Lt, &[cps[0], c128], fb())
                && let Ok(g) = b.emit_gamma(cr, cond, &[cps[0]], &[b0, b1], &[ft2()], sp)
                && b.set_region_results(cr, &[g.1[0]]).is_ok()
                && let Ok(fid) = b.add_function(i.intern(&format!("d_{k}")), cr, true, sp)
            {
                cals.push((fid, 42));
            }
        }
        let _ = add_main(&mut b, &mut i, &cals, true);
        (b.finish(), i)
    };
    let run_p = |(mut m, i): (ZirModule, Interner)| {
        let r = sroa_interproc_aggregates(&mut m, &i, &cw).ok();
        black_box(r.map_or(0, |x| x.stats.returns_scalarized))
    };
    let rp = check_scaling_fresh("multiret_sroa_1x_8x", 4, 3, gen_n, run_p)?;
    eprintln!(
        "[pmu] {} {:?} work={:.2}x",
        rp.name, rp.metric, rp.work_ratio
    );
    rp.assert_bytes(BytesExpectation::MustAllocate)?;
    rp.assert_work(WorkExpectation::Linear { min_ratio: 4.0 })?;
    assert!(rp.work_ratio <= PREFERRED_RATIO);

    let mut i = Interner::new();
    let (mut post, _) = build_nested_gamma(&mut i, true, true)?;
    sroa_interproc_aggregates(&mut post, &i, &cw)?;
    let jit = JitModule::compile(&post, &plan_module_rc(&post)?, jit_cfg())?;
    let entry = post.entry.ok_or("entry")?;
    let mut ctx = RtContext::default();
    let warm = jit.call_func_owned(entry, &mut ctx, &[])?;
    ctx.heap.release(warm)?;
    let a0 = ctx.heap.stats().total_allocs;
    let rj = check_scaling(
        "multiret_post_sroa_jit_0B_64_to_512",
        64,
        3,
        |n| n,
        |&iters| {
            let mut cnt = 0usize;
            for _ in 0..iters {
                if let Ok(v) = jit.call_func_owned(entry, &mut ctx, &[]) {
                    cnt += 1;
                    black_box(&v);
                    let _ = ctx.heap.release(v);
                }
            }
            black_box(cnt)
        },
    )?;
    eprintln!(
        "[pmu] {} {:?} work={:.2}x bytes={}",
        rj.name, rj.metric, rj.work_ratio, rj.bytes_large
    );
    assert_eq!(
        (ctx.heap.stats().total_allocs, ctx.heap.live_objects()),
        (a0, 0)
    );
    rj.assert_bytes(BytesExpectation::ExpectZero)?;
    rj.assert_work(WorkExpectation::Linear { min_ratio: 5.0 })?;
    assert!(rj.work_ratio <= PREFERRED_RATIO);

    let quad = |&n: &usize| {
        let mut s = 0u64;
        for x in 0..n * n {
            s = s.wrapping_add(black_box(x as u64));
        }
        black_box(s)
    };
    let nq = check_scaling("multiret_neg_quad", 256, 3, |n| n, quad);
    assert!(matches!(nq, Err(BenchError::WorkLimitExceeded { .. })));
    let na = check_scaling(
        "multiret_neg_alloc",
        64,
        3,
        |n| n,
        |&n| black_box(vec![1u8; n]),
    )?;
    assert!(matches!(
        na.assert_bytes(BytesExpectation::ExpectZero),
        Err(BenchError::UnexpectedAllocation { .. })
    ));
    Ok(())
}
