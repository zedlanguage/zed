//! Perceus RC soundness and edge-case tests for zero-frame self-tail-call
//! lowering (`R2-04` `tail-codegen`):
//! - Owned struct/record swap with outer heap drops across 50k iterations,
//! - Heap `BigInt` overflow accumulator across 5,000 tail iterations (`live_objects == 0`),
//! - Frame-local borrowed arg replacement, forwarded borrowed params, swapped &
//!   duplicated borrowed args, `static_gamma_branch`, and all-branches-tail-jump `Gamma`.

use std::error::Error;

use zed_codegen::{
    AtomTable, JitConfig, JitModule, OptLevel, analyze_func_tail_calls, analyze_module_opts,
};
use zed_intern::Interner;
use zed_num::Int;
use zed_rt::{RtContext, Word};
use zed_span::{FileId, Span};
use zed_zir::{
    ApplyTarget, ConstVal, DomainSummary, EdgeFact, ElseArm, IntInterval, ModuleBuilder,
    ModuleRcPlan, OwnershipMode, ParamSpec, PrimOp, RegionId, RegionKind, ZirModule, ZirType,
    plan_module_rc,
};

type TestRes = Result<(), Box<dyn Error>>;

fn bounded(lo: i64, hi: i64) -> EdgeFact {
    EdgeFact::typed(ZirType::Int).with_domain(DomainSummary::from_interval(IntInterval::closed(
        Int::from(lo),
        Int::from(hi),
    )))
}

fn compile_zed_src(src: &str) -> Result<(AtomTable, ZirModule, ModuleRcPlan), Box<dyn Error>> {
    let mut interner = Interner::new();
    let atoms = AtomTable::from_interner(&mut interner);
    let (p, r, t) = zed_check::check_module_source(FileId(0), src, &mut interner);
    assert!(p.errors.is_empty(), "parse errors: {:?}", p.errors);
    assert!(!r.has_errors(), "resolve errors: {:?}", r.errors);
    assert!(!t.has_errors(), "type errors: {:?}", t.diags);
    let elab = zed_check::elaborate_unit_checked(&p.arena, &p.top_decls, &r, &t, &interner)?;
    Ok((atoms, elab.module, elab.rc_plan))
}

#[test]
fn tail_rc_owned_swap_outer_drops_bigint_and_borrowed_swaps() -> TestRes {
    // 1. Owned record swap + outer heap string drop before every back-edge jump.
    let src = r#"
struct Boxed { v: int, label: Utf8String }

swap_reuse(n: int, a: Boxed, b: Boxed) -> int = {
    local outer_tmp = "frame-" ++ a.label;
    if n <= 0 {
        a.v + b.v + len(outer_tmp)
    } else {
        local k = len(outer_tmp);
        swap_reuse(n - 1, b with { v = b.v + (k - k) + 1 }, a)
    }
};

bigint_tail(n: int, acc: int) -> int =
    if n <= 0 { acc } else { bigint_tail(n - 1, acc + 1000000000000000000) };

main() -> (int, int) = (
    swap_reuse(50000, Boxed(v: 0, label: "x"), Boxed(v: 0, label: "y")),
    bigint_tail(5000, 9000000000000000000),
);
"#;
    let (atoms, module, rc) = compile_zed_src(src)?;
    let jit = JitModule::compile(
        &module,
        &rc,
        JitConfig {
            atoms,
            ..JitConfig::default()
        },
    )?;
    assert_eq!(jit.opt_stats().tail_calls_lowered, 2);
    let mut rt = RtContext::new(32);
    let out = jit.call_entry(&mut rt)?;
    #[expect(
        unsafe_code,
        reason = "test inspects raw Word returned from call_entry"
    )]
    // SAFETY: `out` was just returned owned in `rt.heap`.
    unsafe {
        assert_eq!(rt.heap.tuple_get(out, 0)?, Word::int(50_007));
        let big_w = rt.heap.tuple_get(out, 1)?;
        let big_str = zed_codegen::rt_cmp::format_word_canonical(&rt, big_w);
        assert_eq!(big_str, "int:5009000000000000000000");
        rt.heap.dec_rc(out)?;
    }
    assert_eq!(rt.heap.live_objects(), 0);

    // 2. Swapped, duplicated, and unchanged Borrowed RC arguments (`f(b, a)`, `f(t, t)`, `f(a, a)`).
    let swap_src = r#"
swap_borrowed(n: int, a: Utf8String, b: Utf8String) -> int =
    if n <= 0 { len(a) * 10 + len(b) } else { swap_borrowed(n - 1, b, a) };

dup_borrowed(n: int, a: Utf8String, b: Utf8String) -> int =
    if n <= 0 { len(a) + len(b) } else {
        local t = "abcd";
        dup_borrowed(n - 1, t, t)
    };

same_borrowed(n: int, a: Utf8String, b: Utf8String) -> int =
    if n <= 0 { len(a) + len(b) } else { same_borrowed(n - 1, a, a) };

main() -> (int, int, int, int) = (
    swap_borrowed(10001, "hi", "world"),
    swap_borrowed(10000, "hi", "world"),
    dup_borrowed(10000, "x", "yy"),
    same_borrowed(10000, "abc", "zzzzz"),
);
"#;
    let (atoms_sw, mod_sw, rc_sw) = compile_zed_src(swap_src)?;
    let jit_sw = JitModule::compile(
        &mod_sw,
        &rc_sw,
        JitConfig {
            atoms: atoms_sw,
            ..JitConfig::default()
        },
    )?;
    assert_eq!(jit_sw.opt_stats().tail_calls_lowered, 3);
    let mut rt_sw = RtContext::new(16);
    let sw_res = jit_sw.call_entry(&mut rt_sw)?;
    #[expect(
        unsafe_code,
        reason = "test inspects raw Word returned from call_entry"
    )]
    // SAFETY: `sw_res` was just returned owned in `rt_sw.heap`.
    unsafe {
        assert_eq!(rt_sw.heap.tuple_get(sw_res, 0)?, Word::int(52));
        assert_eq!(rt_sw.heap.tuple_get(sw_res, 1)?, Word::int(25));
        assert_eq!(rt_sw.heap.tuple_get(sw_res, 2)?, Word::int(8));
        assert_eq!(rt_sw.heap.tuple_get(sw_res, 3)?, Word::int(6));
        rt_sw.heap.dec_rc(sw_res)?;
    }
    assert_eq!(rt_sw.heap.live_objects(), 0);
    Ok(())
}

#[test]
#[expect(unsafe_code, reason = "test exercises unsafe raw-Word RtHeap/JIT APIs")]
fn tail_zir_edge_cases_local_borrow_forwarded_else_static_and_all_tail() -> TestRes {
    // SAFETY: Test operates on live Words allocated in this test's RtHeap.
    unsafe {
        let mut interner = Interner::new();
        let atoms = AtomTable::from_interner(&mut interner);
        let mut b = ModuleBuilder::new();
        let sp = Span::synthetic();
        let str_f = EdgeFact::typed(ZirType::Str);

        // (a) borrow_local(n, s: Borrowed Str): allocates local "local-tmp", tail-calls with it.
        let (f_bl, r_bl, p_bl) = b.begin_function(
            interner.intern("borrow_local"),
            &[
                ParamSpec::new(bounded(0, 100_000)),
                ParamSpec::new(str_f.clone()),
            ],
            true,
            sp,
        )?;
        let (_, z_bl) = b.emit_const(r_bl, ConstVal::Int(Int::from(0)), bounded(0, 0), sp)?;
        let (_, o_bl) = b.emit_const(r_bl, ConstVal::Int(Int::from(1)), bounded(1, 1), sp)?;
        let (_, done_bl) = b.emit_prim(
            r_bl,
            PrimOp::Le,
            &[p_bl[0], z_bl],
            EdgeFact::typed(ZirType::Bool),
            sp,
        )?;
        let (bl_rec, _) = b.create_region(RegionKind::GammaBranch, &[])?;
        let (_, n1_bl) = b.emit_prim(
            bl_rec,
            PrimOp::Sub,
            &[p_bl[0], o_bl],
            bounded(-1, 100_000),
            sp,
        )?;
        let (_, tmp_s) = b.emit_const(
            bl_rec,
            ConstVal::Str("local-tmp".to_owned()),
            str_f.clone(),
            sp,
        )?;
        let (_, call_bl) = b.emit_apply(
            bl_rec,
            ApplyTarget::Direct(f_bl),
            &[n1_bl, tmp_s],
            &[EdgeFact::unknown()],
            sp,
        )?;
        b.set_region_results(bl_rec, &[call_bl[0]])?;
        let (bl_base, _) = b.create_region(RegionKind::GammaBranch, &[])?;
        let (_, slen) = b.emit_prim(
            bl_base,
            PrimOp::ArrayLen,
            &[p_bl[1]],
            EdgeFact::unknown(),
            sp,
        )?;
        b.set_region_results(bl_base, &[slen])?;
        let (_, g_bl) = b.emit_gamma(
            r_bl,
            done_bl,
            &[],
            &[bl_rec, bl_base],
            &[EdgeFact::unknown()],
            sp,
        )?;
        b.set_region_results(r_bl, &[g_bl[0]])?;

        // (b) fwd_borrow(n, s: Borrowed Str): forwards s via Gamma & ElseHandle handler arm.
        let (f_fb, r_fb, p_fb) = b.begin_function(
            interner.intern("fwd_borrow"),
            &[
                ParamSpec::new(bounded(0, 200_000)),
                ParamSpec::new(str_f.clone()),
            ],
            true,
            sp,
        )?;
        let (_, z_fb) = b.emit_const(r_fb, ConstVal::Int(Int::from(0)), bounded(0, 0), sp)?;
        let (_, o_fb) = b.emit_const(r_fb, ConstVal::Int(Int::from(1)), bounded(1, 1), sp)?;
        let (_, done_fb) = b.emit_prim(
            r_fb,
            PrimOp::Le,
            &[p_fb[0], z_fb],
            EdgeFact::typed(ZirType::Bool),
            sp,
        )?;
        let (fb_rec, fb_rec_p) =
            b.create_region(RegionKind::GammaBranch, &[ParamSpec::new(str_f.clone())])?;
        let (eb_body, _) =
            b.create_region(RegionKind::ElseBody, &[ParamSpec::new(str_f.clone())])?;
        let retry_atom = interner.intern("step");
        let (_, eb_a) = b.emit_const(
            eb_body,
            ConstVal::Atom(retry_atom),
            EdgeFact::typed(ZirType::Atom(Some(retry_atom))),
            sp,
        )?;
        b.set_region_results(eb_body, &[eb_a])?;
        let (eb_h, eb_hp) = b.create_region(
            RegionKind::ElseHandler,
            &[
                ParamSpec::new(EdgeFact::typed(ZirType::Atom(Some(retry_atom)))),
                ParamSpec::new(str_f.clone()),
            ],
        )?;
        let (_, n1_fb) = b.emit_prim(
            eb_h,
            PrimOp::Sub,
            &[p_fb[0], o_fb],
            bounded(-1, 200_000),
            sp,
        )?;
        let (_, call_fb) = b.emit_apply(
            eb_h,
            ApplyTarget::Direct(f_fb),
            &[n1_fb, eb_hp[1]],
            &[EdgeFact::unknown()],
            sp,
        )?;
        b.set_region_results(eb_h, &[call_fb[0]])?;
        let (_, e_fb) = b.emit_else_handle(
            fb_rec,
            eb_body,
            &[ElseArm {
                atom: retry_atom,
                handler: eb_h,
            }],
            None,
            &[fb_rec_p[0]],
            &[EdgeFact::unknown()],
            sp,
        )?;
        b.set_region_results(fb_rec, &[e_fb[0]])?;
        let (fb_base, fb_base_p) =
            b.create_region(RegionKind::GammaBranch, &[ParamSpec::new(str_f)])?;
        let (_, fb_len) = b.emit_prim(
            fb_base,
            PrimOp::ArrayLen,
            &[fb_base_p[0]],
            EdgeFact::unknown(),
            sp,
        )?;
        b.set_region_results(fb_base, &[fb_len])?;
        let (_, g_fb) = b.emit_gamma(
            r_fb,
            done_fb,
            &[p_fb[1]],
            &[fb_rec, fb_base],
            &[EdgeFact::unknown()],
            sp,
        )?;
        b.set_region_results(r_fb, &[g_fb[0]])?;

        // (c) static_tail: static_gamma_branch `true` with self-tail-call inside chosen branch.
        let (f_st, r_st, p_st) = b.begin_function(
            interner.intern("static_tail"),
            &[ParamSpec::new(bounded(0, 100))],
            true,
            sp,
        )?;
        let (_, t_c) = b.emit_const(
            r_st,
            ConstVal::Bool(true),
            EdgeFact::typed(ZirType::Bool),
            sp,
        )?;
        let (_, z_st) = b.emit_const(r_st, ConstVal::Int(Int::from(0)), bounded(0, 0), sp)?;
        let (_, o_st) = b.emit_const(r_st, ConstVal::Int(Int::from(1)), bounded(1, 1), sp)?;
        let (_, done_st) = b.emit_prim(
            r_st,
            PrimOp::Le,
            &[p_st[0], z_st],
            EdgeFact::typed(ZirType::Bool),
            sp,
        )?;
        let (st_dead, _) = b.create_region(RegionKind::GammaBranch, &[])?;
        b.set_region_results(st_dead, &[z_st])?;
        let (st_live, _) = b.create_region(RegionKind::GammaBranch, &[])?;
        let (st_rec, _) = b.create_region(RegionKind::GammaBranch, &[])?;
        let (_, st_dec) =
            b.emit_prim(st_rec, PrimOp::Sub, &[p_st[0], o_st], bounded(-1, 100), sp)?;
        let (_, st_call) = b.emit_apply(
            st_rec,
            ApplyTarget::Direct(f_st),
            &[st_dec],
            &[EdgeFact::unknown()],
            sp,
        )?;
        b.set_region_results(st_rec, &[st_call[0]])?;
        let (st_base, _) = b.create_region(RegionKind::GammaBranch, &[])?;
        b.set_region_results(st_base, &[o_st])?;
        let (_, g_st_in) = b.emit_gamma(
            st_live,
            done_st,
            &[],
            &[st_rec, st_base],
            &[EdgeFact::unknown()],
            sp,
        )?;
        b.set_region_results(st_live, &[g_st_in[0]])?;
        let (_, g_st) = b.emit_gamma(
            r_st,
            t_c,
            &[],
            &[st_dead, st_live],
            &[EdgeFact::unknown()],
            sp,
        )?;
        b.set_region_results(r_st, &[g_st[0]])?;

        // (d) all_tail: both branches of Gamma tail-jump (covers lazy merge = None & static tail jump!).
        let (f_at, r_at, p_at) = b.begin_function(
            interner.intern("all_tail"),
            &[ParamSpec::new(bounded(0, 10))],
            true,
            sp,
        )?;
        let (_, at_c) = b.emit_const(
            r_at,
            ConstVal::Bool(false),
            EdgeFact::typed(ZirType::Bool),
            sp,
        )?;
        let (at_0, _) = b.create_region(RegionKind::GammaBranch, &[])?;
        let (_, at_c0) = b.emit_apply(
            at_0,
            ApplyTarget::Direct(f_at),
            &[p_at[0]],
            &[EdgeFact::unknown()],
            sp,
        )?;
        b.set_region_results(at_0, &[at_c0[0]])?;
        let (at_1, _) = b.create_region(RegionKind::GammaBranch, &[])?;
        let (_, at_c1) = b.emit_apply(
            at_1,
            ApplyTarget::Direct(f_at),
            &[p_at[0]],
            &[EdgeFact::unknown()],
            sp,
        )?;
        b.set_region_results(at_1, &[at_c1[0]])?;
        let (_, g_at) = b.emit_gamma(r_at, at_c, &[], &[at_0, at_1], &[EdgeFact::unknown()], sp)?;
        b.set_region_results(r_at, &[g_at[0]])?;

        // (e) all_switch_tail: collapsed 4-arm switch with keys [0, 7, 14] (span=15 <= 16)
        let (f_sw, r_sw, p_sw) = b.begin_function(
            interner.intern("all_switch_tail"),
            &[ParamSpec::new(bounded(0, 20))],
            true,
            sp,
        )?;
        let mut cur_r = r_sw;
        let mut pending = Vec::new();
        for k in [0_i64, 7, 14] {
            let (_, ck) = b.emit_const(cur_r, ConstVal::Int(Int::from(k)), bounded(k, k), sp)?;
            let (_, eq) = b.emit_prim(
                cur_r,
                PrimOp::Eq,
                &[p_sw[0], ck],
                EdgeFact::typed(ZirType::Bool),
                sp,
            )?;
            let (th, _) = b.create_region(RegionKind::GammaBranch, &[])?;
            let (_, tc) = b.emit_apply(
                th,
                ApplyTarget::Direct(f_sw),
                &[p_sw[0]],
                &[EdgeFact::unknown()],
                sp,
            )?;
            b.set_region_results(th, &[tc[0]])?;
            let (el, _) = b.create_region(RegionKind::GammaBranch, &[])?;
            pending.push((cur_r, eq, el, th));
            cur_r = el;
        }
        let (_, def_c) = b.emit_apply(
            cur_r,
            ApplyTarget::Direct(f_sw),
            &[p_sw[0]],
            &[EdgeFact::unknown()],
            sp,
        )?;
        let mut cur_v = def_c[0];
        while let Some((ow, eq, el, th)) = pending.pop() {
            b.set_region_results(el, &[cur_v])?;
            cur_v = b
                .emit_gamma(ow, eq, &[], &[el, th], &[EdgeFact::unknown()], sp)?
                .1[0];
        }
        b.set_region_results(r_sw, &[cur_v])?;

        let m = b.finish();
        let rc = plan_module_rc(&m)?;
        let opt = analyze_module_opts(&m, &rc, true);
        assert_eq!(rc.func_params(f_bl)[1], OwnershipMode::Borrowed);
        assert_eq!(
            analyze_func_tail_calls(&m, &rc, &opt, f_bl, r_bl).tail_call_count(),
            1
        );
        assert_eq!(
            analyze_func_tail_calls(&m, &rc, &opt, f_fb, r_fb).tail_call_count(),
            1
        );
        assert_eq!(
            analyze_func_tail_calls(&m, &rc, &opt, f_st, r_st).tail_call_count(),
            1
        );
        assert_eq!(
            analyze_func_tail_calls(&m, &rc, &opt, f_sw, r_sw).tail_call_count(),
            4
        );
        let mut rc_dup = rc.clone();
        if let Some(rp) = rc_dup.regions.get_mut(r_bl) {
            rp.exit_ops.push(zed_zir::RcOp::Dup(p_bl[1]));
        }
        assert!(analyze_func_tail_calls(&m, &rc_dup, &opt, f_bl, r_bl).is_empty());
        assert!(analyze_func_tail_calls(&m, &rc, &opt, f_st, RegionId(9999)).is_empty());

        for enable_proof_opts in [true, false] {
            let jit = JitModule::compile(
                &m,
                &rc,
                JitConfig {
                    opt_level: OptLevel::Fast,
                    enable_proof_opts,
                    atoms,
                },
            )?;
            let mut rt = RtContext::new(8);
            let s = rt.heap.alloc_rope_str("hello")?;
            assert_eq!(
                jit.call_func(f_bl, &mut rt, &[Word::int(0), s])?,
                Word::int(5)
            );
            assert_eq!(
                jit.call_func(f_bl, &mut rt, &[Word::int(3), s])?,
                Word::int(9)
            );
            assert_eq!(
                jit.call_func(f_bl, &mut rt, &[Word::int(50_000), s])?,
                Word::int(9)
            );
            assert_eq!(
                jit.call_func(f_fb, &mut rt, &[Word::int(100_000), s])?,
                Word::int(5)
            );
            assert_eq!(
                jit.call_func(f_st, &mut rt, &[Word::int(25)])?,
                Word::int(1)
            );
            rt.heap.dec_rc(s)?;
            assert_eq!(rt.heap.live_objects(), 0);
        }
        Ok(())
    }
}
