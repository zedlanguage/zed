//! Certified `RegionArena` Cranelift codegen soundness, poisoned-heap, fail-closed,
//! and 4-way differential parity (`zed-kernel == Pre-PE JIT == Post-PE JIT == AOT ELF < 1 MB`)
//! test suite (`UMP-3B-WIRE`).

#![forbid(unsafe_code)]

use std::error::Error;
use std::fs;
use std::process::Command;

use zed_codegen::{
    AotConfig, AotOutputMode, AtomTable, COMPILER_SYMBOL_DENYLIST, JitConfig, JitModule,
    LinkConfig, OptLevel, check_standalone_elf, dump_module_clif,
    dump_module_clif_with_share_roots, emit_module_object, link_executable,
};
use zed_intern::Interner;
use zed_num::Int;
use zed_rt::{RtContext, Word};
use zed_span::{SourceMap, Span};
use zed_zir::{
    ApplyTarget, ConstVal, DomainSummary, EdgeFact, IntInterval, ModuleBuilder, ParamSpec, PrimOp,
    RegionKind, ShareRoots, ZirModule, ZirType, plan_module_rc,
};

type TestRes = Result<(), Box<dyn Error>>;

fn i64_f() -> EdgeFact {
    EdgeFact::typed(ZirType::Int).with_domain(DomainSummary::from_interval(IntInterval::closed(
        Int::from(-10_000),
        Int::from(100_000),
    )))
}

fn arr_i64_f() -> EdgeFact {
    EdgeFact::typed(ZirType::Array(Box::new(ZirType::Int)))
}

fn tup_arr_i64_f() -> EdgeFact {
    EdgeFact::typed(ZirType::Tuple(vec![
        ZirType::Array(Box::new(ZirType::Int)),
        ZirType::Int,
    ]))
}

fn ps(fact: EdgeFact) -> ParamSpec {
    ParamSpec { name: None, fact }
}

fn tup_ii_f() -> EdgeFact {
    EdgeFact::typed(ZirType::Tuple(vec![ZirType::Int, ZirType::Int]))
}

fn build_loop_and_else_arena_module(iters: i64) -> Result<ZirModule, Box<dyn Error>> {
    let sp = Span::synthetic();
    let mut it = Interner::new();
    let f_main = it.intern("main");
    let mut mb = ModuleBuilder::new();
    let (mf, mr, _) = mb.begin_function(f_main, &[], true, sp)?;
    mb.set_entry(mf);
    let (_, k0) = mb.emit_const(mr, ConstVal::Int(Int::from(0)), i64_f(), sp)?;
    let (_, k1) = mb.emit_const(mr, ConstVal::Int(Int::from(1)), i64_f(), sp)?;
    let (_, k2) = mb.emit_const(mr, ConstVal::Int(Int::from(2)), i64_f(), sp)?;
    let (_, kn) = mb.emit_const(mr, ConstVal::Int(Int::from(iters)), i64_f(), sp)?;

    // Theta loop: state = (i, acc)
    let (body_r, b_params) =
        mb.create_region(RegionKind::ThetaBody, &[ps(i64_f()), ps(i64_f())])?;
    let (bi, bacc) = (b_params[0], b_params[1]);
    let (_, b1) = mb.emit_const(body_r, ConstVal::Int(Int::from(1)), i64_f(), sp)?;
    let (_, b2) = mb.emit_const(body_r, ConstVal::Int(Int::from(2)), i64_f(), sp)?;
    let (_, bi1) = mb.emit_prim(body_r, PrimOp::Add, &[bi, b1], i64_f(), sp)?;
    let (_, bi2) = mb.emit_prim(body_r, PrimOp::Add, &[bi, b2], i64_f(), sp)?;
    let (_, arr) = mb.emit_prim(body_r, PrimOp::ArrayMake, &[bi, bi1, bi2], arr_i64_f(), sp)?;
    let (_, tup) = mb.emit_prim(body_r, PrimOp::TupleMake, &[arr, bi2], tup_arr_i64_f(), sp)?;
    let (_, arr_v) = mb.emit_prim(body_r, PrimOp::TupleGet(0), &[tup], arr_i64_f(), sp)?;
    let (_, t1) = mb.emit_prim(body_r, PrimOp::TupleGet(1), &[tup], i64_f(), sp)?;
    let (_, elem1) = mb.emit_prim(body_r, PrimOp::ArrayGet, &[arr_v, b1], i64_f(), sp)?;
    let (_, alen) = mb.emit_prim(body_r, PrimOp::ArrayLen, &[arr_v], i64_f(), sp)?;
    let (_, s1) = mb.emit_prim(body_r, PrimOp::Add, &[elem1, alen], i64_f(), sp)?;
    let (_, s2) = mb.emit_prim(body_r, PrimOp::Add, &[s1, t1], i64_f(), sp)?;
    let (_, nacc) = mb.emit_prim(body_r, PrimOp::Add, &[bacc, s2], i64_f(), sp)?;
    let (_, cond) = mb.emit_prim(
        body_r,
        PrimOp::Lt,
        &[bi1, kn],
        EdgeFact::typed(ZirType::Bool),
        sp,
    )?;
    mb.set_region_results(body_r, &[cond, bi1, nacc])?;
    let (_, touts) = mb.emit_theta(mr, body_r, &[k0, k0], &[i64_f(), i64_f()], sp)?;
    let loop_sum = touts[1];

    // ElseHandle with arena allocations + intentional OOB failure arm (proves leave on unwind)
    let (eh_body, _) = mb.create_region(RegionKind::ElseBody, &[])?;
    let (_, etup) = mb.emit_prim(eh_body, PrimOp::TupleMake, &[k1, k2], tup_ii_f(), sp)?;
    let (_, e0) = mb.emit_prim(eh_body, PrimOp::TupleGet(0), &[etup], i64_f(), sp)?;
    let (_, empty_arr) = mb.emit_prim(eh_body, PrimOp::ArrayMake, &[], arr_i64_f(), sp)?;
    let fallible_i64 = EdgeFact::typed(ZirType::Union(vec![ZirType::Int, ZirType::Atom(None)]));
    let (_, oob) = mb.emit_prim(
        eh_body,
        PrimOp::ArrayGet,
        &[empty_arr, k0],
        fallible_i64,
        sp,
    )?;
    let (_, _dead_add) = mb.emit_prim(eh_body, PrimOp::Add, &[e0, k1], i64_f(), sp)?;
    mb.set_region_results(eh_body, &[oob])?;

    let (eh_def, _) = mb.create_region(
        RegionKind::ElseHandler,
        &[ps(EdgeFact::typed(ZirType::Atom(None)))],
    )?;
    let (_, k7) = mb.emit_const(eh_def, ConstVal::Int(Int::from(7)), i64_f(), sp)?;
    mb.set_region_results(eh_def, &[k7])?;
    let (_, eh_outs) = mb.emit_else_handle(mr, eh_body, &[], Some(eh_def), &[], &[i64_f()], sp)?;

    let (_, total) = mb.emit_prim(mr, PrimOp::Add, &[loop_sum, eh_outs[0]], i64_f(), sp)?;
    mb.set_region_results(mr, &[total])?;
    Ok(mb.finish())
}

#[test]
fn nested_and_loop_arena_allocs_reset_o1_with_zero_leaks_and_zero_poison() -> TestRes {
    let iters = 16_i64;
    let m = build_loop_and_else_arena_module(iters)?;
    let rc = plan_module_rc(&m)?;
    let clif = dump_module_clif(&m, &rc, AtomTable::default(), OptLevel::Speed, true)?;
    assert!(
        clif.contains("call fn"),
        "expected runtime calls in CLIF:\n{clif}"
    );
    let jit = JitModule::compile(&m, &rc, JitConfig::default())?;
    let stats = jit.ump_stats();
    assert!(
        stats.arena_regions_lowered >= 2,
        "expected >=2 arena regions lowered, got {stats:?}"
    );
    assert!(
        stats.arena_allocs_lowered >= 3,
        "expected >=3 arena allocs lowered, got {stats:?}"
    );
    assert!(
        stats.arena_rc_ops_elided >= 1,
        "expected >=1 arena RC ops elided, got {stats:?}"
    );

    let mut ctx = RtContext::new(256);
    ctx.heap.set_assert_unique_poison(true);
    let out = jit.call_entry_owned(&mut ctx)?;
    // Each iter i in 0..16 contributes (i+1) + 3 + (i+2) = 2*i + 6; sum = 2*120 + 96 = 336; + 7 = 343
    assert_eq!(out.as_raw_word().as_int(), Some(343));
    ctx.heap.release(out)?;
    assert!(
        ctx.heap.arena_reset_count() >= 17,
        "expected >=17 O(1) arena resets (16 loop + 1 else_handle), got {}",
        ctx.heap.arena_reset_count()
    );
    assert_eq!(ctx.heap.arena_live_bytes(), 0);
    assert_eq!(ctx.heap.live_objects(), 0);
    assert_eq!(ctx.heap.stats().live_bytes, 0);
    assert_eq!(ctx.heap.unique_poison_trips(), 0);
    Ok(())
}

#[test]
fn self_tail_call_leaves_active_arena_before_jump() -> TestRes {
    let sp = Span::synthetic();
    let mut it = Interner::new();
    let f_main = it.intern("main");
    let f_cd = it.intern("countdown");
    let mut mb = ModuleBuilder::new();
    let (cd_fid, cd_r, cd_p) = mb.begin_function(f_cd, &[ps(i64_f()), ps(i64_f())], true, sp)?;
    let (pn, pacc) = (cd_p[0], cd_p[1]);
    let (_, k0) = mb.emit_const(cd_r, ConstVal::Int(Int::from(0)), i64_f(), sp)?;
    let (_, k1) = mb.emit_const(cd_r, ConstVal::Int(Int::from(1)), i64_f(), sp)?;
    let (_, is_zero) = mb.emit_prim(
        cd_r,
        PrimOp::Eq,
        &[pn, k0],
        EdgeFact::typed(ZirType::Bool),
        sp,
    )?;
    let (r_base, _) = mb.create_region(RegionKind::GammaBranch, &[])?;
    mb.set_region_results(r_base, &[pacc])?;
    let (r_rec, _) = mb.create_region(RegionKind::GammaBranch, &[])?;
    let (_, arr) = mb.emit_prim(r_rec, PrimOp::ArrayMake, &[pn, k1], arr_i64_f(), sp)?;
    let (_, tup) = mb.emit_prim(r_rec, PrimOp::TupleMake, &[arr, pn], tup_arr_i64_f(), sp)?;
    let (_, av) = mb.emit_prim(r_rec, PrimOp::TupleGet(0), &[tup], arr_i64_f(), sp)?;
    let (_, alen) = mb.emit_prim(r_rec, PrimOp::ArrayLen, &[av], i64_f(), sp)?;
    let (_, n1) = mb.emit_prim(r_rec, PrimOp::Sub, &[pn, k1], i64_f(), sp)?;
    let (_, acc1) = mb.emit_prim(r_rec, PrimOp::Add, &[pacc, alen], i64_f(), sp)?;
    let (_, rec_out) = mb.emit_apply(
        r_rec,
        ApplyTarget::Direct(cd_fid),
        &[n1, acc1],
        &[i64_f()],
        sp,
    )?;
    mb.set_region_results(r_rec, &[rec_out[0]])?;
    let (_, g_out) = mb.emit_gamma(cd_r, is_zero, &[], &[r_rec, r_base], &[i64_f()], sp)?;
    mb.set_region_results(cd_r, &[g_out[0]])?;

    let (mf, mr, _) = mb.begin_function(f_main, &[], true, sp)?;
    mb.set_entry(mf);
    let (_, k10) = mb.emit_const(mr, ConstVal::Int(Int::from(10)), i64_f(), sp)?;
    let (_, z0) = mb.emit_const(mr, ConstVal::Int(Int::from(0)), i64_f(), sp)?;
    let (_, res) = mb.emit_apply(mr, ApplyTarget::Direct(cd_fid), &[k10, z0], &[i64_f()], sp)?;
    mb.set_region_results(mr, &[res[0]])?;

    let m = mb.finish();
    let rc = plan_module_rc(&m)?;
    let jit = JitModule::compile(&m, &rc, JitConfig::default())?;
    assert!(
        jit.ump_stats().arena_regions_lowered >= 1,
        "expected arena in tail-call fn: {:?}",
        jit.ump_stats()
    );
    let mut ctx = RtContext::new(256);
    ctx.heap.set_assert_unique_poison(true);
    let out = jit.call_entry_owned(&mut ctx)?;
    assert_eq!(out.as_raw_word().as_int(), Some(20));
    ctx.heap.release(out)?;
    assert!(
        ctx.heap.arena_reset_count() >= 10,
        "expected >=10 arena resets across tail calls, got {}",
        ctx.heap.arena_reset_count()
    );
    assert_eq!(ctx.heap.arena_live_bytes(), 0);
    assert_eq!(ctx.heap.live_objects(), 0);
    assert_eq!(ctx.heap.unique_poison_trips(), 0);
    Ok(())
}

#[test]
fn fail_closed_cryptosafe_escaping_and_atomic_share_fallbacks() -> TestRes {
    let sp = Span::synthetic();
    let mut it = Interner::new();
    let f_main = it.intern("main");

    // 1. @cryptosafe blocks RegionArena lowering completely
    let mut mb = ModuleBuilder::new();
    let (mf, mr, _) = mb.begin_function(f_main, &[], true, sp)?;
    mb.set_entry(mf);
    let (_, k1) = mb.emit_const(mr, ConstVal::Int(Int::from(1)), i64_f(), sp)?;
    let (_, k2) = mb.emit_const(mr, ConstVal::Int(Int::from(2)), i64_f(), sp)?;
    let (_, arr) = mb.emit_prim(mr, PrimOp::ArrayMake, &[k1, k2], arr_i64_f(), sp)?;
    let (_, alen) = mb.emit_prim(mr, PrimOp::ArrayLen, &[arr], i64_f(), sp)?;
    mb.set_region_results(mr, &[alen])?;
    let mut m_ct = mb.finish();
    m_ct.cryptosafe_funcs.push(mf);
    let rc_ct = plan_module_rc(&m_ct)?;
    let jit_ct = JitModule::compile(&m_ct, &rc_ct, JitConfig::default())?;
    assert_eq!(jit_ct.ump_stats().arena_regions_lowered, 0);
    assert_eq!(jit_ct.ump_stats().arena_allocs_lowered, 0);
    let mut ctx_ct = RtContext::new(256);
    ctx_ct.heap.set_assert_unique_poison(true);
    let out_ct = jit_ct.call_entry_owned(&mut ctx_ct)?;
    assert_eq!(out_ct.as_raw_word().as_int(), Some(2));
    ctx_ct.heap.release(out_ct)?;
    assert_eq!(ctx_ct.heap.arena_reset_count(), 0);
    assert_eq!(ctx_ct.heap.live_objects(), 0);

    // 2. Atomic ShareRoots prunes RegionArena component fail-closed
    let mut m_at = m_ct.clone();
    m_at.cryptosafe_funcs.clear();
    let rc_at = plan_module_rc(&m_at)?;
    let mut roots = ShareRoots::default();
    roots.shared_values.insert(arr);
    let _clif_at = dump_module_clif_with_share_roots(
        &m_at,
        &rc_at,
        AtomTable::default(),
        OptLevel::Speed,
        true,
        &roots,
    )?;
    let jit_at = JitModule::compile_with_share_roots(&m_at, &rc_at, JitConfig::default(), &roots)?;
    assert_eq!(jit_at.ump_stats().arena_regions_lowered, 0);
    let mut ctx_at = RtContext::new(256);
    let out_at = jit_at.call_entry_owned(&mut ctx_at)?;
    assert_eq!(out_at.as_raw_word().as_int(), Some(2));
    ctx_at.heap.release(out_at)?;
    assert_eq!(ctx_at.heap.arena_reset_count(), 0);
    assert_eq!(ctx_at.heap.live_objects(), 0);

    // 3. Escaping return value stays on heap RC
    let mut mb_e = ModuleBuilder::new();
    let (mfe, mre, _) = mb_e.begin_function(f_main, &[], true, sp)?;
    mb_e.set_entry(mfe);
    let (_, ke) = mb_e.emit_const(mre, ConstVal::Int(Int::from(9)), i64_f(), sp)?;
    let (_, ae) = mb_e.emit_prim(mre, PrimOp::ArrayMake, &[ke], arr_i64_f(), sp)?;
    mb_e.set_region_results(mre, &[ae])?;
    let m_e = mb_e.finish();
    let rc_e = plan_module_rc(&m_e)?;
    let jit_e = JitModule::compile(&m_e, &rc_e, JitConfig::default())?;
    assert_eq!(jit_e.ump_stats().arena_regions_lowered, 0);
    let mut ctx_e = RtContext::new(256);
    let out_e = jit_e.call_entry_owned(&mut ctx_e)?;
    assert!(out_e.as_raw_word().is_heap_ptr());
    ctx_e.heap.release(out_e)?;
    assert_eq!(ctx_e.heap.live_objects(), 0);
    Ok(())
}

#[test]
fn four_way_differential_parity_and_stripped_aot_elf_under_1mb() -> TestRes {
    let src = r#"
main() -> int {
  lp = loop i {
    initial .acc = 0;
    while i < 20;
    a = [i, i + 1, i + 2];
    t = (a, i * 2);
    (a2, b2) = t;
    x = a2[1];
    acc' = acc + x + len(a2) + b2;
  };
  lp.acc
}
"#;
    let mut sources = SourceMap::new();
    let fid = sources.add_file("ump3b_wire.zed".to_owned(), src.to_owned())?;
    let mut interner = Interner::new();
    let (parsed, resolved, checked) = zed_check::check_module_source(fid, src, &mut interner);
    assert!(
        parsed.errors.is_empty() && !resolved.has_errors() && !checked.has_errors(),
        "check failed: parse={:?} resolve={:?} diags={:?}",
        parsed.errors,
        resolved.errors,
        checked.diags.as_slice()
    );
    let elab = zed_check::elaborate_unit_checked(
        &parsed.arena,
        &parsed.top_decls,
        &resolved,
        &checked,
        &interner,
    )?;
    let main_sym = interner.intern("main");

    // 1. zed-kernel reference interpreter
    let k_val = elab.kernel.eval_call(main_sym, &[], &mut interner)?;
    let k_int = match k_val {
        zed_kernel::Value::Int(ref n) => n.to_i64().ok_or("kernel int overflow")?,
        other => return Err(format!("unexpected kernel value: {other:?}").into()),
    };

    // 2. Pre-PE / unoptimized JIT
    let jit_pre = JitModule::compile(
        &elab.module,
        &elab.rc_plan,
        JitConfig {
            opt_level: OptLevel::Speed,
            enable_proof_opts: false,
            ..JitConfig::default()
        },
    )?;
    let mut ctx_pre = RtContext::new(256);
    let out_pre = jit_pre.call_entry_owned(&mut ctx_pre)?;
    assert_eq!(out_pre.as_raw_word(), Word::int(k_int));
    ctx_pre.heap.release(out_pre)?;
    assert_eq!(ctx_pre.heap.live_objects(), 0);

    // 3. Post-PE / optimized JIT (RegionArena active + poisoned heap)
    let jit_post = JitModule::compile(&elab.module, &elab.rc_plan, JitConfig::default())?;
    assert!(
        jit_post.ump_stats().arena_regions_lowered >= 1,
        "expected RegionArena in post-PE JIT: {:?}",
        jit_post.ump_stats()
    );
    let mut ctx_post = RtContext::new(256);
    ctx_post.heap.set_assert_unique_poison(true);
    let out_post = jit_post.call_entry_owned(&mut ctx_post)?;
    assert_eq!(out_post.as_raw_word(), Word::int(k_int));
    ctx_post.heap.release(out_post)?;
    assert!(ctx_post.heap.arena_reset_count() >= 20);
    assert_eq!(ctx_post.heap.arena_live_bytes(), 0);
    assert_eq!(ctx_post.heap.live_objects(), 0);
    assert_eq!(ctx_post.heap.unique_poison_trips(), 0);

    // 4. Stripped standalone AOT ELF (< 1 MB, 0 compiler symbols, exact stdout parity)
    let tmp = std::env::temp_dir().join(format!("zed-ump3bw-aot-{}", std::process::id()));
    let _ = fs::remove_dir_all(&tmp);
    fs::create_dir_all(&tmp)?;
    let exe = tmp.join("ump3b_arena_bin");
    let obj = emit_module_object(
        &elab.module,
        &elab.rc_plan,
        None,
        Some(&interner),
        &AotConfig {
            output_mode: AotOutputMode::PrintResult,
            ..AotConfig::default()
        },
    )?;
    let linked = link_executable(&obj, &LinkConfig::new(&exe))?;
    let elf_bytes = fs::read(&linked.path)?;
    check_standalone_elf(&elf_bytes, COMPILER_SYMBOL_DENYLIST, Some(1_000_000))?;
    let run = Command::new(&linked.path).output()?;
    assert_eq!(run.status.code(), Some(0));
    assert_eq!(
        String::from_utf8(run.stdout)?.trim(),
        format!("int:{k_int}")
    );
    let _ = fs::remove_dir_all(&tmp);
    Ok(())
}
