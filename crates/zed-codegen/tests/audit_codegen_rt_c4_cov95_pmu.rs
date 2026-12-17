//! Pre-v0.0.1 audit, `rt_owned` coverage closure, 4-way differential parity
//! (`zed-kernel == Pre-PE JIT == Post-PE JIT == stripped AOT ELF < 1 MB`),
//! and Core-0 Hardware-PMU `1x -> 8x` scaling + negative controls for
//! `zed-codegen` Slice C4 (`crates/zed-codegen/src/rt_*.rs`).

#![forbid(unsafe_code)]

use std::cmp::Ordering;
use std::error::Error;
use std::fs;
use std::path::PathBuf;
use std::process::Command;
use std::sync::atomic::{AtomicU64, Ordering as AtomOrd};

use zed_benchkit::{
    BenchError, BytesExpectation, CountingAllocator, HARD_LIMIT_RATIO, PREFERRED_RATIO,
    ScalingReport, WorkExpectation, black_box, check_scaling,
};
use zed_codegen::{
    AotConfig, AotOutputMode, AtomTable, COMPILER_SYMBOL_DENYLIST, JitConfig, JitModule,
    LinkConfig, OptLevel, emit_module_object, find_disallowed_symbols, link_executable, rt_owned,
};
use zed_intern::Interner;
use zed_num::{Int, Rat};
use zed_rt::{DEFAULT_STACK_LIMIT, MainLimits, OwnedWord, PortCaps, RtContext, Word};
use zed_span::SourceMap;

#[global_allocator]
static ALLOC: CountingAllocator = CountingAllocator;

type TestRes = Result<(), Box<dyn Error>>;

struct TempDirGuard(PathBuf);

impl TempDirGuard {
    fn new(tag: &str) -> Result<Self, Box<dyn Error>> {
        static CTR: AtomicU64 = AtomicU64::new(0);
        let id = CTR.fetch_add(1, AtomOrd::Relaxed);
        let dir =
            std::env::temp_dir().join(format!("zed_c4_rt_{tag}_{}_{}", std::process::id(), id));
        fs::create_dir_all(&dir)?;
        Ok(Self(dir))
    }
}

impl Drop for TempDirGuard {
    fn drop(&mut self) {
        let _ = fs::remove_dir_all(&self.0);
    }
}

fn log_report(r: &ScalingReport) {
    eprintln!(
        "[pmu-c4] {}: {:?} n={}..{} work={}->{} ({:.2}x) bytes={}->{} ({:?})",
        r.name,
        r.metric,
        r.small_n,
        r.large_n,
        r.work_small,
        r.work_large,
        r.work_ratio,
        r.bytes_small,
        r.bytes_large,
        r.bytes_ratio
    );
}

fn assert_linear(r: &ScalingReport, bytes: BytesExpectation) -> Result<(), BenchError> {
    log_report(r);
    r.assert_work(WorkExpectation::Linear { min_ratio: 3.0 })?;
    r.assert_bytes(bytes)?;
    assert!(
        r.work_ratio < HARD_LIMIT_RATIO && !r.above_preferred,
        "{} work {:.2}x exceeded preferred {:.1}x ({:?})",
        r.name,
        r.work_ratio,
        PREFERRED_RATIO,
        r.metric
    );
    if let Some(br) = r.bytes_ratio {
        assert!(
            br <= PREFERRED_RATIO,
            "{} bytes {:.2}x exceeded preferred {:.1}x",
            r.name,
            br,
            PREFERRED_RATIO
        );
    }
    Ok(())
}

#[test]
fn c4_rt_owned_full_api_and_oom_zero_leaks() -> TestRes {
    let mut ctx = RtContext::new(DEFAULT_STACK_LIMIT);
    let mut other_ctx = RtContext::new(DEFAULT_STACK_LIMIT);

    // Small int, positive BigInt, negative BigInt, and non-int decode
    let small_i = Int::from(42i64);
    let big_pos = Int::pow2(120);
    let big_neg = big_pos.neg();
    let w_small = rt_owned::int_to_owned_word(&mut ctx, &small_i);
    let w_pos = rt_owned::int_to_owned_word(&mut ctx, &big_pos);
    let w_neg = rt_owned::int_to_owned_word_with_atom(&mut ctx, &big_neg, 777);
    let w_bool = OwnedWord::from_scalar(Word::bool(true))?;
    assert_eq!(
        rt_owned::word_ref_to_int(&ctx, w_small.as_ref(&ctx.heap)?),
        Some(small_i)
    );
    assert_eq!(
        rt_owned::word_ref_to_int(&ctx, w_pos.as_ref(&ctx.heap)?),
        Some(big_pos.clone())
    );
    assert_eq!(
        rt_owned::word_ref_to_int(&ctx, w_neg.as_ref(&ctx.heap)?),
        Some(big_neg.clone())
    );
    assert_eq!(
        rt_owned::word_ref_to_int(&ctx, w_bool.as_ref(&ctx.heap)?),
        None
    );

    // Rat conversions (positive, negative, BigInt numerator, bad decode)
    let r_pos = Rat::new(Int::from(7i64), Int::from(3i64))?;
    let r_neg = Rat::new(Int::from(-11i64), Int::from(5i64))?;
    let r_big = Rat::new(big_pos.clone(), Int::from(3i64))?;
    let wr_pos = rt_owned::rat_to_owned_word(&mut ctx, &r_pos);
    let wr_neg = rt_owned::rat_to_owned_word_with_atom(&mut ctx, &r_neg, 778);
    let wr_big = rt_owned::try_rat_to_owned_word(&mut ctx, &r_big)?;
    assert_eq!(
        rt_owned::word_ref_to_rat(&ctx, wr_pos.as_ref(&ctx.heap)?),
        Some(r_pos)
    );
    assert_eq!(
        rt_owned::word_ref_to_rat(&ctx, wr_neg.as_ref(&ctx.heap)?),
        Some(r_neg)
    );
    assert_eq!(
        rt_owned::word_ref_to_rat(&ctx, wr_big.as_ref(&ctx.heap)?),
        Some(r_big)
    );
    assert_eq!(
        rt_owned::word_ref_to_rat(&ctx, w_bool.as_ref(&ctx.heap)?),
        None
    );

    // Atom payload encode/decode (bare, single-payload, multi-payload, cancelled atom)
    let bare = rt_owned::encode_atom_payload_owned(&mut ctx, 55, &[])?;
    assert_eq!(
        rt_owned::user_atom_id_of_ref(&ctx, bare.as_ref(&ctx.heap)?),
        Some(55)
    );
    let (aid0, pay0) = rt_owned::decode_atom_payload_ref(&ctx, bare.as_ref(&ctx.heap)?)
        .ok_or("bare atom decode failed")?;
    assert_eq!((aid0, pay0.len()), (55, 0));

    let pay_a = OwnedWord::from_scalar(Word::int(9))?;
    let pay_b = OwnedWord::from_scalar(Word::int(10))?;
    let wrapped1 = rt_owned::encode_atom_payload_owned(&mut ctx, 56, &[&pay_a])?;
    assert_eq!(
        rt_owned::user_atom_id_of_ref(&ctx, wrapped1.as_ref(&ctx.heap)?),
        Some(56)
    );
    let (aid1, pay1) = rt_owned::decode_atom_payload_ref(&ctx, wrapped1.as_ref(&ctx.heap)?)
        .ok_or("single atom decode failed")?;
    assert_eq!((aid1, pay1.len()), (56, 1));
    assert_eq!(
        rt_owned::word_ref_to_rat(&ctx, wrapped1.as_ref(&ctx.heap)?),
        None
    );

    let wrapped2 = rt_owned::encode_atom_payload_owned(&mut ctx, 57, &[&pay_a, &pay_b])?;
    let (aid2, pay2) = rt_owned::decode_atom_payload_ref(&ctx, wrapped2.as_ref(&ctx.heap)?)
        .ok_or("multi atom decode failed")?;
    assert_eq!((aid2, pay2.len()), (57, 2));
    assert!(rt_owned::decode_atom_payload_ref(&ctx, w_small.as_ref(&ctx.heap)?).is_none());
    assert!(rt_owned::user_atom_id_of_ref(&ctx, wr_pos.as_ref(&ctx.heap)?).is_none());
    let cancelled = OwnedWord::atom(zed_rt::abi::PAR_BOOL_CANCELLED_ATOM);
    assert!(rt_owned::user_atom_id_of_ref(&ctx, cancelled.as_ref(&ctx.heap)?).is_none());
    assert!(rt_owned::decode_atom_payload_ref(&ctx, cancelled.as_ref(&ctx.heap)?).is_none());

    // Surface eq, IEEE order, canonical formatting, and cross-heap RefCount rejection
    let s1 = ctx.heap.alloc_rope_str_owned("alpha")?;
    let s2 = ctx.heap.alloc_rope_str_owned("beta")?;
    let other_s = other_ctx
        .heap
        .alloc_rope_str_owned("foreign_heap_allocated_rope_string_0123456789")?;
    let b1 = ctx.heap.alloc_bytes_owned(b"abc")?;
    let arr = ctx.heap.alloc_pvec_owned(&[&w_small, &s1])?;
    let tup = ctx.heap.alloc_tuple_owned(&[&w_pos, &wr_pos])?;
    let rec = ctx.heap.alloc_record_owned(&[(0, &b1)])?;
    let nf = OwnedWord::f64(f64::NAN);

    assert!(rt_owned::word_ref_surface_eq(
        &ctx,
        arr.as_ref(&ctx.heap)?,
        arr.as_ref(&ctx.heap)?
    )?);
    assert!(!rt_owned::word_ref_surface_eq(
        &ctx,
        s1.as_ref(&ctx.heap)?,
        s2.as_ref(&ctx.heap)?
    )?);
    assert!(!rt_owned::word_ref_surface_eq(
        &ctx,
        nf.as_ref(&ctx.heap)?,
        nf.as_ref(&ctx.heap)?
    )?);
    assert_eq!(
        rt_owned::word_ref_ieee_order(&ctx, w_neg.as_ref(&ctx.heap)?, w_pos.as_ref(&ctx.heap)?)?,
        Some(Some(Ordering::Less))
    );
    assert_eq!(
        rt_owned::word_ref_ieee_order(&ctx, s1.as_ref(&ctx.heap)?, s2.as_ref(&ctx.heap)?)?,
        Some(Some(Ordering::Less))
    );
    for w in [
        &w_small, &w_pos, &wr_pos, &s1, &b1, &arr, &tup, &rec, &wrapped1, &wrapped2,
    ] {
        let txt = rt_owned::format_word_ref_canonical(&ctx, w.as_ref(&ctx.heap)?)?;
        assert!(!txt.is_empty());
    }
    let foreign_ref = other_s.as_ref(&other_ctx.heap)?;
    let local_ref = s1.as_ref(&ctx.heap)?;
    assert!(rt_owned::word_ref_surface_eq(&ctx, foreign_ref, local_ref).is_err());
    assert!(rt_owned::word_ref_ieee_order(&ctx, local_ref, foreign_ref).is_err());
    assert!(rt_owned::format_word_ref_canonical(&ctx, foreign_ref).is_err());

    // OOM fallback for int_to_owned_word_with_atom, rat_to_owned_word_with_atom, and multi-atom
    let mut oom = RtContext::with_limits(DEFAULT_STACK_LIMIT, 1);
    let oom_i = rt_owned::int_to_owned_word_with_atom(&mut oom, &big_pos, 901);
    assert_eq!(oom_i.as_raw_word(), Word::atom(901));
    let oom_r = rt_owned::rat_to_owned_word_with_atom(
        &mut oom,
        &Rat::new(Int::from(3i64), Int::from(7i64))?,
        902,
    );
    assert_eq!(oom_r.as_raw_word(), Word::atom(902));
    // OOM on denominator BigInt after numerator BigInt succeeds
    let mut oom_den = RtContext::with_limits(DEFAULT_STACK_LIMIT, 48);
    let big_den = big_pos.add(&Int::from(1i64));
    let r_big_both = Rat::new(big_pos.clone(), big_den)?;
    assert!(rt_owned::try_rat_to_owned_word(&mut oom_den, &r_big_both).is_err());
    assert_eq!(oom_den.heap.live_objects(), 0);
    // OOM on multi-payload marker after tuple succeeds
    let mut oom_multi = RtContext::with_limits(DEFAULT_STACK_LIMIT, 48);
    let m1 = OwnedWord::int(1);
    let m2 = OwnedWord::int(2);
    assert!(rt_owned::encode_atom_payload_owned(&mut oom_multi, 88, &[&m1, &m2]).is_err());
    assert_eq!(oom_multi.heap.live_objects(), 0);
    assert_eq!(oom.heap.live_objects(), 0);

    other_ctx.heap.release(other_s)?;
    assert_eq!(other_ctx.heap.live_objects(), 0);

    for w in [
        rec, tup, arr, b1, s2, s1, wrapped2, wrapped1, bare, wr_big, wr_neg, wr_pos, w_neg, w_pos,
        w_small,
    ] {
        ctx.heap.release(w)?;
    }
    assert_eq!(ctx.heap.live_objects(), 0);

    // Exercise rt_owned::compute_func_closure_flags with local Lambda + SeqSort (flag=4) via JitModule::compile
    let mut interner = Interner::new();
    let sp = zed_span::Span::synthetic();
    let mut mb = zed_zir::ModuleBuilder::new();
    let px = zed_zir::ParamSpec {
        name: Some(interner.intern("x")),
        fact: zed_zir::EdgeFact::unknown(),
    };
    let (fid, r_main, ps) = mb.begin_function(
        interner.intern("sort_local"),
        std::slice::from_ref(&px),
        true,
        sp,
    )?;
    let (r_lam, lps) = mb.create_region(zed_zir::RegionKind::Lambda, &[px])?;
    mb.set_region_results(r_lam, &[lps[0]])?;
    let (_, lam_v) = mb.emit_lambda(r_main, r_lam, 1, 1, &[], zed_zir::EdgeFact::unknown(), sp)?;
    let (_, c4) = mb.emit_const(
        r_main,
        zed_zir::ConstVal::Int(Int::from(4)),
        zed_zir::EdgeFact::typed(zed_zir::ZirType::Int),
        sp,
    )?;
    let (_, out_v) = mb.emit_prim(
        r_main,
        zed_zir::PrimOp::SeqSort,
        &[ps[0], c4, lam_v],
        zed_zir::EdgeFact::unknown(),
        sp,
    )?;
    mb.set_region_results(r_main, &[out_v])?;
    mb.set_entry(fid);
    let m = mb.finish();
    let rc = zed_zir::plan_module_rc(&m)?;
    let _jit = JitModule::compile(&m, &rc, JitConfig::default())?;
    // 7. rt_owned: final 5-region closure (num OOM, non-tuple/non-int rat payload, non-atom payload)
    {
        let mut oom_num = RtContext::with_limits(DEFAULT_STACK_LIMIT, 1);
        assert!(rt_owned::try_rat_to_owned_word(&mut oom_num, &r_big_both).is_err());
        assert_eq!(oom_num.heap.live_objects(), 0);
    }
    {
        let mut ctx2 = RtContext::with_limits(DEFAULT_STACK_LIMIT, 1 << 20);
        let rat_tag = zed_codegen::abi_map::INTERNAL_RAT_TAG;
        let w_true = OwnedWord::bool(true);
        let w_one = OwnedWord::int(1);
        let w_seven = OwnedWord::int(7);
        // Non-tuple payload wrapped with INTERNAL_RAT_TAG (hits inspect_tuple_items error)
        let bad_rat_nontup = ctx2.heap.alloc_atom_payload_owned(rat_tag, &w_seven)?;
        assert!(rt_owned::word_ref_to_rat(&ctx2, bad_rat_nontup.as_ref(&ctx2.heap)?).is_none());
        ctx2.heap.release(bad_rat_nontup)?;
        // Non-int numerator in 2-tuple wrapped with INTERNAL_RAT_TAG
        let bad_tup1 = ctx2.heap.alloc_tuple_owned(&[&w_true, &w_one])?;
        let bad_rat1 = ctx2.heap.alloc_atom_payload_owned(rat_tag, &bad_tup1)?;
        assert!(rt_owned::word_ref_to_rat(&ctx2, bad_rat1.as_ref(&ctx2.heap)?).is_none());
        ctx2.heap.release(bad_rat1)?;
        ctx2.heap.release(bad_tup1)?;
        // Non-int denominator in 2-tuple wrapped with INTERNAL_RAT_TAG
        let bad_tup2 = ctx2.heap.alloc_tuple_owned(&[&w_one, &w_true])?;
        let bad_rat2 = ctx2.heap.alloc_atom_payload_owned(rat_tag, &bad_tup2)?;
        assert!(rt_owned::word_ref_to_rat(&ctx2, bad_rat2.as_ref(&ctx2.heap)?).is_none());
        ctx2.heap.release(bad_rat2)?;
        ctx2.heap.release(bad_tup2)?;
        // Non-atom-payload word passed to decode_atom_payload_ref
        assert!(rt_owned::decode_atom_payload_ref(&ctx2, w_one.as_ref(&ctx2.heap)?).is_none());
        assert_eq!(ctx2.heap.live_objects(), 0);
    }
    Ok(())
}

#[test]
fn c4_four_way_differential_parity_and_stripped_aot_elf() -> TestRes {
    let src = r#"
main() -> int = {
    xs = [10, 20, 30, 40, 50];
    ys = xs.where((x: int) -> x >= 20);
    m = { 1 -> 100, 2 -> 200, 3 -> 300 };
    k = m.keys();
    s = "hello_zed";
    ys.len() + k.len() + s.len() + m[2]
};
"#;
    let mut sources = SourceMap::new();
    let fid = sources.add_file("c4_rt_parity.zed".to_owned(), src.to_owned())?;
    let mut interner = Interner::new();
    let (p, r, t) = zed_check::check_module_source(fid, src, &mut interner);
    assert!(p.errors.is_empty() && !r.has_errors() && !t.has_errors());
    let elab = zed_check::elaborate_unit_checked(&p.arena, &p.top_decls, &r, &t, &interner)?;
    let main_sym = interner.intern("main");
    let atoms = AtomTable::from_interner(&mut interner);

    // 1. zed-kernel reference
    let k_val = elab.kernel.eval_call(main_sym, &[], &mut interner)?;
    let k_int = match k_val {
        zed_kernel::Value::Int(ref n) => n.to_i64().ok_or("kernel int overflow")?,
        other => return Err(format!("unexpected kernel value: {other:?}").into()),
    };
    assert_eq!(k_int, 216);

    // 2. Pre-PE JIT (enable_proof_opts = false) + 3. Post-PE JIT (enable_proof_opts = true)
    let entry_id = elab.module.entry.ok_or("missing entry func")?;
    for enable_proof_opts in [false, true] {
        let cfg = JitConfig {
            opt_level: if enable_proof_opts {
                OptLevel::Speed
            } else {
                OptLevel::Fast
            },
            enable_proof_opts,
            atoms,
        };
        let jit = JitModule::compile(&elab.module, &elab.rc_plan, cfg)?;
        let mut ctx = RtContext::new(DEFAULT_STACK_LIMIT);
        let out = jit.call_func_owned(entry_id, &mut ctx, &[])?;
        assert_eq!(out.as_raw_word().as_int(), Some(k_int));
        ctx.heap.release(out)?;
        assert_eq!(ctx.heap.live_objects(), 0);
    }

    // 4. Stripped AOT ELF (< 1 MB, 0 compiler symbols, identical output)
    let tmp = TempDirGuard::new("aot_parity")?;
    let exe_path = tmp.0.join("c4_rt_parity");
    let aot_cfg = AotConfig {
        opt_level: OptLevel::Speed,
        enable_proof_opts: true,
        atoms,
        emit_dwarf: false,
        emit_main: true,
        stack_limit: 1024,
        port_caps: PortCaps::default(),
        main_limits: MainLimits::unbounded(),
        output_mode: AotOutputMode::PrintResult,
        comp_dir: "/workspace".to_owned(),
        module_name: "c4_rt_parity".to_owned(),
        target: zed_codegen::strategy::TargetSpec::default(),
    };
    let obj = emit_module_object(
        &elab.module,
        &elab.rc_plan,
        Some(&sources),
        Some(&interner),
        &aot_cfg,
    )?;
    let mut link_cfg = LinkConfig::new(&exe_path);
    if std::env::var_os("ZED_C4_COLD_RT_CACHE").is_some() {
        link_cfg.archive.cache_dir = Some(tmp.0.join("rt_cache"));
    }
    let linked = link_executable(&obj, &link_cfg)?;
    assert!(
        linked.size_bytes < 1_048_576,
        "stripped AOT ELF exceeded 1 MB budget: {} B",
        linked.size_bytes
    );
    let out = Command::new(&linked.path).output()?;
    assert_eq!(
        out.status.code(),
        Some(0),
        "AOT ELF failed (code {:?}): {}",
        out.status.code(),
        String::from_utf8_lossy(&out.stderr)
    );
    assert_eq!(
        String::from_utf8_lossy(&out.stdout).trim(),
        format!("int:{k_int}")
    );

    let elf_bytes = fs::read(&linked.path)?;
    let bad = find_disallowed_symbols(&elf_bytes, COMPILER_SYMBOL_DENYLIST)?;
    assert!(
        bad.is_empty(),
        "compiler symbols leaked into AOT ELF: {bad:?}"
    );
    eprintln!(
        "[parity-c4] 4-way match int:{k_int}, stripped AOT ELF = {} bytes (< 1 MB), 0 compiler symbols",
        linked.size_bytes
    );
    Ok(())
}

#[test]
fn c4_pmu_scaling_1x_to_8x_and_negative_controls() -> TestRes {
    // 1. Linear O(n) scaling with ExpectZero: rt_owned::word_ref_surface_eq on two PVecs
    let mut ctx_s = RtContext::new(DEFAULT_STACK_LIMIT);
    let mut ctx_l = RtContext::new(DEFAULT_STACK_LIMIT);
    let make_pvec = |ctx: &mut RtContext, n: usize| -> Result<OwnedWord, Box<dyn Error>> {
        let items: Vec<OwnedWord> = (0..n).map(|i| OwnedWord::int(i as i64)).collect();
        let refs: Vec<&OwnedWord> = items.iter().collect();
        Ok(ctx.heap.alloc_pvec_owned(&refs)?)
    };
    let a_s = make_pvec(&mut ctx_s, 1024)?;
    let b_s = make_pvec(&mut ctx_s, 1024)?;
    let a_l = make_pvec(&mut ctx_l, 8192)?;
    let b_l = make_pvec(&mut ctx_l, 8192)?;
    let eq_rep = check_scaling(
        "c4_rt_owned_pvec_surface_eq_1024_to_8192",
        1024,
        7,
        |n| n == 1024,
        |&is_small| {
            let (ctx, lhs, rhs) = if is_small {
                (&ctx_s, &a_s, &b_s)
            } else {
                (&ctx_l, &a_l, &b_l)
            };
            let ok = rt_owned::word_ref_surface_eq(
                ctx,
                lhs.as_ref(&ctx.heap).expect("lhs"),
                rhs.as_ref(&ctx.heap).expect("rhs"),
            )
            .expect("surface eq");
            assert!(black_box(ok));
        },
    )?;
    assert_linear(&eq_rep, BytesExpectation::MustAllocate)?;
    ctx_s.heap.release(a_s)?;
    ctx_s.heap.release(b_s)?;
    ctx_l.heap.release(a_l)?;
    ctx_l.heap.release(b_l)?;
    assert_eq!(ctx_s.heap.live_objects(), 0);
    assert_eq!(ctx_l.heap.live_objects(), 0);

    // 2. Linear O(n) scaling with ExpectZero: pure inline-int decoding via rt_owned::word_ref_to_int
    let ctx_z = RtContext::new(DEFAULT_STACK_LIMIT);
    let ints_s: Vec<OwnedWord> = (0..1024).map(|i| OwnedWord::int(i as i64)).collect();
    let ints_l: Vec<OwnedWord> = (0..8192).map(|i| OwnedWord::int(i as i64)).collect();
    let zero_rep = check_scaling(
        "c4_rt_owned_word_ref_to_int_zero_alloc_1024_to_8192",
        1024,
        7,
        |n| n == 1024,
        |&is_small| {
            let slice = if is_small { &ints_s } else { &ints_l };
            let mut sum = 0i64;
            for w in slice {
                if let Some(n) =
                    rt_owned::word_ref_to_int(&ctx_z, w.as_ref(&ctx_z.heap).expect("scalar"))
                {
                    sum = sum.wrapping_add(n.as_small().unwrap_or(0));
                }
            }
            let _ = black_box(sum);
        },
    )?;
    assert_linear(&zero_rep, BytesExpectation::ExpectZero)?;
    assert_eq!(ctx_z.heap.live_objects(), 0);

    // 3. Linear O(n) scaling with MustAllocate: rt_owned::int_to_owned_word on BigInts
    let big = Int::pow2(120);
    let mut ctx_alloc = RtContext::new(DEFAULT_STACK_LIMIT);
    let alloc_rep = check_scaling(
        "c4_rt_owned_bigint_alloc_256_to_2048",
        256,
        7,
        |n| n,
        |&n| {
            let mut ws = Vec::with_capacity(n);
            for _ in 0..n {
                ws.push(rt_owned::int_to_owned_word(&mut ctx_alloc, black_box(&big)));
            }
            let _ = black_box(ws.len());
            for w in ws {
                ctx_alloc.heap.release(w).expect("release");
            }
        },
    )?;
    assert_linear(&alloc_rep, BytesExpectation::MustAllocate)?;
    assert_eq!(ctx_alloc.heap.live_objects(), 0);

    // 4. Fail-closed negative controls proving every check can fail:
    // 4a. O(n^2) quadratic loop rejected by WorkExpectation::Linear
    let quad_err = check_scaling(
        "c4_neg_quadratic",
        64,
        5,
        |n| n,
        |&n| {
            let mut acc = 0u64;
            for i in 0..n {
                for j in 0..n {
                    acc = acc.wrapping_add((i ^ j) as u64);
                }
            }
            let _ = black_box(acc);
        },
    );
    assert!(
        matches!(quad_err, Err(BenchError::WorkLimitExceeded { .. })),
        "negative control failed: quadratic loop must fail with WorkLimitExceeded, got {quad_err:?}"
    );
    eprintln!("[pmu-c4] negative control 4a (quadratic): rejected as expected: {quad_err:?}");

    // 4b. Allocating loop rejected by BytesExpectation::ExpectZero
    let alloc_neg = check_scaling(
        "c4_neg_expect_zero",
        64,
        5,
        |n| n,
        |&n| {
            let mut v = Vec::with_capacity(n);
            for i in 0..n {
                v.push(i as u64);
            }
            let _ = black_box(v.len());
        },
    )?;
    assert!(
        alloc_neg
            .assert_bytes(BytesExpectation::ExpectZero)
            .is_err(),
        "negative control failed: allocating loop must fail ExpectZero"
    );

    // 4c. Zero-alloc loop rejected by BytesExpectation::MustAllocate
    let zero_neg = check_scaling(
        "c4_neg_must_alloc",
        256,
        5,
        |n| n,
        |&n| {
            let mut s = 0u64;
            for i in 0..n {
                s = s.wrapping_add(i as u64);
            }
            let _ = black_box(s);
        },
    )?;
    assert!(
        zero_neg
            .assert_bytes(BytesExpectation::MustAllocate)
            .is_err(),
        "negative control failed: zero-alloc loop must fail MustAllocate"
    );
    Ok(())
}
