//! Dedicated hardware-PMU `1x -> 8x` scaling benchmarks for `BF-6b-CG-CLI`:
//! 1. `C6-15`: Caller-loop invoking unboxed pure self-tail `i64` callee (`BytesExpectation::ExpectZero`),
//! 2. `S6-24`: Warm `RuntimeArchiveCache::ensure` `O(1)` (`<= 1.5x`) vs uncached negative control,
//! 3. `S6-25`: `PrimOp::ArrayConcat` / `zed_jit_pvec_concat_owned` (`1024 -> 8192`, `live_objects() == 0`),
//!
//! Also includes quadratic (`WorkLimitExceeded`) and `ExpectZero` (`UnexpectedAllocation`) negative controls.

use std::error::Error;
use std::fs;
use std::hint::black_box;
use std::path::PathBuf;
use std::sync::atomic::{AtomicU64, Ordering};

use zed_benchkit::{
    BenchError, BytesExpectation, CountingAllocator, PREFERRED_RATIO, ScalingReport,
    WorkExpectation, check_scaling, check_scaling_fresh,
};
use zed_codegen::{
    ARCHIVE_RT_MODULES, AtomTable, JitConfig, JitModule, OptLevel, RuntimeArchiveCache,
    RuntimeArchiveConfig, archive_cache_key,
};
use zed_intern::Interner;
use zed_num::Int;
use zed_rt::{RtContext, Word};
use zed_span::Span;
use zed_zir::{
    ApplyTarget, ConstVal, DomainSummary, EdgeFact, IntInterval, ModuleBuilder, ParamSpec, PrimOp,
    RegionKind, ZirType, plan_module_rc, validate_module,
};

#[global_allocator]
static ALLOC: CountingAllocator = CountingAllocator;

type TestRes = Result<(), Box<dyn Error>>;
static BF6B_TMP_SEQ: AtomicU64 = AtomicU64::new(0);

struct TempDir(PathBuf);

impl TempDir {
    fn new(tag: &str) -> Result<Self, Box<dyn Error>> {
        let seq = BF6B_TMP_SEQ.fetch_add(1, Ordering::Relaxed);
        let dir = std::env::temp_dir().join(format!("zed-bf6b-{tag}-{}-{seq}", std::process::id()));
        let _ = fs::remove_dir_all(&dir);
        fs::create_dir_all(&dir)?;
        Ok(Self(dir))
    }
}

impl Drop for TempDir {
    fn drop(&mut self) {
        let _ = fs::remove_dir_all(&self.0);
    }
}

struct ConcatDropGuard {
    rt: RtContext,
    lhs: Word,
    rhs: Word,
    out: Word,
}

impl Drop for ConcatDropGuard {
    #[expect(
        unsafe_code,
        reason = "releasing owned RtHeap words strictly outside PMU window"
    )]
    fn drop(&mut self) {
        // SAFETY: `lhs`, `rhs`, and `out` are owned live Words in `self.rt.heap`.
        unsafe {
            let _ = self.rt.heap.dec_rc(self.out);
            let _ = self.rt.heap.dec_rc(self.lhs);
            let _ = self.rt.heap.dec_rc(self.rhs);
            assert_eq!(self.rt.heap.live_objects(), 0);
        }
    }
}

fn bounded_i64(lo: i64, hi: i64) -> EdgeFact {
    EdgeFact::typed(ZirType::Int).with_domain(DomainSummary::from_interval(IntInterval::closed(
        Int::from(lo),
        Int::from(hi),
    )))
}

fn log_report(rep: &ScalingReport) {
    eprintln!(
        "[scaling] {}: metric={:?} work={:.2}x ({}->{}) bytes={:?} ({}->{})",
        rep.name,
        rep.metric,
        rep.work_ratio,
        rep.work_small,
        rep.work_large,
        rep.bytes_ratio,
        rep.bytes_small,
        rep.bytes_large,
    );
}

fn build_c6_15_caller_loop_jit() -> Result<(JitModule, zed_zir::FuncId), Box<dyn Error>> {
    let mut interner = Interner::new();
    let atoms = AtomTable::from_interner(&mut interner);
    let sp = Span::synthetic();
    let bool_f = EdgeFact::typed(ZirType::Bool);
    let mut b = ModuleBuilder::new();

    // Pure self-tail-recursive scalar callee `sum_tail(n, acc) -> i64`.
    let (f_sum, r_sum, ps) = b.begin_function(
        interner.intern("sum_tail"),
        &[
            ParamSpec::new(bounded_i64(0, 100)),
            ParamSpec::new(bounded_i64(0, 10_000)),
        ],
        false,
        sp,
    )?;
    let (_, z) = b.emit_const(r_sum, ConstVal::Int(Int::from(0)), bounded_i64(0, 0), sp)?;
    let (_, one) = b.emit_const(r_sum, ConstVal::Int(Int::from(1)), bounded_i64(1, 1), sp)?;
    let (_, done) = b.emit_prim(r_sum, PrimOp::Le, &[ps[0], z], bool_f.clone(), sp)?;
    let (br_rec, _) = b.create_region(RegionKind::GammaBranch, &[])?;
    let (_, n1) = b.emit_prim(br_rec, PrimOp::Sub, &[ps[0], one], bounded_i64(-1, 100), sp)?;
    let (_, a1) = b.emit_prim(
        br_rec,
        PrimOp::Add,
        &[ps[1], ps[0]],
        bounded_i64(0, 10_000),
        sp,
    )?;
    let (_, tc) = b.emit_apply(
        br_rec,
        ApplyTarget::Direct(f_sum),
        &[n1, a1],
        &[bounded_i64(0, 10_000)],
        sp,
    )?;
    b.set_region_results(br_rec, &[tc[0]])?;
    let (br_base, _) = b.create_region(RegionKind::GammaBranch, &[])?;
    b.set_region_results(br_base, &[ps[1]])?;
    let (_, g) = b.emit_gamma(
        r_sum,
        done,
        &[],
        &[br_rec, br_base],
        &[bounded_i64(0, 10_000)],
        sp,
    )?;
    b.set_region_results(r_sum, &[g[0]])?;

    // Caller `loop_calls(reps) -> sum over reps of sum_tail(10, 0)` (unboxed i64 throughout).
    let (f_loop, r_loop, pl) = b.begin_function(
        interner.intern("loop_calls"),
        &[ParamSpec::new(bounded_i64(0, 100_000))],
        true,
        sp,
    )?;
    b.set_entry(f_loop);
    let (_, z0) = b.emit_const(r_loop, ConstVal::Int(Int::from(0)), bounded_i64(0, 0), sp)?;
    let (tb, tbp) = b.create_region(
        RegionKind::ThetaBody,
        &[
            ParamSpec::new(bounded_i64(0, 100_000)),
            ParamSpec::new(bounded_i64(0, 100_000_000)),
        ],
    )?;
    let (_, t0) = b.emit_const(tb, ConstVal::Int(Int::from(0)), bounded_i64(0, 0), sp)?;
    let (_, t1) = b.emit_const(tb, ConstVal::Int(Int::from(1)), bounded_i64(1, 1), sp)?;
    let (_, t10) = b.emit_const(tb, ConstVal::Int(Int::from(10)), bounded_i64(10, 10), sp)?;
    let (_, step_v) = b.emit_apply(
        tb,
        ApplyTarget::Direct(f_sum),
        &[t10, t0],
        &[bounded_i64(0, 10_000)],
        sp,
    )?;
    let (_, next_acc) = b.emit_prim(
        tb,
        PrimOp::Add,
        &[tbp[1], step_v[0]],
        bounded_i64(0, 100_000_000),
        sp,
    )?;
    let (_, next_i) = b.emit_prim(tb, PrimOp::Sub, &[tbp[0], t1], bounded_i64(-1, 100_000), sp)?;
    let (_, cont) = b.emit_prim(tb, PrimOp::Gt, &[next_i, t0], bool_f, sp)?;
    b.set_region_results(tb, &[cont, next_i, next_acc])?;
    let (_, outs) = b.emit_theta(
        r_loop,
        tb,
        &[pl[0], z0],
        &[bounded_i64(-1, 100_000), bounded_i64(0, 100_000_000)],
        sp,
    )?;
    b.set_region_results(r_loop, &[outs[1]])?;

    let m = b.finish();
    validate_module(&m)?;
    let rc = plan_module_rc(&m)?;
    let jit = JitModule::compile(
        &m,
        &rc,
        JitConfig {
            opt_level: OptLevel::Speed,
            enable_proof_opts: true,
            atoms,
        },
    )?;
    Ok((jit, f_loop))
}

fn build_synthetic_archive_ws(
    file_count: usize,
) -> Result<(TempDir, RuntimeArchiveConfig, RuntimeArchiveCache), Box<dyn Error>> {
    let dir = TempDir::new(&format!("arch_{file_count}"))?;
    let ws = dir.0.join("ws");
    let cache_dir = dir.0.join("cache");
    fs::create_dir_all(ws.join("crates/zed-rt/src"))?;
    fs::create_dir_all(ws.join("crates/zed-num/src"))?;
    fs::create_dir_all(ws.join("crates/zed-codegen/src"))?;
    fs::write(ws.join("Cargo.lock"), "lock")?;
    fs::write(
        ws.join("crates/zed-rt/Cargo.toml"),
        "[package]\nname=\"zed-rt\"\n",
    )?;
    fs::write(
        ws.join("crates/zed-num/Cargo.toml"),
        "[package]\nname=\"zed-num\"\n",
    )?;
    fs::write(ws.join("crates/zed-num/src/lib.rs"), "")?;
    for name in ARCHIVE_RT_MODULES {
        fs::write(
            ws.join("crates/zed-codegen/src").join(format!("{name}.rs")),
            "",
        )?;
    }
    let payload = "a".repeat(4096);
    for i in 0..file_count {
        fs::write(
            ws.join("crates/zed-rt/src").join(format!("mod_{i:04}.rs")),
            format!("// {i} {payload}\n"),
        )?;
    }
    let cfg = RuntimeArchiveConfig {
        cache_dir: Some(cache_dir.clone()),
        workspace_root: Some(ws),
    };
    let key = archive_cache_key(&cfg)?;
    let arch_dir = cache_dir.join(format!("zed-aot-rt-{}", &key[..16]));
    fs::create_dir_all(&arch_dir)?;
    fs::write(arch_dir.join("libzed_aot_rt.a"), b"!<arch>\nplaceholder")?;
    let mut cache = RuntimeArchiveCache::default();
    let warm = cache.ensure(&cfg)?;
    assert!(warm.cached_hit);
    Ok((dir, cfg, cache))
}

fn build_pvec_concat_jit() -> Result<(JitModule, zed_zir::FuncId, zed_zir::FuncId), Box<dyn Error>>
{
    let mut interner = Interner::new();
    let atoms = AtomTable::from_interner(&mut interner);
    let sp = Span::synthetic();
    let arr_f = EdgeFact::typed(ZirType::Array(Box::new(ZirType::Int)));
    let mut b = ModuleBuilder::new();
    let (fid, rid, ps) = b.begin_function(
        interner.intern("concat_arr"),
        &[ParamSpec::new(arr_f.clone()), ParamSpec::new(arr_f.clone())],
        true,
        sp,
    )?;
    b.set_entry(fid);
    let (_, out) = b.emit_prim(rid, PrimOp::ArrayConcat, &[ps[0], ps[1]], arr_f.clone(), sp)?;
    b.set_region_results(rid, &[out])?;

    // Unique-LHS variant: `ArrayPush(lhs, 0)` yields a unique `rc==1` `PVecRoot` of len `N+1 >= N`,
    // exercising `rt_coll.rs:402-419` (`lhs_unique_pvec` in-place `pvec_push` path).
    let (fid_u, rid_u, psu) = b.begin_function(
        interner.intern("concat_arr_unique_lhs"),
        &[ParamSpec::new(arr_f.clone()), ParamSpec::new(arr_f.clone())],
        false,
        sp,
    )?;
    let (_, z) = b.emit_const(rid_u, ConstVal::Int(Int::from(0)), bounded_i64(0, 0), sp)?;
    let (_, uniq_l) = b.emit_prim(rid_u, PrimOp::ArrayPush, &[psu[0], z], arr_f.clone(), sp)?;
    let (_, out_u) = b.emit_prim(rid_u, PrimOp::ArrayConcat, &[uniq_l, psu[1]], arr_f, sp)?;
    b.set_region_results(rid_u, &[out_u])?;

    let m = b.finish();
    validate_module(&m)?;
    let rc = plan_module_rc(&m)?;
    let jit = JitModule::compile(
        &m,
        &rc,
        JitConfig {
            opt_level: OptLevel::Speed,
            enable_proof_opts: true,
            atoms,
        },
    )?;
    Ok((jit, fid, fid_u))
}

#[test]
#[expect(unsafe_code, reason = "test exercises unsafe raw-Word RtHeap/JIT APIs")]
fn bf6b_c6_15_s6_24_s6_25_scaling_and_negative_controls() -> TestRes {
    // 1. C6-15: Caller loop invoking unboxed pure self-tail `i64` callee (`ExpectZero`).
    let (c6_jit, c6_fid) = build_c6_15_caller_loop_jit()?;
    // SAFETY: Test operates on live Words allocated in this test's RtHeap.
    unsafe {
        let rep_c6 = check_scaling_fresh(
            "zed_codegen_c6_15_unboxed_i64_callee_loop_expect_zero",
            2_000,
            5,
            |n| (n as i64, RtContext::new(32)),
            |(reps, mut rt)| {
                let w = c6_jit
                    .call_func(c6_fid, &mut rt, &[Word::int(reps)])
                    .expect("c6_15 caller loop");
                assert_eq!(w, Word::int(reps * 55));
                black_box((rt, w))
            },
        )?;
        log_report(&rep_c6);
        rep_c6.assert_work(WorkExpectation::Linear { min_ratio: 4.0 })?;
        rep_c6.assert_bytes(BytesExpectation::ExpectZero)?;
        assert!(rep_c6.work_ratio <= PREFERRED_RATIO);
    }

    // 2. S6-24: Warm `RuntimeArchiveCache::ensure` is `O(1)` (`<= 1.5x`) vs uncached negative control.
    let (_d64, cfg64, warm64) = build_synthetic_archive_ws(64)?;
    let (_d512, cfg512, warm512) = build_synthetic_archive_ws(512)?;

    let rep_warm = check_scaling_fresh(
        "zed_codegen_s6_24_archive_cache_warm_o1",
        64,
        5,
        |n| {
            if n == 64 {
                (cfg64.clone(), warm64.clone())
            } else {
                (cfg512.clone(), warm512.clone())
            }
        },
        |(cfg, mut cache)| {
            let mut hits = Vec::with_capacity(64);
            for _ in 0..64 {
                let arch = cache.ensure(&cfg).expect("warm ensure");
                assert!(arch.cached_hit);
                hits.push(arch);
            }
            black_box((cache, hits))
        },
    )?;
    log_report(&rep_warm);
    rep_warm.assert_work(WorkExpectation::Sublinear { max_ratio: 1.5 })?;
    if let Some(br) = rep_warm.bytes_ratio {
        assert!(br <= 1.5, "warm archive cache bytes {:.2}x > 1.5x", br);
    }

    // Uncached negative control: `cache.invalidate()` forces full O(N) source-tree BLAKE3 hashing.
    let rep_uncached = check_scaling_fresh(
        "zed_codegen_s6_24_archive_cache_uncached_negative_control",
        64,
        5,
        |n| {
            let (cfg, mut cache) = if n == 64 {
                (cfg64.clone(), warm64.clone())
            } else {
                (cfg512.clone(), warm512.clone())
            };
            cache.invalidate();
            (cfg, cache)
        },
        |(cfg, mut cache)| {
            let arch = cache.ensure(&cfg).expect("uncached ensure");
            assert!(arch.cached_hit);
            black_box((cache, arch))
        },
    )?;
    log_report(&rep_uncached);
    assert!(
        rep_uncached
            .assert_work(WorkExpectation::Sublinear { max_ratio: 1.5 })
            .is_err(),
        "uncached archive ensure must fail O(1) <= 1.5x bound: {rep_uncached:?}"
    );
    assert!(
        rep_uncached.work_ratio >= 4.0,
        "uncached archive hashing must scale linearly with source count, got {:.2}x",
        rep_uncached.work_ratio
    );

    // 3. S6-25: `PrimOp::ArrayConcat` / `zed_jit_pvec_concat_owned` (`1024 -> 8192`, `live_objects == 0`),
    //    covering both shared-LHS bulk concat and unique-LHS in-place `pvec_push` concat.
    let (concat_jit, concat_fid, concat_uniq_fid) = build_pvec_concat_jit()?;
    // SAFETY: Test operates on live Words allocated in this test's RtHeap; Drop guard runs outside PMU.
    unsafe {
        for (name, fid, extra_len) in [
            (
                "zed_codegen_s6_25_pvec_concat_owned_1024_to_8192",
                concat_fid,
                0usize,
            ),
            (
                "zed_codegen_s6_25_pvec_concat_unique_lhs_1024_to_8192",
                concat_uniq_fid,
                1usize,
            ),
        ] {
            let rep_concat = check_scaling_fresh(
                name,
                1_024,
                5,
                |n| {
                    let mut rt = RtContext::default();
                    let l_items: Vec<Word> = (0..n as i64).map(Word::int).collect();
                    let r_items: Vec<Word> = (n as i64..(2 * n) as i64).map(Word::int).collect();
                    let lhs = rt.heap.alloc_pvec(&l_items).expect("alloc lhs pvec");
                    let rhs = rt.heap.alloc_pvec(&r_items).expect("alloc rhs pvec");
                    (n, rt, lhs, rhs)
                },
                |(n, mut rt, lhs, rhs)| {
                    let out = concat_jit
                        .call_func(fid, &mut rt, &[lhs, rhs])
                        .expect("pvec concat");
                    assert_eq!(
                        rt.heap.pvec_len(out).expect("pvec_len"),
                        (2 * n + extra_len) as u64
                    );
                    black_box(ConcatDropGuard { rt, lhs, rhs, out })
                },
            )?;
            log_report(&rep_concat);
            rep_concat.assert_work(WorkExpectation::Linear { min_ratio: 4.0 })?;
            rep_concat.assert_bytes(BytesExpectation::MustAllocate)?;
            assert!(rep_concat.work_ratio <= PREFERRED_RATIO);
            if let Some(br) = rep_concat.bytes_ratio {
                assert!(br <= PREFERRED_RATIO, "{name} bytes {:.2}x > 9.0x", br);
            }
        }
    }

    // 4. Negative controls: quadratic work rejection & ExpectZero allocation rejection.
    let quad = check_scaling(
        "zed_codegen_bf6b_quadratic_negative_control",
        256,
        3,
        |n| (0..n as u64).collect::<Vec<u64>>(),
        |xs| {
            let mut acc = 0u64;
            for &x in xs {
                for &y in xs {
                    acc = acc.wrapping_add(black_box(x ^ y));
                }
            }
            black_box(acc)
        },
    );
    assert!(
        matches!(quad, Err(BenchError::WorkLimitExceeded { .. })),
        "quadratic negative control must fail with WorkLimitExceeded, got {quad:?}"
    );

    let alloc_neg = check_scaling(
        "zed_codegen_bf6b_expect_zero_negative_control",
        256,
        3,
        |n| n,
        |&n| black_box(vec![1u64; n]),
    )?;
    assert!(
        alloc_neg
            .assert_bytes(BytesExpectation::ExpectZero)
            .is_err(),
        "allocating closure must fail BytesExpectation::ExpectZero"
    );
    Ok(())
}
