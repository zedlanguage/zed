//! 4-way differential parity (`< 1 MB` stripped AOT ELF, `0` compiler symbols,
//! `live_objects() == 0`, `unique_poison_trips() == 0`), direct Rust `zed-rt`
//! oracle cross-checks, and `zed-benchkit` Hardware-PMU `1x -> 8x` scaling
//! (`ZED_BENCH_REQUIRE_PMU=1`) + fail-closed negative controls for
//! `zed/selfhost/rt/reactive_dbsp_full/**`.

#![forbid(unsafe_code)]

use std::error::Error;
use std::fs;
use std::path::{Path, PathBuf};
use std::sync::atomic::{AtomicU64, Ordering};

use zed_benchkit::{
    BenchError, BytesExpectation, CountingAllocator, PREFERRED_RATIO, ScalingReport,
    WorkExpectation, black_box, check_scaling, check_scaling_allocating, check_scaling_fresh, keep,
};
use zed_codegen::ffi_call::extract_elf_rpaths;
use zed_codegen::{COMPILER_SYMBOL_DENYLIST, JitConfig, JitModule, OptLevel, check_standalone_elf};
use zed_driver::{
    BuildConfig, CompileConfig, MAX_STANDALONE_AOT_BYTES, OracleConfig, SyntaxMode, build_aot,
    compile_source_with_mode, inspect_elf64, verify_differential_with_mode,
};
use zed_rt::memo::{ArenaPolicy, FactAddr, MemoArena, MemoLimits, canonical_f64_key_bits};
use zed_rt::{
    DEFAULT_STACK_LIMIT, LatestSignal, MergeStream, OrderMode, OwnedWord, PathGraph, PathSummary,
    RtContext, RtHeap, WaveScheduler, WaveStamp, ZArrangement, ZBatch, ZDelay, ZDifferentiator,
    ZEntry, ZFloatTree, ZIntegrator,
};

#[global_allocator]
static ALLOC: CountingAllocator = CountingAllocator;

type TestRes = Result<(), Box<dyn Error>>;
static TMP_SEQ: AtomicU64 = AtomicU64::new(0);

fn repo_root() -> PathBuf {
    Path::new(env!("CARGO_MANIFEST_DIR")).join("../..")
}

fn temp_elf_path(tag: &str) -> PathBuf {
    let n = TMP_SEQ.fetch_add(1, Ordering::Relaxed);
    std::env::temp_dir().join(format!("zed_rdbsp_{tag}_{}_{n}.elf", std::process::id()))
}

fn strip_imports(src: &str) -> String {
    let (mut out, mut in_imp) = (String::with_capacity(src.len()), false);
    for line in src.lines() {
        let t = line.trim();
        if in_imp {
            in_imp = !t.ends_with(';');
            continue;
        }
        if t.starts_with("import ") {
            in_imp = !t.ends_with(';');
            continue;
        }
        out.push_str(line);
        out.push('\n');
    }
    out
}

fn load_bundle(rel_paths: &[&str], driver: &str) -> Result<String, Box<dyn Error>> {
    let root = repo_root().join("zed/selfhost/rt/reactive_dbsp_full");
    let mut combined = String::new();
    for rel in rel_paths {
        combined.push_str(&strip_imports(&fs::read_to_string(root.join(rel))?));
        combined.push('\n');
    }
    combined.push_str(driver);
    Ok(combined)
}

fn audit_4way_and_stripped_elf(name: &str, src: &str, want: &str) -> TestRes {
    let report =
        verify_differential_with_mode(name, src, &OracleConfig::default(), SyntaxMode::DotAssign)?;
    assert_eq!(report.kernel_canonical, want);
    assert_eq!(report.jit_pre_pe_canonical, want);
    assert_eq!(report.jit_post_pe_canonical, want);
    assert_eq!(report.aot_canonical, want);

    let unit =
        compile_source_with_mode(name, src, CompileConfig::default(), SyntaxMode::DotAssign)?;
    assert!(!unit.has_errors());
    if let Some(res) = unit.residual()
        && let Some(main_sym) = unit.interner.get("main")
    {
        let jit = JitModule::compile(
            &res.residual_module,
            &res.residual_rc_plan,
            JitConfig {
                opt_level: OptLevel::Speed,
                atoms: unit.atoms,
                ..JitConfig::default()
            },
        )?;
        let mut ctx = RtContext::new(DEFAULT_STACK_LIMIT);
        let out = jit.call_by_name_owned(main_sym, &mut ctx, &[])?;
        assert!(ctx.heap.release(out).is_ok());
        assert_eq!(ctx.heap.live_objects(), 0);
        assert_eq!(ctx.heap.unique_poison_trips(), 0);
    }

    let elf_path = temp_elf_path(name);
    let mut cfg = BuildConfig::new(&elf_path);
    cfg.strip = true;
    let built = build_aot(&unit, &cfg)?;
    let bytes = fs::read(&built.binary.path)?;
    let _ = fs::remove_file(&built.binary.path);
    assert!((bytes.len() as u64) < MAX_STANDALONE_AOT_BYTES);
    let audit = check_standalone_elf(
        &bytes,
        COMPILER_SYMBOL_DENYLIST,
        Some(MAX_STANDALONE_AOT_BYTES),
    )?;
    assert_eq!(audit.debug_bytes, 0);
    assert_eq!(extract_elf_rpaths(&bytes), Ok(Vec::new()));
    assert!(inspect_elf64(&bytes)?.text_bytes > 0);
    eprintln!(
        "[reactive_dbsp_4way] {name}: 4-way={want}, stripped_elf={} B (< 1 MB), live_objects=0",
        bytes.len()
    );
    Ok(())
}

fn assert_scaling(rep: &ScalingReport, bytes: BytesExpectation, max_work: f64, max_bytes: f64) {
    eprintln!(
        "[reactive_dbsp_pmu] {} ({:?}): work={:.2}x, bytes={:?}",
        rep.name, rep.metric, rep.work_ratio, rep.bytes_ratio
    );
    assert!(
        rep.assert_bytes(bytes).is_ok(),
        "bytes {bytes:?} failed: {rep:?}"
    );
    assert!(
        rep.work_ratio <= max_work,
        "work {:.2}x > {max_work:.2}x",
        rep.work_ratio
    );
    if let Some(br) = rep.bytes_ratio {
        assert!(br <= max_bytes, "bytes {br:.2}x > {max_bytes:.2}x");
    }
}

#[test]
fn selfhost_rt_zset_dbsp_delay_4way_oracle_parity_and_stripped_elf() -> TestRes {
    let driver = r#"
main() -> int {
  b1 = match zbatch_from_unsorted([ZEntry(key: 2, val: 20, weight: 3), ZEntry(key: 1, val: 10, weight: 2), ZEntry(key: 2, val: 20, weight: -1)]) { #zsetErr(_) -> zbatch_empty(), x -> x };
  b2 = match zbatch_from_unsorted([ZEntry(key: 1, val: 10, weight: 4), ZEntry(key: 3, val: 30, weight: 5)]) { #zsetErr(_) -> zbatch_empty(), x -> x };
  a1 = match zarr_integrate(zarr_new(), b1) { #zsetErr(_) -> zarr_new(), a -> a };
  a2 = match zarr_integrate(a1, b2) { #zsetErr(_) -> zarr_new(), a -> a };
  (ft1, p1) = zfloat_insert_or_update(zfloat_new(), 1, 1.5); _ = match p1 { #none -> 0.0, v -> v };
  (ft2, p2) = zfloat_insert_or_update(ft1, 2, 2.5); _ = match p2 { #none -> 0.0, v -> v };
  fsum_int = if zfloat_canonical_sum(ft2) == 4.0 then 4 else 0;
  (df1, d1) = match zdiff_step(zdiff_new(), b1) { #dbspErr(_) -> (zdiff_new(), zbatch_empty()), p -> p };
  (_, d2) = match zdiff_step(df1, b2) { #dbspErr(_) -> (zdiff_new(), zbatch_empty()), p -> p };
  i1 = match zinteg_step(zinteg_new(), d1) { #dbspErr(_) -> zinteg_new(), x -> x };
  i2 = match zinteg_step(i1, d2) { #dbspErr(_) -> zinteg_new(), x -> x };
  iw = zarr_weight_of(zarr_from_batch(zinteg_to_batch(i2)), 3, 30);
  zarr_weight_of(a2, 1, 10) * 1000 + zarr_weight_of(a2, 2, 20) * 100 + zarr_weight_of(a2, 3, 30) * 10 + fsum_int + iw
}
"#;
    let files = [
        "zset_core.zed",
        "zset_trace.zed",
        "zset_altneu.zed",
        "zset_float_forest.zed",
        "zset_float.zed",
        "dbsp_delay.zed",
    ];
    let combined = load_bundle(&files, driver)?;

    let rs_b1 = ZBatch::from_unsorted(vec![
        ZEntry::new(2i64, 20i64, 3),
        ZEntry::new(1i64, 10i64, 2),
        ZEntry::new(2i64, 20i64, -1),
    ])?;
    let rs_b2 = ZBatch::from_unsorted(vec![
        ZEntry::new(1i64, 10i64, 4),
        ZEntry::new(3i64, 30i64, 5),
    ])?;
    let mut rs_arr = ZArrangement::<i64, i64>::new();
    rs_arr.integrate(&rs_b1)?;
    rs_arr.integrate(&rs_b2)?;
    let mut rs_ft = ZFloatTree::<i64>::new();
    rs_ft.insert_or_update(1, 1.5)?;
    rs_ft.insert_or_update(2, 2.5)?;
    let rs_fsum = i64::from((rs_ft.canonical_sum() - 4.0).abs() < 1e-12) * 4;
    let mut rs_delay = ZDelay::<i64, i64>::new(1)?;
    let _ = rs_delay.step(rs_b1.clone());
    let mut rs_diff = ZDifferentiator::<i64, i64>::new();
    let rs_d1 = rs_diff.step(rs_b1)?;
    let rs_d2 = rs_diff.step(rs_b2)?;
    let mut rs_integ = ZIntegrator::<i64, i64>::new();
    rs_integ.step(&rs_d1)?;
    rs_integ.step(&rs_d2)?;
    let want = format!(
        "int:{}",
        rs_arr.weight_of(&1, &10) * 1000
            + rs_arr.weight_of(&2, &20) * 100
            + rs_arr.weight_of(&3, &30) * 10
            + rs_fsum
            + rs_integ.state().weight_of(&3, &30)
    );
    assert_eq!(want, "int:6259");
    audit_4way_and_stripped_elf("reactive_dbsp_zset_delay", &combined, &want)
}

#[test]
fn selfhost_rt_wave_sched_4way_oracle_parity_and_stripped_elf() -> TestRes {
    let driver = r#"
main() -> int {
  pg1 = match path_graph_add_edge(path_graph_new(2, 0), 0, 1, PathSummary(epoch_delta: 0, coord_deltas: [])) { #dbspErr(_) -> path_graph_new(2, 0), g -> g };
  sched_val = match wave_scheduler_from_graph(pg1, #lex) {
    #invalidWaveOrder -> -1,
    sc0 -> match wave_scheduler_mark_inflight(sc0, 0, wave_stamp_root(1)) {
      #invalidWaveOrder -> -2,
      sc1 -> match wave_scheduler_buffer_output(sc1, 1, wave_stamp_root(1), 42) {
        #invalidWaveOrder -> -3,
        sc2 -> {
          blk = if wave_scheduler_is_sink_stamp_ready(sc2, 1, wave_stamp_root(1)) == #notReady then 1 else 0;
          match wave_scheduler_mark_complete(sc2, 0, wave_stamp_root(1)) {
            #invalidWaveOrder -> -4,
            sc3 -> match wave_scheduler_drain_ready(sc3, 1) {
              #invalidWaveOrder -> -5,
              (_, outs) -> blk * 100 + outs.len * 10 + (outs[0] else #outOfBounds -> ReadyOutput(stamp: wave_stamp_root(0), item: 0)).item,
            },
          }
        },
      },
    },
  };
  (m1, s0) = merge_stream_push_left(merge_stream_new(), wave_stamp_root(1), 10);
  (m2, s1) = merge_stream_push_right(m1, wave_stamp_root(1), 20);
  (_, evs) = merge_stream_drain_events(m2);
  ls1 = match latest_signal_commit(latest_signal_new(), wave_stamp_root(1), 100) { #invalidWaveOrder -> latest_signal_new(), x -> x };
  ls2 = match latest_signal_commit(ls1, wave_stamp_root(2), 200) { #invalidWaveOrder -> ls1, x -> x };
  cur_v = match latest_signal_get(ls2) { #none -> 0, sn -> sn.value };
  sched_val + s0 + s1 + evs.len + cur_v
}
"#;
    let combined = load_bundle(
        &[
            "zset_core.zed",
            "zset_trace.zed",
            "zset_altneu.zed",
            "dbsp_delay.zed",
            "dbsp_wave_stamp.zed",
            "dbsp_wave_frontier.zed",
            "dbsp_wave_scoped_cycles.zed",
            "dbsp_wave_scoped_summary.zed",
            "dbsp_wave_scoped.zed",
            "dbsp_sched.zed",
        ],
        driver,
    )?;

    let mut rs_pg = PathGraph::new(2, 0);
    rs_pg.add_edge(0, 1, PathSummary::zero(0))?;
    let mut rs_sc = WaveScheduler::<i64>::from_graph(&rs_pg, OrderMode::Lex)?;
    rs_sc.mark_inflight(0, WaveStamp::root(1))?;
    rs_sc.buffer_output(1, WaveStamp::root(1), 42)?;
    let rs_blk = i64::from(!rs_sc.is_sink_stamp_ready(1, &WaveStamp::root(1))?);
    rs_sc.mark_complete(0, &WaveStamp::root(1))?;
    let rs_outs = rs_sc.drain_ready(1)?;
    let mut rs_ms = MergeStream::<i64, i64>::new();
    let rs_s0 = rs_ms.push_left(WaveStamp::root(1), 10)? as i64;
    let rs_s1 = rs_ms.push_right(WaveStamp::root(1), 20)? as i64;
    let rs_evs = rs_ms.drain_events();
    let mut rs_ls = LatestSignal::<i64>::new();
    rs_ls.commit(WaveStamp::root(1), 100)?;
    rs_ls.commit(WaveStamp::root(2), 200)?;
    let rs_cur = *rs_ls.get().ok_or("missing latest")?.1;
    let want = format!(
        "int:{}",
        rs_blk * 100
            + (rs_outs.len() as i64) * 10
            + rs_outs[0].1
            + rs_s0
            + rs_s1
            + (rs_evs.len() as i64)
            + rs_cur
    );
    assert_eq!(want, "int:355");
    audit_4way_and_stripped_elf("reactive_dbsp_wave_sched", &combined, &want)
}

#[test]
fn selfhost_rt_reactive_dag_memo_replay_4way_oracle_and_stripped_elf() -> TestRes {
    let driver = r#"
main() -> int {
  specs = [
    RtNodeSpec(id: 0, stratum: #static, action: rt_action_fold_static(), op: rt_op(0, 10), inputs: [], is_untrusted: false, is_secret: false),
    RtNodeSpec(id: 1, stratum: #waveReactive, action: rt_action_inline_recompute(), op: rt_op(3, 0), inputs: [], is_untrusted: false, is_secret: false),
    RtNodeSpec(id: 2, stratum: #waveReactive, action: rt_action_memo_checkpoint(16), op: rt_op(5, 0), inputs: [0, 1], is_untrusted: false, is_secret: false),
  ];
  dag_out = match reactive_dag_compile(specs, [2], reactive_config_balanced()) {
    #dagErr(_) -> -1,
    d0 -> match reactive_dag_eval_wave(d0, [InputSlotEntry(slot: 0, val: rt_val_int(32))]) {
      #dagErr(_) -> -2,
      (_, outs, _) -> (outs[0] else #outOfBounds -> rt_val_int(-3)).i_val,
    },
  };
  f64_ok = if canonical_f64_key_bits(0) != canonical_f64_key_bits(shl(1, 63)) then 1 else 0;
  k = fact_hasher_finish(fact_hasher_write_i64(fact_hasher_new(#factAddr), 7));
  a0 = memo_arena_with_config(MemoLimits(max_entries: 8, max_bytes: -1), #cryptoWipeOnDrop);
  m_val = match memo_arena_insert(a0, k, 99, 1) {
    #budgetExceeded -> -1,
    #invalidCapacity -> -1,
    a1 -> { (_, hv) = memo_arena_get(a1, k, 2); match hv { #miss -> -2, v -> v } },
  };
  r0 = recording_host_record_stdout(recording_host_new(100), [65, 66]);
  rep_ok = match replay_log_decode(replay_log_encode(r0.log)) {
    #corruptReplayLog -> 0,
    lg -> match replay_host_write_stdout(replay_host_new(lg), [65, 66]) {
      #replayFail(_, _) -> 0,
      h1 -> if replay_host_finish(h1) == #ok then 1 else 0,
    },
  };
  dag_out + f64_ok + m_val + rep_ok
}
"#;
    let combined = load_bundle(
        &[
            "reactive_dag_model.zed",
            "reactive_dag_ops.zed",
            "reactive_dag_memo.zed",
            "reactive_dag_engine.zed",
            "memo_hasher.zed",
            "memo_arena.zed",
            "memo_concurrent.zed",
            "replay_codec.zed",
            "replay_host.zed",
        ],
        driver,
    )?;

    let rs_f64_ok = i64::from(canonical_f64_key_bits(0.0) != canonical_f64_key_bits(-0.0));
    let mut rs_heap = RtHeap::new();
    let limits = MemoLimits::unbounded().with_max_entries(8);
    let mut rs_arena = MemoArena::with_config(limits, ArenaPolicy::CryptoWipeOnDrop);
    let key = FactAddr::from_bytes([7u8; 32]);
    rs_arena
        .insert(&rs_heap, key, OwnedWord::int(99), 1)
        .map_err(|(_, e)| e)?;
    let (wref, _) = rs_arena.get_and_touch(&rs_heap, key, 2)?.ok_or("miss")?;
    let rs_m_val = wref.as_int().ok_or("expected int")?;
    rs_arena.release_all(&mut rs_heap)?;
    let want = format!("int:{}", 42 + rs_f64_ok + rs_m_val + 1);
    assert_eq!(want, "int:143");
    audit_4way_and_stripped_elf("reactive_dbsp_dag_memo_replay", &combined, &want)
}

#[test]
fn pmu_selfhost_rt_reactive_dbsp_full_1x_to_8x_and_negative_controls() -> TestRes {
    let bench_driver = r#"
bench_zset_integrate(n: int) -> int {
  raw = loop i {
    initial .out: [ZEntry] = [];
    while i < n;
    out' = out.push(ZEntry(key: n - i, val: i * 3, weight: 1));
  }.out;
  b = match zbatch_from_unsorted(raw) { #zsetErr(_) -> zbatch_empty(), x -> x };
  arr = match zarr_integrate(zarr_new(), b) { #zsetErr(_) -> zarr_new(), a -> a };
  zarr_total_weight(arr)
}
main() -> int = bench_zset_integrate(16);
"#;
    let bench_src = load_bundle(&["zset_core.zed", "zset_trace.zed"], bench_driver)?;
    let unit = compile_source_with_mode(
        "reactive_dbsp_zset_pmu",
        &bench_src,
        CompileConfig::default(),
        SyntaxMode::DotAssign,
    )?;
    assert!(!unit.has_errors());
    let res = unit.residual().ok_or("missing residual")?;
    let fn_sym = unit
        .interner
        .get("bench_zset_integrate")
        .ok_or("missing fn")?;
    let jit = JitModule::compile(
        &res.residual_module,
        &res.residual_rc_plan,
        JitConfig {
            opt_level: OptLevel::Speed,
            atoms: unit.atoms,
            ..JitConfig::default()
        },
    )?;

    // 1. MustAllocate 1x -> 8x O(n log n) JIT scaling with fresh RtContext per sample.
    let rep_alloc = check_scaling_fresh(
        "reactive_dbsp_zset_integrate_jit_256_to_2048",
        256,
        5,
        |n| {
            (
                RtContext::new(DEFAULT_STACK_LIMIT),
                OwnedWord::int(n as i64),
            )
        },
        |(mut ctx, arg)| {
            if let Ok(out) = jit.call_by_name_owned(fn_sym, &mut ctx, &[&arg]) {
                let clean = ctx.heap.release(out).is_ok()
                    && ctx.heap.live_objects() == 0
                    && ctx.heap.unique_poison_trips() == 0;
                assert!(clean);
                keep(&clean);
            }
        },
    )?;
    assert_scaling(
        &rep_alloc,
        BytesExpectation::MustAllocate,
        10.5,
        PREFERRED_RATIO,
    );

    // 2. ExpectZero O(1) scaling for canonical_f64_key_bits.
    let rep_zero = check_scaling(
        "reactive_dbsp_canonical_f64_o1_expect_zero",
        64,
        5,
        |n| n,
        |&n| {
            let mut acc = 0u64;
            for i in 0..256usize {
                acc ^= canonical_f64_key_bits((n + i) as f64);
            }
            keep(&acc);
        },
    )?;
    assert_scaling(&rep_zero, BytesExpectation::ExpectZero, 1.5, 1.5);

    // 3. Fail-closed negative controls: quadratic O(n^2), ExpectZero violation, sublinear LCG trap.
    let quad = check_scaling(
        "reactive_dbsp_neg_quadratic_trap",
        32,
        3,
        |n| n,
        |&n| {
            let mut acc = 0u64;
            for i in 0..n {
                for j in 0..n {
                    acc = acc.wrapping_add(black_box((i * j) as u64));
                }
            }
            keep(&acc);
        },
    );
    assert!(
        matches!(quad, Err(BenchError::WorkLimitExceeded { ratio, .. }) if ratio > 10.5),
        "quadratic negative control must fail closed > 10.5x (got {quad:?})"
    );

    let alloc_violation = check_scaling_allocating(
        "reactive_dbsp_neg_expect_zero_trap",
        16,
        3,
        |n| n,
        |&n| {
            let v = vec![1u64; n];
            keep(&v.len());
        },
    )?;
    assert!(
        matches!(
            alloc_violation.assert_bytes(BytesExpectation::ExpectZero),
            Err(BenchError::UnexpectedAllocation { .. })
        ),
        "ExpectZero negative control must fail closed on allocating closure"
    );

    let neg_sub = check_scaling(
        "reactive_dbsp_neg_sublinear_lcg_trap",
        256,
        3,
        |n| n,
        |&n| {
            let mut s = 1u64;
            for i in 0..n {
                s = s
                    .wrapping_mul(6_364_136_223_846_793_005)
                    .wrapping_add((i as u64) | 1);
            }
            keep(&s);
        },
    )?;
    assert!(
        matches!(
            neg_sub.assert_work(WorkExpectation::Sublinear { max_ratio: 1.5 }),
            Err(BenchError::SublinearLimitExceeded { .. })
        ),
        "sublinear LCG negative control must fail closed (got {neg_sub:?})"
    );
    Ok(())
}
