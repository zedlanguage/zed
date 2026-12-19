//! Idiomatic zero-magic audit for `zed/lib/{cluster,preimage,sim,codec_wire}`:
//! 4-way differential parity (`zed-kernel == Pre-PE JIT == Post-PE JIT == stripped AOT ELF < 1 MB`),
//! zero live heap objects and zero poison trips under `ZED_RT_ASSERT_UNIQUE=1`, and Core-0
//! hardware-PMU `1x -> 8x` scaling (`MustAllocate` + `ExpectZero`) with fail-closed negative
//! controls (`WorkLimitExceeded`, `UnexpectedAllocation`, `UnexpectedZeroBytes`).

#![forbid(unsafe_code)]

use std::error::Error;
use std::fs;
use std::path::{Path, PathBuf};
use std::sync::atomic::{AtomicU64, Ordering};

use zed_benchkit::{
    BenchError, BytesExpectation, CountingAllocator, HARD_LIMIT_RATIO, PREFERRED_RATIO,
    WorkExpectation, WorkMetric, black_box, check_scaling, check_scaling_fresh,
};
use zed_codegen::{JitConfig, JitModule, OptLevel};
use zed_driver::{
    CompileConfig, MAX_STANDALONE_AOT_BYTES, OracleConfig, PackageConfig, compile_source_with_mode,
    link_workspace_to_source, load_workspace_from_file, verify_differential,
};
use zed_rt::{DEFAULT_STACK_LIMIT, OwnedWord, RtContext};
use zed_syntax::SyntaxMode;
use zed_zir::FuncId;

#[global_allocator]
static ALLOC: CountingAllocator = CountingAllocator;

type TestRes = Result<(), Box<dyn Error>>;
static TMP_SEQ: AtomicU64 = AtomicU64::new(0);

const LINEAR_CAP: f64 = if cfg!(debug_assertions) {
    HARD_LIMIT_RATIO
} else {
    PREFERRED_RATIO
};

fn repo_root() -> PathBuf {
    Path::new(env!("CARGO_MANIFEST_DIR")).join("../..")
}

fn load_linked_file(rel_from_repo: &str) -> Result<String, Box<dyn Error>> {
    let p = repo_root().join(rel_from_repo);
    let pkg = PackageConfig {
        syntax_mode: SyntaxMode::DotAssign,
        ..PackageConfig::default()
    };
    let ws = load_workspace_from_file(&p, &pkg)?;
    assert!(!ws.has_errors(), "{rel_from_repo}: {:?}", ws.diagnostics);
    Ok(link_workspace_to_source(&ws))
}

fn link_lib_driver(tag: &str, subdir: &str, entry_src: &str) -> Result<String, Box<dyn Error>> {
    let dir = std::env::temp_dir().join(format!(
        "zed_idiom_cpsc_{tag}_{}_{}",
        std::process::id(),
        TMP_SEQ.fetch_add(1, Ordering::Relaxed)
    ));
    let _ = fs::remove_dir_all(&dir);
    let sub_dst = dir.join(subdir);
    fs::create_dir_all(&sub_dst)?;
    let lib_src = repo_root().join("zed/lib");
    fs::copy(lib_src.join("zed.manifest"), dir.join("zed.manifest"))?;
    for ent in fs::read_dir(lib_src.join(subdir))? {
        let ent = ent?;
        let p = ent.path();
        if p.extension().is_some_and(|e| e == "zed") {
            fs::copy(&p, sub_dst.join(ent.file_name()))?;
        }
    }
    let entry = dir.join("_driver.zed");
    fs::write(&entry, entry_src)?;
    let pkg = PackageConfig {
        syntax_mode: SyntaxMode::DotAssign,
        ..PackageConfig::default()
    };
    let ws = load_workspace_from_file(&entry, &pkg)?;
    let _ = fs::remove_dir_all(&dir);
    assert!(!ws.has_errors(), "{tag}: {:?}", ws.diagnostics);
    Ok(link_workspace_to_source(&ws))
}

struct CompiledMod {
    jit: JitModule,
    fids: Vec<(String, FuncId)>,
}

impl CompiledMod {
    fn compile_file(rel_from_repo: &str, names: &[&str]) -> Result<Self, Box<dyn Error>> {
        let src = load_linked_file(rel_from_repo)?;
        Self::compile_source(rel_from_repo, &src, names)
    }

    fn compile_driver(
        tag: &str,
        subdir: &str,
        entry_src: &str,
        names: &[&str],
    ) -> Result<Self, Box<dyn Error>> {
        let src = link_lib_driver(tag, subdir, entry_src)?;
        Self::compile_source(tag, &src, names)
    }

    fn compile_source(label: &str, src: &str, names: &[&str]) -> Result<Self, Box<dyn Error>> {
        let unit =
            compile_source_with_mode(label, src, CompileConfig::default(), SyntaxMode::DotAssign)?;
        assert!(
            !unit.has_errors(),
            "compile failed for {label}: parsed={:?} resolved={:?}",
            unit.staged.parsed.errors,
            unit.staged.resolved.errors
        );
        let res = unit.staged.residual.as_ref().ok_or("missing residual")?;
        let mut fids = Vec::with_capacity(names.len());
        for &nm in names {
            let sym = unit
                .interner
                .get(nm)
                .ok_or_else(|| format!("missing `{nm}`"))?;
            let fid = res
                .residual_module
                .funcs
                .iter_enumerated()
                .find_map(|(id, f)| (f.name == sym).then_some(id))
                .ok_or_else(|| format!("missing residual func `{nm}`"))?;
            fids.push((nm.to_string(), fid));
        }
        let jit = JitModule::compile(
            &res.residual_module,
            &res.residual_rc_plan,
            JitConfig {
                atoms: unit.atoms,
                opt_level: OptLevel::Speed,
                ..JitConfig::default()
            },
        )?;
        Ok(Self { jit, fids })
    }

    fn fid(&self, name: &str) -> Result<FuncId, Box<dyn Error>> {
        self.fids
            .iter()
            .find_map(|(n, id)| (n == name).then_some(*id))
            .ok_or_else(|| format!("missing `{name}`").into())
    }
}

fn call_and_release(jit: &JitModule, fid: FuncId, ctx: &mut RtContext, args: &[&OwnedWord]) -> u64 {
    let out = jit
        .call_func_owned(fid, ctx, args)
        .unwrap_or_else(|e| unreachable!("JIT call failed: {e:?}"));
    let tag = out.as_ref(&ctx.heap).map_or(0, |r| r.as_word().payload());
    assert!(ctx.heap.release(out).is_ok());
    black_box(tag)
}

fn run_4way_file(tag: &str, rel_from_repo: &str, want: &str) -> TestRes {
    let src = load_linked_file(rel_from_repo)?;
    let rep = verify_differential(tag, &src, &OracleConfig::default())?;
    assert_eq!(rep.kernel_canonical, want, "{tag}: kernel mismatch");
    assert_eq!(rep.jit_pre_pe_canonical, want, "{tag}: pre-PE JIT mismatch");
    assert_eq!(
        rep.jit_post_pe_canonical, want,
        "{tag}: post-PE JIT mismatch"
    );
    assert_eq!(rep.aot_canonical, want, "{tag}: AOT ELF mismatch");
    assert!(
        rep.aot_size_bytes < MAX_STANDALONE_AOT_BYTES,
        "{tag}: aot_size={} >= {}",
        rep.aot_size_bytes,
        MAX_STANDALONE_AOT_BYTES
    );
    assert!(rep.max_check_executions <= 1);
    Ok(())
}

fn check_linear_int_kernel(
    label: &str,
    cm: &CompiledMod,
    fn_name: &str,
    n_small: usize,
) -> TestRes {
    let fid = cm.fid(fn_name)?;
    let rep = check_scaling_fresh(
        label,
        n_small,
        3,
        |n| {
            (
                RtContext::new(DEFAULT_STACK_LIMIT),
                OwnedWord::int(n as i64),
            )
        },
        |(mut ctx, arg)| {
            let tag = call_and_release(&cm.jit, fid, &mut ctx, &[&arg]);
            assert_eq!(
                (ctx.heap.live_objects(), ctx.heap.unique_poison_trips()),
                (0, 0)
            );
            tag
        },
    )?;
    assert!(matches!(rep.metric, WorkMetric::RetiredInstructions));
    rep.assert_work(WorkExpectation::Linear { min_ratio: 4.0 })?;
    rep.assert_bytes(BytesExpectation::MustAllocate)?;
    assert!(
        rep.work_ratio <= LINEAR_CAP,
        "{label}: work_ratio={:.2} > {LINEAR_CAP:.2}",
        rep.work_ratio
    );
    Ok(())
}

#[test]
fn audit_4way_idiom_cluster_preimage_sim_codec_wire() -> TestRes {
    run_4way_file(
        "idiom_cluster_naiad_ship_4way",
        "zed/lib/cluster/naiad_ship_test.zed",
        "int:5",
    )?;
    run_4way_file(
        "idiom_preimage_tiers_4way",
        "zed/lib/preimage/tests.zed",
        "int:11111",
    )?;
    run_4way_file(
        "idiom_sim_wal_fault_4way",
        "zed/lib/sim/sim_test.zed",
        "int:1111",
    )?;
    run_4way_file(
        "idiom_codec_wire_json_4way",
        "zed/lib/codec_wire.zed",
        "int:11",
    )
}

#[test]
fn audit_pmu_linear_scaling_cluster_codec_preimage_sim() -> TestRes {
    // 1. O(n) MustAllocate: zed/lib/codec_wire.zed json_bench_linear (256 -> 2048)
    let cw_mod = CompiledMod::compile_file("zed/lib/codec_wire.zed", &["json_bench_linear"])?;
    check_linear_int_kernel(
        "idiom_codec_wire_json_bench_256_to_2048",
        &cw_mod,
        "json_bench_linear",
        256,
    )?;

    // 2. O(n) MustAllocate: zed/lib/cluster/naiad_ship_test.zed bench_alloc_dbsp_epoch_step (128 -> 1024)
    let cl_mod = CompiledMod::compile_file(
        "zed/lib/cluster/naiad_ship_test.zed",
        &["bench_alloc_dbsp_epoch_step"],
    )?;
    check_linear_int_kernel(
        "idiom_cluster_dbsp_epoch_step_128_to_1024",
        &cl_mod,
        "bench_alloc_dbsp_epoch_step",
        128,
    )?;

    // 3. O(n) MustAllocate: zed/lib/preimage/backlink_index.zed RC=1 .set insert loop (128 -> 1024)
    let bl_mod = CompiledMod::compile_driver(
        "idiom_preimage_bl_bench",
        "preimage",
        r#"
import preimage.backlink_index.{backlink_insert, backlink_new};
bench_backlink_insert(n: int) -> int {
  lp = loop i {
    initial .idx = backlink_new(true, #indexed);
    while i < n;
    idx' = backlink_insert(idx, i, i mod 16) else _ -> idx;
  };
  lp.idx.live_count
}
main() -> int = bench_backlink_insert(16);
"#,
        &["bench_backlink_insert"],
    )?;
    check_linear_int_kernel(
        "idiom_preimage_backlink_insert_128_to_1024",
        &bl_mod,
        "bench_backlink_insert",
        128,
    )?;

    // 4. O(n) MustAllocate: zed/lib/sim/wal_vfs.zed WAL append + bijective .inv recovery (128 -> 1024)
    let sim_mod = CompiledMod::compile_driver(
        "idiom_sim_wal_bench",
        "sim",
        r#"
import sim.wal_vfs.{WalRecord, wal_recover, wal_vfs_append, wal_vfs_fsync, wal_vfs_new};
bench_wal_append_recover(n: int) -> int {
  built = loop i {
    initial .v = wal_vfs_new();
    while i < n;
    r = WalRecord(seq: i, tx_id: i, strength: #transactional, is_commit: true, idem_key: [], payload: [1, 2, 3, 4]);
    v' = wal_vfs_append(v, r);
  };
  v1 = wal_vfs_fsync(built.v);
  wal_recover(v1.durable).committed_tx_count
}
main() -> int = bench_wal_append_recover(4);
"#,
        &["bench_wal_append_recover"],
    )?;
    check_linear_int_kernel(
        "idiom_sim_wal_append_recover_128_to_1024",
        &sim_mod,
        "bench_wal_append_recover",
        128,
    )
}

#[test]
fn audit_pmu_o1_expect_zero() -> TestRes {
    let mut ctx = RtContext::new(DEFAULT_STACK_LIMIT);

    // 1. O(1) ExpectZero: cluster partition_for_key routing (128 -> 1024)
    let cl_mod = CompiledMod::compile_file(
        "zed/lib/cluster/naiad_ship_test.zed",
        &["bench_o1_partition_for_key"],
    )?;
    let fid_part = cl_mod.fid("bench_o1_partition_for_key")?;
    let rep_part = check_scaling(
        "idiom_cluster_partition_o1_zero_alloc",
        128,
        3,
        |n| OwnedWord::int(n as i64),
        |arg| {
            let mut acc = 0u64;
            for _ in 0..64 {
                acc ^= call_and_release(&cl_mod.jit, fid_part, &mut ctx, &[arg]);
            }
            black_box(acc)
        },
    )?;
    assert!(matches!(rep_part.metric, WorkMetric::RetiredInstructions));
    rep_part.assert_work(WorkExpectation::Sublinear { max_ratio: 1.5 })?;
    rep_part.assert_bytes(BytesExpectation::ExpectZero)?;

    // 2. O(1) ExpectZero: preimage Tier-1 bijective_eval (128 -> 1024)
    let pre_mod = CompiledMod::compile_driver(
        "idiom_preimage_o1_bench",
        "preimage",
        r#"
import preimage.invert_tiers.{BijectiveEdge, bijective_eval};
bench_bijective_eval_o1(seed: int) -> int {
  e = BijectiveEdge(kind: #affine, a: -1, b: 1000);
  loop i {
    initial .acc = 0;
    while i < 64;
    v = bijective_eval(e, seed + i) else _ -> 0;
    acc' = acc + v;
  }.acc
}
main() -> int = bench_bijective_eval_o1(1);
"#,
        &["bench_bijective_eval_o1"],
    )?;
    let fid_bij = pre_mod.fid("bench_bijective_eval_o1")?;
    let rep_bij = check_scaling(
        "idiom_preimage_bijective_eval_o1_zero_alloc",
        128,
        3,
        |n| OwnedWord::int(n as i64),
        |arg| {
            let mut acc = 0u64;
            for _ in 0..64 {
                acc ^= call_and_release(&pre_mod.jit, fid_bij, &mut ctx, &[arg]);
            }
            black_box(acc)
        },
    )?;
    assert!(matches!(rep_bij.metric, WorkMetric::RetiredInstructions));
    rep_bij.assert_work(WorkExpectation::Sublinear { max_ratio: 1.5 })?;
    rep_bij.assert_bytes(BytesExpectation::ExpectZero)?;

    assert_eq!(
        (ctx.heap.live_objects(), ctx.heap.unique_poison_trips()),
        (0, 0)
    );
    Ok(())
}

#[test]
fn audit_pmu_negative_controls() -> TestRes {
    // 1. Fail-closed negative control 1: WorkLimitExceeded (deliberate O(n^2))
    let neg_quad = check_scaling(
        "idiom_cpsc_neg_ctrl_quadratic",
        100,
        3,
        |n| n,
        |&n| {
            let mut s = 0u64;
            for i in 0..n as u64 {
                for j in 0..n as u64 {
                    s = s.wrapping_add(black_box(i ^ j));
                }
            }
            black_box(s)
        },
    );
    assert!(matches!(
        neg_quad,
        Err(BenchError::WorkLimitExceeded { .. })
    ));

    // 2. Fail-closed negative control 2: UnexpectedAllocation under ExpectZero
    let neg_alloc = check_scaling(
        "idiom_cpsc_neg_ctrl_unexpected_alloc",
        512,
        3,
        |n| n,
        |&n| {
            let v: Vec<u64> = (0..n as u64).collect();
            black_box(v.len() as u64)
        },
    )?;
    assert!(matches!(
        neg_alloc.assert_bytes(BytesExpectation::ExpectZero),
        Err(BenchError::UnexpectedAllocation { .. })
    ));

    // 3. Fail-closed negative control 3: UnexpectedZeroBytes under MustAllocate
    let neg_zero = check_scaling(
        "idiom_cpsc_neg_ctrl_zero_bytes",
        128,
        3,
        |n| n,
        |&n| black_box((n as u64).wrapping_mul(31)),
    )?;
    assert!(matches!(
        neg_zero.assert_bytes(BytesExpectation::MustAllocate),
        Err(BenchError::UnexpectedZeroBytes { .. })
    ));
    Ok(())
}
