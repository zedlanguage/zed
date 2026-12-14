//! End-to-end integration, 4-way differential parity, 100,000-node constant-stack
//! drop canary, standalone AOT exit-time OS reclaim (`EXIT-nofree`), and fail-closed
//! negative control suite for `R4-02b` (`reuse-opt`, `iter-drop`, `rec-fuse`, `r4-corpus`).

#![forbid(unsafe_code)]

use std::error::Error;
use std::fs;
use std::path::PathBuf;
use std::process::Command;
use std::sync::atomic::{AtomicU64, Ordering};
use std::thread;

use zed_codegen::{
    AotOutputMode, COMPILER_SYMBOL_DENYLIST, JitConfig, JitModule, OptLevel, check_standalone_elf,
    rt_cli::{
        AOT_MODE_EXIT_NOFREE_FLAG, decode_output_mode_and_reclaim, encode_output_mode_and_reclaim,
        finish_owned_exit_reclaim,
    },
};
use zed_diag::Severity;
use zed_driver::middle_end::reuse_fuse_pass::{
    ReuseFuseStats, record_report, run_reuse_fuse_pass, run_reuse_fuse_pass_opts,
    run_reuse_fuse_pass_with, verify_rec_fuse_result, verify_reuse_opt_result,
};
use zed_driver::{
    BuildConfig, CompileConfig, DiagFormat, ExitReclaimError, ExitReclaimPolicy,
    MAX_STANDALONE_AOT_BYTES, MiddleEndLevel, MiddleEndReport, OracleConfig, PortCaps,
    RemarkFilter, RunConfig, SyntaxMode, build_aot, collect_unit_opt_remarks,
    compile_source_with_mode, inspect_elf64, run_jit, verify_differential_with_mode,
};
use zed_hash::Digest;
use zed_intern::Interner;
use zed_opt::rec_fuse::{RecFuseConfig, RecFuseError, RecFuseResult, optimize_rec_fuse};
use zed_opt::reuse::{ReuseOptConfig, ReuseOptError, ReuseOptResult, optimize_reuse};
use zed_rt::{OwnedWord, ResourceFinalizerRegistry, RtContext, RtHeap};
use zed_span::Span;
use zed_verify::{RecFuseKind, verify_rec_fuse_cert};
use zed_zir::{
    AliasClass, ConstVal, EdgeFact, FuncId, ModuleBuilder, ParBoolOp, ParamSpec, RegionKind,
    ZirModule, ZirType, validate_module,
};

type TestRes = Result<(), Box<dyn Error>>;

static TMP_SEQ: AtomicU64 = AtomicU64::new(0);

struct TmpDir(PathBuf);

impl TmpDir {
    fn new(tag: &str) -> Result<Self, Box<dyn Error>> {
        let seq = TMP_SEQ.fetch_add(1, Ordering::Relaxed);
        let dir = std::env::temp_dir().join(format!(
            "zed-r4-reuse-fuse-{tag}-{}-{seq}",
            std::process::id()
        ));
        let _ = fs::remove_dir_all(&dir);
        fs::create_dir_all(&dir)?;
        Ok(Self(dir))
    }
}

impl Drop for TmpDir {
    fn drop(&mut self) {
        let _ = fs::remove_dir_all(&self.0);
    }
}

/// Real `.zed` program in `SyntaxMode::Legacy` exercising all 3 `R4-02b` passes:
/// - `RecDeforest` (`fused_sum`: `sum_list(build_list(n), 10)`)
/// - `TrmcStageFuse` (`fused_two_stage`: `map_list(build_list(n))`)
/// - Value-Hole TRMC (`build_list` and `map_list` standalone constructor-tail recursion)
/// - Whole-loop Perceus in-place reuse (`run_pair` updating `(int, int)` inside `loop`)
const LEGACY_REUSE_FUSE_SRC: &str = r#"
type IntList = #nil | (int, IntList);

build_list(n: int) -> IntList =
    if n <= 0 { #nil } else { (n, build_list(n - 1)) };

map_list(xs: IntList) -> IntList =
    match xs {
        #nil -> #nil,
        (hd, tl) -> (hd * 3 + 2, map_list(tl)),
    };

sum_list(xs: IntList, acc: int) -> int =
    match xs {
        #nil -> acc,
        (hd, tl) -> sum_list(tl, acc + hd),
    };

fused_sum(n: int) -> int = {
    local xs = build_list(n);
    sum_list(xs, 10)
};

fused_two_stage(n: int) -> IntList = {
    local xs = build_list(n);
    map_list(xs)
};

run_pair(n: int) -> (int, int) = {
    local sim = loop t {
        while t < n;
        initial acc: (int, int) = (0, 1);
        acc' = (acc[0] + 1, acc[1] + acc[0]);
    };
    sim.acc
};

main() -> int = {
    local p = run_pair(6);
    local s1 = fused_sum(5);
    local s2 = sum_list(fused_two_stage(5), 0);
    s1 * 1000 + s2 * 10 + (p[0] + p[1])
};
"#;

/// Equivalent real `.zed` program in `SyntaxMode::DotAssign`.
const DOT_ASSIGN_REUSE_FUSE_SRC: &str = r#"
type IntList = #nil | (int, IntList);

build_list(n: int) -> IntList =
    if n <= 0 then #nil else (n, build_list(n - 1));

map_list(xs: IntList) -> IntList =
    match xs {
        #nil -> #nil,
        (hd, tl) -> (hd * 3 + 2, map_list(tl)),
    };

sum_list(xs: IntList, acc: int) -> int =
    match xs {
        #nil -> acc,
        (hd, tl) -> sum_list(tl, acc + hd),
    };

fused_sum(n: int) -> int {
    xs = build_list(n);
    sum_list(xs, 10)
}

fused_two_stage(n: int) -> IntList {
    xs = build_list(n);
    map_list(xs)
}

run_pair(n: int) -> (int, int) {
    sim = loop t {
        initial .acc: (int, int) = (0, 1);
        while t < n;
        (a, b) = acc;
        acc' = (a + 1, b + a);
    };
    sim.acc
}

main() -> int {
    p = run_pair(6);
    s1 = fused_sum(5);
    s2 = sum_list(fused_two_stage(5), 0);
    s1 * 1000 + s2 * 10 + (p[0] + p[1])
}
"#;

fn assert_elf_clean(bytes: &[u8], tag: &str) -> TestRes {
    check_standalone_elf(
        bytes,
        COMPILER_SYMBOL_DENYLIST,
        Some(MAX_STANDALONE_AOT_BYTES),
    )?;
    let info = inspect_elf64(bytes)?;
    for sym in info
        .defined
        .iter()
        .map(|s| s.name.as_str())
        .chain(info.undefined.iter().map(String::as_str))
    {
        let lower = sym.to_ascii_lowercase();
        for &bad in COMPILER_SYMBOL_DENYLIST {
            assert!(
                !lower.contains(bad),
                "[{tag}] compiler symbol `{sym}` leaked into stripped AOT ELF"
            );
        }
    }
    Ok(())
}

#[test]
fn t01_real_zed_legacy_and_dot_assign_reuse_trmc_rec_fuse_and_4way_parity() -> TestRes {
    for (tag, src, mode) in [
        ("legacy_r4_rf", LEGACY_REUSE_FUSE_SRC, SyntaxMode::Legacy),
        (
            "dot_assign_r4_rf",
            DOT_ASSIGN_REUSE_FUSE_SRC,
            SyntaxMode::DotAssign,
        ),
    ] {
        let unit = compile_source_with_mode(
            &format!("{tag}.zed"),
            src,
            CompileConfig::at(MiddleEndLevel::Release),
            mode,
        )?;
        assert!(
            !unit.has_errors(),
            "[{tag}] compile errors:\n{}",
            unit.render_diagnostics(DiagFormat::Plain)
        );
        let rep = unit.middle_end.ok_or("missing middle-end report")?;
        assert!(rep.applied && rep.skipped.is_none(), "[{tag}] {rep}");
        assert!(
            rep.reuse_tokens_paired > 0,
            "[{tag}] expected reuse_tokens_paired > 0, got {rep}"
        );
        assert!(
            rep.trmc_lowered > 0,
            "[{tag}] expected trmc_lowered > 0, got {rep}"
        );
        assert!(
            rep.rec_fusions_verified >= 2,
            "[{tag}] expected rec_fusions_verified >= 2 (RecDeforest + TrmcStageFuse), got {rep}"
        );
        let shown = rep.to_string();
        assert!(shown.contains("reuse_tokens_paired="), "{shown}");
        assert!(shown.contains("trmc_lowered="), "{shown}");
        assert!(shown.contains("rec_fusions_verified="), "{shown}");

        // Verify `--remarks=opt` surfaces TRMC, rec-fuse, and reuse remarks while `--remarks=none` stays empty.
        assert!(
            collect_unit_opt_remarks(&unit, OptLevel::Speed, true, RemarkFilter::None)?.is_empty()
        );
        let opt_remarks =
            collect_unit_opt_remarks(&unit, OptLevel::Speed, true, RemarkFilter::Opt)?;
        assert!(opt_remarks.iter().all(|d| d.severity == Severity::Remark));
        assert!(
            opt_remarks.iter().any(|d| d.code.as_ref() == "R_OPT_TRMC"),
            "[{tag}] missing R_OPT_TRMC in {opt_remarks:?}"
        );
        assert!(
            opt_remarks
                .iter()
                .any(|d| d.code.as_ref() == "R_OPT_REC_FUSE"),
            "[{tag}] missing R_OPT_REC_FUSE in {opt_remarks:?}"
        );
        let reuse_only =
            collect_unit_opt_remarks(&unit, OptLevel::Speed, true, RemarkFilter::Reuse)?;
        assert!(reuse_only.iter().any(|d| d.code.as_ref() == "R_OPT_TRMC"));
        assert!(
            !reuse_only
                .iter()
                .any(|d| d.code.as_ref() == "R_OPT_REC_FUSE")
        );

        // Verify runtime Perceus in-place reuse hits on `run_pair` via Cranelift JIT.
        let res = unit.residual().ok_or("missing residual ZIR")?;
        validate_module(&res.residual_module)?;
        assert!(
            zed_verify::find_multi_use_unique_values(&res.residual_module).is_empty(),
            "[{tag}] unexpected multi-use Unique value in residual module"
        );
        let jit = JitModule::compile(
            &res.residual_module,
            &res.residual_rc_plan,
            JitConfig {
                opt_level: OptLevel::Speed,
                enable_proof_opts: true,
                atoms: unit.atoms,
            },
        )?;
        let run_pair_sym = unit.interner.get("run_pair").ok_or("missing run_pair")?;
        let mut ctx = RtContext::default();
        let n_arg = OwnedWord::int(100);
        let pair_out = jit.call_by_name_owned(run_pair_sym, &mut ctx, &[&n_arg])?;
        assert!(
            ctx.heap.stats().total_reuses >= 90,
            "[{tag}] expected in-place Perceus reuses in run_pair(100), got {:?}",
            ctx.heap.stats()
        );
        ctx.heap.release(pair_out)?;
        assert_eq!(ctx.heap.live_objects(), 0);

        // Full 4-way differential parity across Off, Debug, and Release!
        for level in [
            MiddleEndLevel::Off,
            MiddleEndLevel::Debug,
            MiddleEndLevel::Release,
        ] {
            let ocfg = OracleConfig {
                middle_end: level,
                ..OracleConfig::default()
            };
            let diff =
                verify_differential_with_mode(&format!("{tag}_{level:?}"), src, &ocfg, mode)?;
            assert_eq!(diff.kernel_canonical, "int:25572", "[{tag} {level:?}]");
            assert_eq!(diff.jit_pre_pe_canonical, "int:25572");
            assert_eq!(diff.jit_post_pe_canonical, "int:25572");
            assert_eq!(diff.aot_canonical, "int:25572");
            assert!(diff.aot_size_bytes < MAX_STANDALONE_AOT_BYTES);
            assert!(diff.max_check_executions <= 1);
        }
    }
    Ok(())
}

#[test]
fn t02_100k_constant_stack_trmc_fold_and_intrusive_drop_on_512k_stack() -> TestRes {
    // Compiled real `.zed` program with standalone TRMC `build_list` + tail-recursive `sum_list`
    // AND deforested `fused_sum`, executing 100,000 nodes with `live_objects() == 0` on a strict
    // 512 KiB thread stack (and stripped AOT ELF under `ulimit -s 512`)!
    let src_100k = r#"
type IntList = #nil | (int, IntList);

build_list(n: int) -> IntList =
    if n <= 0 then #nil else (n, build_list(n - 1));

sum_list(xs: IntList, acc: int) -> int =
    match xs {
        #nil -> acc,
        (hd, tl) -> sum_list(tl, acc + hd),
    };

fused_sum(n: int) -> int {
    xs = build_list(n);
    sum_list(xs, 0)
}

main(m: MainArgs) {
    raw = m.args[1] else #outOfBounds -> "100000";
    n = if raw == "100000" then 100000 else 1000;
    total = fused_sum(n);
    m.stdout <- Utf8String(total);
}
"#;
    let unit = compile_source_with_mode(
        "r4_100k_trmc.zed",
        src_100k,
        CompileConfig::at(MiddleEndLevel::Release),
        SyntaxMode::DotAssign,
    )?;
    assert!(
        !unit.has_errors(),
        "{}",
        unit.render_diagnostics(DiagFormat::Plain)
    );
    let rep = unit.middle_end.ok_or("missing report")?;
    assert!(rep.trmc_lowered >= 1, "expected TRMC build_list: {rep}");
    assert!(
        rep.rec_fusions_verified >= 1,
        "expected RecDeforest fused_sum: {rep}"
    );

    // Compile JIT and invoke 100,000-node TRMC build + sum + drop on a 512 KiB stack!
    thread::scope(|s| -> TestRes {
        let handle = thread::Builder::new()
            .name("r4-512k-trmc-drop".to_owned())
            .stack_size(512 * 1024)
            .spawn_scoped(s, || -> Result<(), String> {
                let res = unit
                    .residual()
                    .ok_or_else(|| "missing residual".to_owned())?;
                let jit = JitModule::compile(
                    &res.residual_module,
                    &res.residual_rc_plan,
                    JitConfig {
                        opt_level: OptLevel::Speed,
                        enable_proof_opts: true,
                        atoms: unit.atoms,
                    },
                )
                .map_err(|e| e.to_string())?;
                let build_sym = unit
                    .interner
                    .get("build_list")
                    .ok_or_else(|| "missing build_list".to_owned())?;
                let sum_sym = unit
                    .interner
                    .get("sum_list")
                    .ok_or_else(|| "missing sum_list".to_owned())?;
                let fused_sym = unit
                    .interner
                    .get("fused_sum")
                    .ok_or_else(|| "missing fused_sum".to_owned())?;
                let mut ctx = RtContext::default();
                let n = OwnedWord::int(100_000);

                // 1. Deforested O(1)-stack 100,000-node fold (`0` intermediate list cells!).
                let f_out = jit
                    .call_by_name_owned(fused_sym, &mut ctx, &[&n])
                    .map_err(|e| e.to_string())?;
                if f_out.as_int() != Some(5_000_050_000) {
                    return Err(format!("fused_sum(100000) got {:?}", f_out.as_int()));
                }
                if ctx.heap.live_objects() != 0 {
                    return Err(format!("fused_sum leaked {}", ctx.heap.live_objects()));
                }

                // 2. Materialized 100,000-node linked list built by Value-Hole TRMC, summed by
                //    tail-call loop, then torn down in O(1) stack via IntrusiveDropQueue!
                let list = jit
                    .call_by_name_owned(build_sym, &mut ctx, &[&n])
                    .map_err(|e| e.to_string())?;
                if ctx.heap.live_objects() != 100_000 {
                    return Err(format!(
                        "expected 100,000 live list nodes, got {}",
                        ctx.heap.live_objects()
                    ));
                }
                let z = OwnedWord::int(0);
                let s_out = jit
                    .call_by_name_owned(sum_sym, &mut ctx, &[&list, &z])
                    .map_err(|e| e.to_string())?;
                if s_out.as_int() != Some(5_000_050_000) {
                    return Err(format!("sum_list(100000) got {:?}", s_out.as_int()));
                }
                let mut roots = vec![list];
                let mut res_reg = ResourceFinalizerRegistry::<()>::new();
                let drop_rep = finish_owned_exit_reclaim(
                    &mut ctx,
                    &mut roots,
                    &mut res_reg,
                    &mut (),
                    ExitReclaimPolicy::FullTeardownVerify,
                )
                .map_err(|e| e.to_string())?;
                if drop_rep.freed_objects != 100_000 || ctx.heap.live_objects() != 0 {
                    return Err(format!(
                        "expected 100k freed & 0 live, got {drop_rep:?} live={}",
                        ctx.heap.live_objects()
                    ));
                }
                Ok(())
            })?;
        handle
            .join()
            .map_err(|_| "512 KiB stack thread panicked")?
            .map_err(|e| -> Box<dyn Error> { e.into() })?;
        Ok(())
    })?;

    // Also run the standalone stripped AOT ELF under `ulimit -s 512`!
    let tmp = TmpDir::new("100k_aot")?;
    let exe = tmp.0.join("r4_100k_bin");
    let mut bcfg = BuildConfig::new(exe.clone());
    bcfg.strip = true;
    bcfg.emit_dwarf = false;
    bcfg.port_caps = PortCaps {
        stdout: true,
        stderr: true,
        ..PortCaps::default()
    };
    bcfg.exit_reclaim = ExitReclaimPolicy::FullTeardownVerify;
    let built = build_aot(&unit, &bcfg)?;
    let elf_bytes = fs::read(&built.binary.path)?;
    assert_elf_clean(&elf_bytes, "100k_aot")?;
    let run = Command::new("sh")
        .arg("-c")
        .arg("ulimit -s 512 && exec \"$1\" 100000")
        .arg("sh")
        .arg(&exe)
        .output()?;
    assert!(
        run.status.success(),
        "100k AOT failed under 512 KiB stack: {:?}",
        run
    );
    assert_eq!(String::from_utf8_lossy(&run.stdout).trim(), "5000050000");
    Ok(())
}

#[test]
fn t03_aot_exit_reclaim_nofree_vs_full_verify_and_dag_finalizers() -> TestRes {
    // 1. Standalone AOT ELF returning a materialized linked structure built under BOTH
    //    `ExitReclaimPolicy::FullTeardownVerify` AND `ExitReclaimPolicy::ExitNoFreePure`!
    let src = r#"
type IntList = #nil | (int, IntList);

build_list(n: int) -> IntList =
    if n <= 0 { #nil } else { (n, build_list(n - 1)) };

main() -> IntList = build_list(4096);
"#;
    let unit = compile_source_with_mode(
        "aot_exit_reclaim.zed",
        src,
        CompileConfig::at(MiddleEndLevel::Release),
        SyntaxMode::Legacy,
    )?;
    assert!(!unit.has_errors());
    assert!(unit.middle_end.ok_or("missing report")?.trmc_lowered >= 1);

    let tmp = TmpDir::new("exit_reclaim")?;
    for (label, policy) in [
        ("full_verify", ExitReclaimPolicy::FullTeardownVerify),
        ("exit_nofree", ExitReclaimPolicy::ExitNoFreePure),
    ] {
        let exe = tmp.0.join(format!("bin_{label}"));
        let mut bcfg = BuildConfig::new(exe.clone());
        bcfg.strip = true;
        bcfg.emit_dwarf = false;
        bcfg.output_mode = AotOutputMode::Silent;
        bcfg.exit_reclaim = policy;
        let built = build_aot(&unit, &bcfg)?;
        let elf = fs::read(&built.binary.path)?;
        assert_elf_clean(&elf, label)?;
        let out = Command::new(&exe).output()?;
        assert_eq!(
            out.status.code(),
            Some(0),
            "[{label}] unexpected exit status: {out:?}"
        );
    }

    // 2. Also verify `PrintResult` output under `ExitNoFreePure` matches 4-way differential parity!
    let print_src = r#"
type IntList = #nil | (int, IntList);
build_list(n: int) -> IntList =
    if n <= 0 { #nil } else { (n, build_list(n - 1)) };
main() -> IntList = build_list(4);
"#;
    let diff = verify_differential_with_mode(
        "exit_reclaim_4way",
        print_src,
        &OracleConfig::default(),
        SyntaxMode::Legacy,
    )?;
    let p_unit = compile_source_with_mode(
        "exit_reclaim_print.zed",
        print_src,
        CompileConfig::at(MiddleEndLevel::Release),
        SyntaxMode::Legacy,
    )?;
    let exe_nf = tmp.0.join("bin_print_nofree");
    let mut nf_cfg = BuildConfig::new(exe_nf.clone());
    nf_cfg.strip = true;
    nf_cfg.emit_dwarf = false;
    nf_cfg.output_mode = AotOutputMode::PrintResult;
    nf_cfg.exit_reclaim = ExitReclaimPolicy::ExitNoFreePure;
    let built_nf = build_aot(&p_unit, &nf_cfg)?;
    assert_elf_clean(&fs::read(&built_nf.binary.path)?, "print_nofree")?;
    let nf_run = Command::new(&exe_nf).output()?;
    assert!(nf_run.status.success());
    assert_eq!(
        String::from_utf8_lossy(&nf_run.stdout).trim(),
        diff.kernel_canonical
    );

    // 3. Direct `exit_reclaim_owned_roots` / `finish_owned_exit_reclaim` contract:
    //    - DAG-postorder resource finalizers ALWAYS run before OS reclaim under `ExitNoFreePure`;
    //    - `FullTeardownVerify` fails closed with `ExitReclaimError::HeapLeak` on leaks!
    assert_eq!(
        encode_output_mode_and_reclaim(1, ExitReclaimPolicy::ExitNoFreePure),
        1 | AOT_MODE_EXIT_NOFREE_FLAG
    );
    assert_eq!(
        decode_output_mode_and_reclaim(1 | AOT_MODE_EXIT_NOFREE_FLAG),
        (1, ExitReclaimPolicy::ExitNoFreePure)
    );

    let mut ctx = RtContext::default();
    ctx.heap.set_retire_quantum(2);
    let mut root = OwnedWord::atom(0);
    for i in 1..=64i64 {
        let v = OwnedWord::int(i);
        let next = ctx.heap.alloc_tuple_owned(&[&v, &root])?;
        ctx.heap.release(root).map_err(|e| e.error)?;
        root = next;
    }
    let mut order = Vec::<&'static str>::new();
    let mut reg = ResourceFinalizerRegistry::new();
    let db = reg.register("db", &[], |o: &mut Vec<&'static str>| o.push("db"))?;
    let _stmt = reg.register("stmt", &[db], |o: &mut Vec<&'static str>| o.push("stmt"))?;
    let mut roots = vec![root];
    let rep_full = finish_owned_exit_reclaim(
        &mut ctx,
        &mut roots,
        &mut reg,
        &mut order,
        ExitReclaimPolicy::FullTeardownVerify,
    )?;
    assert_eq!(order, vec!["stmt", "db"]);
    assert_eq!(rep_full.finalizers_run, 2);
    assert_eq!(rep_full.freed_objects, 64);
    assert_eq!(ctx.heap.live_objects(), 0);
    assert_eq!(ctx.heap.retire_quantum(), 2);

    // Leak detection under FullTeardownVerify vs O(1) skip under ExitNoFreePure.
    let mut ctx_leak = RtContext::default();
    let leaked = ctx_leak
        .heap
        .alloc_rope_str_owned("leaked_heap_rope_object")?;
    let mut empty_roots = Vec::new();
    let mut empty_reg = ResourceFinalizerRegistry::<()>::new();
    let err = finish_owned_exit_reclaim(
        &mut ctx_leak,
        &mut empty_roots,
        &mut empty_reg,
        &mut (),
        ExitReclaimPolicy::FullTeardownVerify,
    )
    .err()
    .ok_or("expected HeapLeak under FullTeardownVerify")?;
    assert!(matches!(
        err,
        ExitReclaimError::HeapLeak {
            live_objects: 1,
            ..
        }
    ));
    let mut nf_log = Vec::<&'static str>::new();
    let mut nf_reg = ResourceFinalizerRegistry::new();
    let _ = nf_reg.register("port_close", &[], |o: &mut Vec<&'static str>| {
        o.push("port_close");
    })?;
    let rep_nf = finish_owned_exit_reclaim(
        &mut ctx_leak,
        &mut empty_roots,
        &mut nf_reg,
        &mut nf_log,
        ExitReclaimPolicy::ExitNoFreePure,
    )?;
    assert_eq!(nf_log, vec!["port_close"]);
    assert_eq!(rep_nf.finalizers_run, 1);
    assert_eq!(rep_nf.freed_objects, 0);
    assert_eq!(rep_nf.skipped_pure_objects, 1);
    ctx_leak.heap.release(leaked).map_err(|e| e.error)?;
    assert_eq!(ctx_leak.heap.live_objects(), 0);
    Ok(())
}

#[test]
fn t04_negative_controls_cryptosafe_tampered_certs_and_aliased_purity() -> TestRes {
    // 1. `@cryptosafe` isolation: ZERO transforms on `@cryptosafe` modules in BOTH
    //    `compile_source_with_mode` AND direct `run_reuse_fuse_pass` / `optimize_rec_fuse` / `optimize_reuse`!
    let base_unit = compile_source_with_mode(
        "crypto_base.zed",
        LEGACY_REUSE_FUSE_SRC,
        CompileConfig::at(MiddleEndLevel::Off),
        SyntaxMode::Legacy,
    )?;
    let mut crypto_mod = base_unit
        .residual()
        .ok_or("missing residual")?
        .residual_module
        .clone();
    crypto_mod.ddg_ranks.clear();
    crypto_mod.cryptosafe_funcs.push(FuncId(0));

    let iso_out = run_reuse_fuse_pass(&crypto_mod, &base_unit.interner)?;
    assert!(iso_out.stats.skipped_isolated);
    assert!(iso_out.replaced.is_none());
    assert_eq!(iso_out.stats.reuse_tokens_paired, 0);
    assert_eq!(iso_out.stats.trmc_lowered, 0);
    assert_eq!(iso_out.stats.rec_fusions_verified, 0);

    let rf_crypto = optimize_rec_fuse(&crypto_mod, &base_unit.interner, &RecFuseConfig::release())?;
    assert_eq!(rf_crypto.stats.steps_applied, 0);
    assert_eq!(rf_crypto.cert.before_digest, rf_crypto.cert.after_digest);

    let re_crypto = optimize_reuse(&crypto_mod, &base_unit.interner, &ReuseOptConfig::release())?;
    assert_eq!(re_crypto.stats.trmc_lowered, 0);
    assert_eq!(re_crypto.cert.before_digest, re_crypto.cert.after_digest);

    let mut clean_mod = base_unit
        .residual()
        .ok_or("missing residual")?
        .residual_module
        .clone();
    clean_mod.ddg_ranks.clear();

    // 2. Tampered `RecFuseCert` rejected fail-closed by `rec_fuse_check` and `run_reuse_fuse_pass_with`!
    let rf_ok = optimize_rec_fuse(&clean_mod, &base_unit.interner, &RecFuseConfig::release())?;
    assert!(rf_ok.stats.steps_applied >= 1);
    let mut rf_tampered = rf_ok.clone();
    rf_tampered.cert.cert_digest = Digest::ZERO;
    assert!(
        verify_rec_fuse_cert(
            &clean_mod,
            &rf_tampered.module,
            &rf_tampered.cert,
            &base_unit.interner
        )
        .is_err()
    );
    assert!(verify_rec_fuse_result(&clean_mod, &rf_tampered, &base_unit.interner).is_err());

    let mut rf_count_lie = rf_ok.clone();
    rf_count_lie.stats.steps_applied += 99;
    assert!(verify_rec_fuse_result(&clean_mod, &rf_count_lie, &base_unit.interner).is_err());

    fn tamper_rec_fuse(
        m: &ZirModule,
        i: &Interner,
        c: &RecFuseConfig,
    ) -> Result<RecFuseResult, RecFuseError> {
        let mut r = optimize_rec_fuse(m, i, c)?;
        if let Some(step) = r.cert.steps.first_mut() {
            step.kind = match step.kind {
                RecFuseKind::RecDeforest => RecFuseKind::TrmcStageFuse,
                _ => RecFuseKind::RecDeforest,
            };
        } else {
            r.cert.after_digest = Digest::ZERO;
        }
        Ok(r)
    }
    let err_rf = run_reuse_fuse_pass_with(
        &clean_mod,
        &base_unit.interner,
        true,
        tamper_rec_fuse,
        optimize_reuse,
    )
    .err()
    .ok_or("tampered rec_fuse cert must fail closed")?;
    assert!(
        err_rf.to_string().contains("rec-fuse cert check failed"),
        "unexpected error: {err_rf}"
    );

    // 3. Tampered `ReuseOptCert` rejected fail-closed by `reuse_check` and `run_reuse_fuse_pass_with`!
    let re_ok = optimize_reuse(&clean_mod, &base_unit.interner, &ReuseOptConfig::release())?;
    let mut re_tampered = re_ok;
    re_tampered.cert.cert_digest = Digest::ZERO;
    assert!(verify_reuse_opt_result(&clean_mod, &re_tampered, &base_unit.interner).is_err());

    fn tamper_reuse(
        m: &ZirModule,
        i: &Interner,
        c: &ReuseOptConfig,
    ) -> Result<ReuseOptResult, ReuseOptError> {
        let mut r = optimize_reuse(m, i, c)?;
        r.cert.after_digest = Digest::ZERO;
        Ok(r)
    }
    let err_re = run_reuse_fuse_pass_with(
        &clean_mod,
        &base_unit.interner,
        true,
        optimize_rec_fuse,
        tamper_reuse,
    )
    .err()
    .ok_or("tampered reuse cert must fail closed")?;
    assert!(
        err_re.to_string().contains("reuse cert check failed"),
        "unexpected error: {err_re}"
    );

    // Optimizer error propagation fail-closed controls (rec_fuse & reuse errors).
    fn fail_rec_fuse(
        _m: &ZirModule,
        _i: &Interner,
        _c: &RecFuseConfig,
    ) -> Result<RecFuseResult, RecFuseError> {
        Err(RecFuseError::ParityMismatch { reason: "injected" })
    }
    fn fail_reuse(
        _m: &ZirModule,
        _i: &Interner,
        _c: &ReuseOptConfig,
    ) -> Result<ReuseOptResult, ReuseOptError> {
        Err(ReuseOptError::CertMismatch { reason: "injected" })
    }
    assert!(
        run_reuse_fuse_pass_with(
            &clean_mod,
            &base_unit.interner,
            true,
            fail_rec_fuse,
            optimize_reuse
        )
        .is_err()
    );
    assert!(
        run_reuse_fuse_pass_with(
            &clean_mod,
            &base_unit.interner,
            true,
            optimize_rec_fuse,
            fail_reuse
        )
        .is_err()
    );

    // 4. Non-unique / aliased values NEVER mutated in place (preserving pure value semantics)
    //    across BOTH `Legacy` and `DotAssign`!
    let alias_legacy = r#"
bump_or_keep(keep: bool, p: (int, int)) -> (int, int) =
    if keep { p } else { (p[0] + 10, p[1] + 20) };

main() -> ((int, int), (int, int), (int, int)) = {
    local orig: (int, int) = (5, 7);
    local shared_copy = bump_or_keep(false, orig);
    local unique_reused = bump_or_keep(false, (1, 2));
    (orig, shared_copy, unique_reused)
};
"#;
    let alias_dot = r#"
bump_or_keep(keep: bool, p: (int, int)) -> (int, int) =
    if keep then p else (p[0] + 10, p[1] + 20);

main() -> ((int, int), (int, int), (int, int)) {
    orig: (int, int) = (5, 7);
    shared_copy = bump_or_keep(false, orig);
    unique_reused = bump_or_keep(false, (1, 2));
    (orig, shared_copy, unique_reused)
}
"#;
    let want_alias = "tuple:(tuple:(int:5,int:7),tuple:(int:15,int:27),tuple:(int:11,int:22))";
    for (tag, src, mode) in [
        ("alias_legacy", alias_legacy, SyntaxMode::Legacy),
        ("alias_dot", alias_dot, SyntaxMode::DotAssign),
    ] {
        let rep = verify_differential_with_mode(tag, src, &OracleConfig::default(), mode)?;
        assert_eq!(rep.kernel_canonical, want_alias, "[{tag}]");
        assert_eq!(rep.jit_pre_pe_canonical, want_alias);
        assert_eq!(rep.jit_post_pe_canonical, want_alias);
        assert_eq!(rep.aot_canonical, want_alias);
        assert!(rep.aot_size_bytes < MAX_STANDALONE_AOT_BYTES);
    }

    // 5. Coverage edges: `@fuel(n)` preserves exact fuel parity; `ParBool` skips reshape safely;
    //    `sanitize_multi_use_unique` handles conflicting input `Unique`; invalid ZIR fails closed;
    //    `record_report` maps all 3 fields onto `MiddleEndReport`.
    let fuel_src = r#"
@total @fuel(4)
down_fueled(n: int) -> int | #fuelExhausted =
    if n <= 0 { 0 } else { down_fueled(n - 1) };
main() -> int = down_fueled(10) else #fuelExhausted -> 777;
"#;
    let fuel_unit = compile_source_with_mode(
        "fuel_guard.zed",
        fuel_src,
        CompileConfig::at(MiddleEndLevel::Release),
        SyntaxMode::Legacy,
    )?;
    assert!(!fuel_unit.has_errors());
    let fuel_run = run_jit(&fuel_unit, &RunConfig::default(), None)?;
    assert_eq!(fuel_run.canonical, "int:777");
    assert_eq!(fuel_run.live_objects, 0);

    // Module with `ParBool` node skips reshape safely without corrupting IR.
    let mut par_int = Interner::new();
    let mut pb = ModuleBuilder::new();
    let sp = Span::synthetic();
    let f_bool = EdgeFact::typed(ZirType::Bool);
    let (pfid, prid, pps) = pb.begin_function(
        par_int.intern("par_fn"),
        &[ParamSpec::new(f_bool.clone())],
        true,
        sp,
    )?;
    pb.set_entry(pfid);
    let (b0, _) = pb.create_region(RegionKind::ParBoolBranch, &[])?;
    let (_, t0) = pb.emit_const(b0, ConstVal::Bool(true), f_bool.clone(), sp)?;
    pb.set_region_results(b0, &[t0])?;
    let (b1, _) = pb.create_region(RegionKind::ParBoolBranch, &[])?;
    pb.set_region_results(b1, &[pps[0]])?;
    let (_, pbo) = pb.emit_par_bool(prid, ParBoolOp::And, false, &[], &[b0, b1], f_bool, sp)?;
    pb.set_region_results(prid, &[pbo])?;
    let par_mod = pb.finish();
    let par_out = run_reuse_fuse_pass(&par_mod, &par_int)?;
    assert!(!par_out.stats.skipped_isolated);
    assert_eq!(par_out.stats.trmc_lowered, 0);
    assert_eq!(par_out.stats.rec_fusions_verified, 0);
    assert!(par_out.replaced.is_some());

    // Conflicting multi-use `AliasClass::Unique` input is sanitized cleanly before `rec_fuse`.
    let mut dirty_unique = clean_mod.clone();
    for ef in &mut dirty_unique.edge_facts {
        ef.alias = AliasClass::Unique;
    }
    let san_out = run_reuse_fuse_pass_opts(&dirty_unique, &base_unit.interner, false)?;
    assert!(san_out.replaced.is_some());

    // Invalid ZIR fails closed.
    let bad_mod = ZirModule {
        entry: Some(FuncId(99)),
        ..ZirModule::default()
    };
    assert!(run_reuse_fuse_pass(&bad_mod, &base_unit.interner).is_err());

    // Direct `record_report` check.
    let mut rep_dst = MiddleEndReport::default();
    record_report(
        &mut rep_dst,
        ReuseFuseStats {
            reuse_tokens_paired: 4,
            static_unique_reuses: 3,
            trmc_lowered: 2,
            rec_fusions_verified: 5,
            frame_callables: 1,
            skipped_isolated: false,
        },
    );
    assert_eq!(rep_dst.reuse_tokens_paired, 4);
    assert_eq!(rep_dst.trmc_lowered, 2);
    assert_eq!(rep_dst.rec_fusions_verified, 5);

    // Direct `RtHeap::exit_reclaim_owned_roots` check on empty roots.
    let mut raw_heap = RtHeap::new();
    let mut raw_reg = ResourceFinalizerRegistry::<()>::new();
    let raw_rep = raw_heap.exit_reclaim_owned_roots(
        &mut raw_reg,
        &mut (),
        &mut Vec::new(),
        ExitReclaimPolicy::FullTeardownVerify,
    )?;
    assert_eq!(raw_rep.freed_objects, 0);
    Ok(())
}

#[test]
fn t05_real_zed_reverse_slot_deforest_extra_param_trmc_and_self_stage_guard() -> TestRes {
    let src = r#"
type IntList = #nil | (int, IntList);

build_list(n: int) -> IntList =
    if n <= 0 { #nil } else { (n, build_list(n - 1)) };

map_add(xs: IntList, k: int) -> IntList =
    match xs {
        #nil -> #nil,
        (hd, tl) -> (hd + k, map_add(tl, k)),
    };

sum_rev(acc: int, xs: IntList) -> int =
    match xs {
        #nil -> acc,
        (hd, tl) -> sum_rev(acc + hd, tl),
    };

deforest_rev(n: int) -> int = {
    local xs = build_list(n);
    sum_rev(100, xs)
};

stage_extra(n: int) -> IntList = {
    local xs = build_list(n);
    map_add(xs, 10)
};

self_stage_extra(xs: IntList) -> IntList = {
    local mid = map_add(xs, 1);
    map_add(mid, 2)
};

main() -> int = {
    local a = deforest_rev(4);
    local b = sum_rev(0, stage_extra(4));
    local c = sum_rev(0, self_stage_extra(build_list(4)));
    a * 1000 + b * 10 + c
};
"#;
    // a = 100 + 10 = 110; b = (1+10)+(2+10)+(3+10)+(4+10) = 50; c = (1+3)+(2+3)+(3+3)+(4+3) = 22
    // 110 * 1000 + 50 * 10 + 22 = 110522
    let unit = compile_source_with_mode(
        "r4_extra_cases.zed",
        src,
        CompileConfig::at(MiddleEndLevel::Release),
        SyntaxMode::Legacy,
    )?;
    assert!(
        !unit.has_errors(),
        "{}",
        unit.render_diagnostics(DiagFormat::Plain)
    );
    let rep = unit.middle_end.ok_or("missing report")?;
    assert!(rep.rec_fusions_verified >= 2, "expected >=2 fusions: {rep}");
    assert!(rep.trmc_lowered >= 2, "expected >=2 TRMC lowers: {rep}");

    let diff = verify_differential_with_mode(
        "r4_extra_cases_4way",
        src,
        &OracleConfig::default(),
        SyntaxMode::Legacy,
    )?;
    assert_eq!(diff.kernel_canonical, "int:110522");
    assert_eq!(diff.jit_pre_pe_canonical, "int:110522");
    assert_eq!(diff.jit_post_pe_canonical, "int:110522");
    assert_eq!(diff.aot_canonical, "int:110522");
    assert!(diff.aot_size_bytes < MAX_STANDALONE_AOT_BYTES);
    Ok(())
}
