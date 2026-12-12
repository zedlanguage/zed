//! End-to-end integration tests for `R8-00/pmu-port` & `R9-05/pmu-bench-cli`:
//! 1. Runtime & compile-time capability denial (`PortCaps::deny_all()`, `@pure`,
//!    `@cryptosafe`, and ungranted manifest policy -> `#pmuUnavailable` / `E_CAPABILITY_DENIED`);
//! 2. Real Linux hardware-PMU `open/start/stop_read/close` + cumulative `RtHeap`
//!    alloc bytes (`ExpectZero` & `MustAllocate`) + `live_objects() == 0` over
//!    JIT-compiled Zed code with zero FD leaks;
//! 3. 4-way differential parity (`zed-kernel` deterministic stub == Pre-PE JIT ==
//!    Post-PE JIT == stripped `< 1 MB` AOT ELF with `0` compiler symbols and `0`
//!    host rpaths) on `zed/selfhost/rt/pmu_port.zed` (plus canonical DotAssign
//!    formatting zero-drift & Legacy mode parity);
//! 4. Standalone `libzed_aot_rt.a` symbol export verification of all 6 C-ABI hooks
//!    and `encode_port_caps` / `decode_port_caps` round-trip for `PortCaps::pmu`;
//! 5. Multiplexing rejection (`time_running != time_enabled` & `time_running == 0`
//!    -> `#pmuMultiplexed`), invalid handle rejection, double-close idempotence,
//!    ABA safety, and negative scaling/allocation controls.

#![forbid(unsafe_code)]

use std::collections::BTreeSet;
use std::error::Error;
use std::fs;
use std::path::{Path, PathBuf};
use std::process::Command;
use std::sync::atomic::{AtomicU64, Ordering};

use zed_check::order_facet::{
    CapabilityPolicy, E_CAPABILITY_DENIED, OrderCapConfig, check_typed_unit_order_cap,
};
use zed_check::{CheckConfig, check_module_source_with_config};
use zed_codegen::ffi_call::{extract_elf_rpaths, extract_elf_symbol_records};
use zed_codegen::{
    AotConfig, AotOutputMode, COMPILER_SYMBOL_DENYLIST, JitConfig, JitModule, LinkConfig, OptLevel,
    decode_port_caps, emit_module_object, encode_port_caps, ensure_runtime_archive,
    link_executable,
};
use zed_driver::{
    CompileConfig, DiagFormat, MAX_STANDALONE_AOT_BYTES, OracleConfig, PackageConfig, SyntaxMode,
    compile_source_with_mode, inspect_elf64, link_workspace_to_source, load_workspace_from_file,
    verify_differential, verify_differential_with_mode,
};
use zed_intern::Interner;
use zed_resolve::Capability;
use zed_rt::{
    OwnedWord, PmuError, PmuReading, PortCaps, RtContext, ScriptedPmuPlan, ScriptedPmuStep,
    StdPortHost, Word, builtin_atom,
};
use zed_span::FileId;

type TestRes = Result<(), Box<dyn Error>>;

static TMP_SEQ: AtomicU64 = AtomicU64::new(0);

struct TempDirGuard(PathBuf);

impl TempDirGuard {
    fn new(tag: &str) -> Result<Self, Box<dyn Error>> {
        let dir = std::env::temp_dir().join(format!(
            "zed_r8_pmu_port_{tag}_{}_{}",
            std::process::id(),
            TMP_SEQ.fetch_add(1, Ordering::Relaxed)
        ));
        fs::create_dir_all(&dir)?;
        Ok(Self(fs::canonicalize(&dir)?))
    }
}

impl Drop for TempDirGuard {
    fn drop(&mut self) {
        let _ = fs::remove_dir_all(&self.0);
    }
}

fn repo_root() -> PathBuf {
    Path::new(env!("CARGO_MANIFEST_DIR")).join("../..")
}

#[cfg(target_os = "linux")]
fn open_fd_count() -> Result<usize, Box<dyn Error>> {
    Ok(fs::read_dir("/proc/self/fd")?.count())
}

// --- 1. Compile-Time & Runtime Capability Denial (`@pure`, `@cryptosafe`, `deny_all`) ---

#[test]
fn pure_cryptosafe_and_ungranted_pmu_fail_closed_at_compile_and_runtime() -> TestRes {
    // Direct & transitive `@pure` and `@cryptosafe` rejection on ALL 6 PMU/heap ops.
    let forbidden_cases = [
        (
            "pure_direct_open",
            "@pure\nbad() -> int = pmu_open() else #pmuUnavailable -> 0;\nmain() -> int = bad();\n",
        ),
        (
            "pure_transitive_read",
            "helper(h: int) -> int = pmu_stop_read(h) else #pmuUnavailable -> 0 else #pmuMultiplexed -> 0;\n\
             @pure\nbad() -> int = helper(1);\nmain() -> int = bad();\n",
        ),
        (
            "pure_heap_bytes",
            "@pure\nbad() -> int = heap_alloc_bytes() else #pmuUnavailable -> 0;\nmain() -> int = bad();\n",
        ),
        (
            "cryptosafe_direct_open",
            "@cryptosafe\nbad() -> int = pmu_open() else #pmuUnavailable -> 0;\nmain() -> int = bad();\n",
        ),
        (
            "cryptosafe_transitive_live",
            "probe() -> int = heap_live_objects() else #pmuUnavailable -> 0;\n\
             @cryptosafe\nbad() -> int = probe();\nmain() -> int = bad();\n",
        ),
        (
            "cryptosafe_start_close",
            "step(h: int) -> int {\n  _ = pmu_start(h) else #pmuUnavailable -> ();\n  _ = pmu_close(h) else #pmuUnavailable -> ();\n  h\n}\n\
             @cryptosafe\nbad() -> int = step(1);\nmain() -> int = bad();\n",
        ),
    ];

    let dot_cfg = CheckConfig::DOT_ASSIGN;
    for (tag, src) in forbidden_cases {
        let mut interner = Interner::new();
        let (_p, _r, typed) =
            check_module_source_with_config(FileId(0), src, &mut interner, dot_cfg);
        assert!(
            typed.has_errors(),
            "[{tag}] expected compile-time rejection of PMU inside @pure/@cryptosafe"
        );
        assert!(
            typed
                .diags
                .as_slice()
                .iter()
                .any(|d| d.code.0 == E_CAPABILITY_DENIED),
            "[{tag}] expected {E_CAPABILITY_DENIED}, got: {:?}",
            typed.diags
        );
    }

    // Manifest / CapabilityPolicy enforcement: denied without `port(Pmu)`, allowed with `port(Pmu)`.
    let pmu_src =
        "probe() -> int = pmu_open() else #pmuUnavailable -> 0;\nmain() -> int = probe();\n";
    let mut interner = Interner::new();
    let (p, r, t) = check_module_source_with_config(FileId(0), pmu_src, &mut interner, dot_cfg);
    assert!(!t.has_errors(), "unexpected errors: {:?}", t.diags);

    let denied_cfg = OrderCapConfig {
        capability_policy: CapabilityPolicy::allow_only("app", []),
        strict_nonblocking: false,
    };
    let denied_tbl =
        check_typed_unit_order_cap(&p.arena, &p.top_decls, &r, &t, &interner, &denied_cfg);
    assert!(
        denied_tbl
            .capability_violations
            .iter()
            .any(|v| v.capability == Capability::Port("Pmu".to_owned())),
        "expected Pmu capability violation under empty grant policy"
    );

    let canonical_pmu = Capability::parse("pmu")?.canonical();
    assert_eq!(canonical_pmu, Capability::Port("Pmu".to_owned()));
    assert_eq!(
        Capability::parse("bench")?.canonical(),
        Capability::Port("Pmu".to_owned())
    );
    let granted_cfg = OrderCapConfig {
        capability_policy: CapabilityPolicy::allow_only("app", [canonical_pmu]),
        strict_nonblocking: false,
    };
    let granted_tbl =
        check_typed_unit_order_cap(&p.arena, &p.top_decls, &r, &t, &interner, &granted_cfg);
    assert!(
        granted_tbl.capability_violations.is_empty(),
        "unexpected violations with Pmu grant: {:?}",
        granted_tbl.capability_violations
    );

    // Runtime capability denial via PortCaps::deny_all() fails closed with #pmuUnavailable.
    let mut rt = RtContext::default().with_ports(Box::new(StdPortHost::new(PortCaps::deny_all())));
    assert_eq!(rt.pmu_open(), Err(PmuError::Unavailable));
    assert_eq!(rt.pmu_start(1), Err(PmuError::Unavailable));
    assert_eq!(rt.pmu_stop_read(1), Err(PmuError::Unavailable));
    assert_eq!(rt.pmu_close(1), Err(PmuError::Unavailable));
    assert_eq!(rt.heap_alloc_bytes(), Err(PmuError::Unavailable));
    assert_eq!(rt.heap_live_objects(), Err(PmuError::Unavailable));
    assert_eq!(
        PmuError::Unavailable.to_atom(),
        Word::atom(builtin_atom::PMU_UNAVAILABLE)
    );
    Ok(())
}

// --- 2. Real Linux Hardware PMU + Heap Alloc Bytes Over Compiled Zed Code ---

#[cfg(target_os = "linux")]
#[test]
fn real_linux_pmu_measures_compiled_zed_zero_and_allocating_workloads() -> TestRes {
    let src = r#"
local pure_sum_rec(i: int, n: int, acc: int) -> int = if i >= n then acc else pure_sum_rec(i + 1, n, acc + i);

pure_sum(n: int) -> int = pure_sum_rec(0, n, 0);

alloc_array(n: int) -> [int] = for i in 0..<n { i * 3 };

main() -> int = pure_sum(10);
"#;
    let unit = compile_source_with_mode(
        "pmu_live_workloads.zed",
        src,
        CompileConfig::default(),
        SyntaxMode::DotAssign,
    )?;
    assert!(
        !unit.has_errors(),
        "{}",
        unit.render_diagnostics(DiagFormat::Plain)
    );
    let res = unit.residual().ok_or("missing residual ZIR")?;
    let jit = JitModule::compile(
        &res.residual_module,
        &res.residual_rc_plan,
        JitConfig {
            opt_level: OptLevel::Speed,
            atoms: unit.atoms,
            enable_proof_opts: true,
        },
    )?;
    let sum_sym = unit.interner.get("pure_sum").ok_or("missing pure_sum")?;
    let alloc_sym = unit
        .interner
        .get("alloc_array")
        .ok_or("missing alloc_array")?;

    let fds_before = open_fd_count()?;
    {
        let caps = PortCaps::deny_all().with_pmu(true);
        let mut rt = RtContext::default().with_ports(Box::new(StdPortHost::new(caps)));
        let h = rt.pmu_open()?;

        // ExpectZero pure arithmetic workload at n and 8n.
        let arg_s = OwnedWord::int(512);
        let arg_l = OwnedWord::int(512 * 8);

        let b0 = rt.heap.total_alloc_bytes();
        rt.pmu_start(h)?;
        let out_s = jit.call_by_name_owned(sum_sym, &mut rt, &[&arg_s])?;
        let read_s = rt.pmu_stop_read(h)?;
        let b1 = rt.heap.total_alloc_bytes();
        let _ = rt.heap.release(out_s);
        assert_eq!(rt.heap.live_objects(), 0);
        assert_eq!(b1 - b0, 0, "pure_sum(n) must allocate 0 RtHeap bytes");
        assert!(read_s.count > 0 && read_s.time_running == read_s.time_enabled);

        let b2 = rt.heap.total_alloc_bytes();
        rt.pmu_start(h)?;
        let out_l = jit.call_by_name_owned(sum_sym, &mut rt, &[&arg_l])?;
        let read_l = rt.pmu_stop_read(h)?;
        let b3 = rt.heap.total_alloc_bytes();
        let _ = rt.heap.release(out_l);
        assert_eq!(rt.heap.live_objects(), 0);
        assert_eq!(b3 - b2, 0, "pure_sum(8n) must allocate 0 RtHeap bytes");
        let work_ratio = read_l.count as f64 / read_s.count as f64;
        assert!(
            work_ratio > 4.0 && work_ratio <= 9.0,
            "expected linear PMU scaling <= 9.0x, got {work_ratio:.2}x ({} -> {})",
            read_s.count,
            read_l.count
        );

        // MustAllocate array workload at n and 8n.
        let a_s = OwnedWord::int(64);
        let a_l = OwnedWord::int(64 * 8);

        let ab0 = rt.heap.total_alloc_bytes();
        rt.pmu_start(h)?;
        let arr_s = jit.call_by_name_owned(alloc_sym, &mut rt, &[&a_s])?;
        let aread_s = rt.pmu_stop_read(h)?;
        let ab1 = rt.heap.total_alloc_bytes();
        assert!(rt.heap.live_objects() > 0);
        let _ = rt.heap.release(arr_s);
        assert_eq!(rt.heap.live_objects(), 0);

        let ab2 = rt.heap.total_alloc_bytes();
        rt.pmu_start(h)?;
        let arr_l = jit.call_by_name_owned(alloc_sym, &mut rt, &[&a_l])?;
        let aread_l = rt.pmu_stop_read(h)?;
        let ab3 = rt.heap.total_alloc_bytes();
        let _ = rt.heap.release(arr_l);
        assert_eq!(rt.heap.live_objects(), 0);

        let bytes_s = ab1 - ab0;
        let bytes_l = ab3 - ab2;
        assert!(bytes_s > 0 && bytes_l > 0);
        let bytes_ratio = bytes_l as f64 / bytes_s as f64;
        let alloc_work_ratio = aread_l.count as f64 / aread_s.count as f64;
        assert!(
            bytes_ratio <= 9.0,
            "expected linear RtHeap byte scaling <= 9.0x, got {bytes_ratio:.2}x ({bytes_s} -> {bytes_l} B)"
        );
        assert!(
            alloc_work_ratio < 10.5,
            "expected < 10.5x work scaling on alloc_array, got {alloc_work_ratio:.2}x"
        );

        rt.pmu_close(h)?;
        rt.pmu_close(h)?;
        assert_eq!(rt.pmu.open_count(), 0);
    }
    let fds_after = open_fd_count()?;
    assert_eq!(fds_before, fds_after, "FD leak detected");
    Ok(())
}

// --- 3. 4-Way Differential Parity + Canonical Format + < 1 MB Stripped AOT ELF Audit ---

#[test]
fn pmu_port_zed_passes_4way_differential_canonical_fmt_and_aot_audit() -> TestRes {
    let rel = "zed/selfhost/rt/pmu_port.zed";
    let src = fs::read_to_string(repo_root().join(rel))?;
    assert!(src.lines().count() <= 500, "{rel} exceeds 500 LOC");
    for (idx, line) in src.lines().enumerate() {
        assert!(
            line.chars().count() <= 110,
            "{rel}:{} exceeds 110 cols ({} chars)",
            idx + 1,
            line.chars().count()
        );
    }

    // Zero-drift canonical formatting check in `SyntaxMode::DotAssign`.
    let fmt1 =
        zed_syntax::format_source_canonical_with_mode(FileId(0), &src, SyntaxMode::DotAssign)?;
    let fmt2 = zed_syntax::format_source_canonical_with_mode(
        FileId(0),
        &fmt1.formatted,
        SyntaxMode::DotAssign,
    )?;
    assert_eq!(fmt1.formatted, fmt2.formatted, "non-idempotent format");

    // 4-way differential parity in `SyntaxMode::DotAssign`:
    // zed-kernel == Pre-PE JIT == Post-PE JIT == stripped < 1 MB AOT ELF (0 leaks).
    let ws = load_workspace_from_file(
        &repo_root().join(rel),
        &PackageConfig {
            syntax_mode: SyntaxMode::DotAssign,
            ..PackageConfig::default()
        },
    )?;
    assert!(
        !ws.has_errors(),
        "pmu_port workspace errors:\n{}",
        zed_driver::render_diagnostics(ws.diagnostics.as_slice(), &ws.sources, DiagFormat::Plain)
    );
    let linked = link_workspace_to_source(&ws);
    let dot_driver = format!(
        "{linked}\n\nmain() -> bool {{\n  v_ok = pmu_eval_scaling(ScalingInput(small_work: 1000, large_work: 8200, small_bytes: 0, large_bytes: 0), #linear, #expectZero);\n  v_bad = pmu_eval_scaling(ScalingInput(small_work: 1000, large_work: 64000, small_bytes: 0, large_bytes: 0), #linear, #expectZero);\n  pmu_verdict_code(v_ok) == 0 && pmu_verdict_code(v_bad) == 1\n}}\n"
    );
    let oracle_cfg = OracleConfig {
        port_caps: PortCaps::deny_all().with_pmu(true),
        ..OracleConfig::default()
    };
    let rep = verify_differential_with_mode(
        "r8_pmu_port_dot",
        &dot_driver,
        &oracle_cfg,
        SyntaxMode::DotAssign,
    )?;
    assert_eq!(rep.kernel_canonical, "bool:true");
    assert_eq!(rep.jit_pre_pe_canonical, rep.kernel_canonical);
    assert_eq!(rep.jit_post_pe_canonical, rep.kernel_canonical);
    assert_eq!(rep.aot_canonical, rep.kernel_canonical);
    assert!(rep.max_check_executions <= 1);
    assert!(rep.aot_size_bytes < MAX_STANDALONE_AOT_BYTES);

    // Also verify `SyntaxMode::Legacy` 4-way differential parity on a Legacy driver.
    let legacy_driver = r#"
check_scale(small_w: int, large_w: int) -> bool = large_w * 10 <= small_w * 90;
main() -> bool = check_scale(1000, 8200) && !check_scale(1000, 64000);
"#;
    let leg_rep = verify_differential("r8_pmu_port_legacy", legacy_driver, &oracle_cfg)?;
    assert_eq!(leg_rep.kernel_canonical, "bool:true");
    assert_eq!(leg_rep.aot_canonical, "bool:true");
    assert!(leg_rep.aot_size_bytes < MAX_STANDALONE_AOT_BYTES);

    // Deep ELF audit on stripped AOT binary with `PortCaps::pmu = true`:
    // < 1 MB, 0 compiler symbols, 0 host rpaths, clean exit 0.
    let unit = compile_source_with_mode(
        rel,
        &dot_driver,
        CompileConfig::default(),
        SyntaxMode::DotAssign,
    )?;
    let residual = unit.residual().ok_or("missing residual ZIR")?;
    let obj = emit_module_object(
        &residual.residual_module,
        &residual.residual_rc_plan,
        None,
        Some(&unit.interner),
        &AotConfig {
            atoms: unit.atoms,
            opt_level: OptLevel::Speed,
            output_mode: AotOutputMode::PrintResult,
            emit_dwarf: false,
            port_caps: PortCaps::deny_all().with_pmu(true),
            ..AotConfig::default()
        },
    )?;
    assert!(!extract_elf_symbol_records(&obj.bytes)?.is_empty());
    assert!(extract_elf_rpaths(&obj.bytes)?.is_empty());

    let tmp = TempDirGuard::new("elf_audit")?;
    let exe_path = tmp.0.join("pmu_port_aot");
    let mut link_cfg = LinkConfig::new(&exe_path);
    link_cfg.strip = true;
    let linked = link_executable(&obj, &link_cfg)?;
    assert!(
        linked.size_bytes < MAX_STANDALONE_AOT_BYTES,
        "stripped AOT ELF exceeded 1 MB: {} bytes",
        linked.size_bytes
    );
    let elf_bytes = fs::read(&linked.path)?;
    let info = inspect_elf64(&elf_bytes)?;
    for sym_name in info
        .defined
        .iter()
        .map(|s| s.name.as_str())
        .chain(info.undefined.iter().map(String::as_str))
    {
        for bad in COMPILER_SYMBOL_DENYLIST {
            assert!(
                !sym_name.to_ascii_lowercase().contains(bad),
                "compiler symbol `{sym_name}` leaked into stripped AOT ELF"
            );
        }
    }
    assert!(extract_elf_rpaths(&elf_bytes)?.is_empty());
    let run_out = Command::new(&linked.path).output()?;
    assert!(run_out.status.success());
    assert_eq!(String::from_utf8(run_out.stdout)?.trim(), "bool:true");
    Ok(())
}

// --- 4. Static Runtime Archive (`libzed_aot_rt.a`) Symbol Exports & PortCaps Bit ---

#[test]
fn static_runtime_archive_exports_all_six_pmu_and_heap_symbols() -> TestRes {
    let pmu_only = PortCaps::deny_all().with_pmu(true);
    let bits = encode_port_caps(&pmu_only);
    assert_eq!(bits, 1 << 5);
    assert_eq!(decode_port_caps(bits), pmu_only);

    let archive = ensure_runtime_archive(&Default::default())?;
    let nm = Command::new("nm")
        .args(["--defined-only", "--extern-only"])
        .arg(&archive.archive_path)
        .output()?;
    assert!(nm.status.success());
    let text = String::from_utf8(nm.stdout)?;
    let exports: BTreeSet<&str> = text
        .lines()
        .filter_map(|line| line.split_whitespace().nth(2))
        .collect();
    for sym in [
        "zed_rt_pmu_open",
        "zed_rt_pmu_start",
        "zed_rt_pmu_stop_read",
        "zed_rt_pmu_close",
        "zed_rt_heap_alloc_bytes",
        "zed_rt_heap_live_objects",
    ] {
        assert!(
            exports.contains(sym),
            "libzed_aot_rt.a missing required C-ABI symbol `{sym}`"
        );
    }
    Ok(())
}

// --- 5. Multiplexing, Invalid Handle, Double-Close & Negative Controls ---

#[test]
fn multiplexing_invalid_handles_double_close_and_negative_controls_fail_closed() -> TestRes {
    let caps = PortCaps::deny_all().with_pmu(true);
    let mut rt = RtContext::default().with_ports(Box::new(StdPortHost::new(caps)));
    rt.pmu.set_scripted(ScriptedPmuPlan::with_steps([
        ScriptedPmuStep::Reading(PmuReading {
            count: 500,
            time_enabled: 1000,
            time_running: 750,
        }),
        ScriptedPmuStep::Reading(PmuReading {
            count: 500,
            time_enabled: 1000,
            time_running: 0,
        }),
        ScriptedPmuStep::Reading(PmuReading {
            count: 500,
            time_enabled: 1000,
            time_running: 1000,
        }),
    ]));

    let h = rt.pmu_open()?;
    rt.pmu_start(h)?;
    assert_eq!(rt.pmu_stop_read(h), Err(PmuError::Multiplexed));
    assert_eq!(
        PmuError::Multiplexed.to_atom(),
        Word::atom(builtin_atom::PMU_MULTIPLEXED)
    );

    rt.pmu_start(h)?;
    assert_eq!(rt.pmu_stop_read(h), Err(PmuError::Multiplexed));

    // Invalid handles fail closed.
    assert_eq!(rt.pmu_start(0), Err(PmuError::InvalidHandle));
    assert_eq!(rt.pmu_stop_read(-42), Err(PmuError::InvalidHandle));
    assert_eq!(rt.pmu_close(0), Err(PmuError::InvalidHandle));

    // Valid read then double-close safety + ABA protection.
    rt.pmu_start(h)?;
    assert_eq!(rt.pmu_stop_read(h)?.count, 500);
    rt.pmu_close(h)?;
    rt.pmu_close(h)?;
    assert_eq!(rt.pmu_start(h), Err(PmuError::InvalidHandle));

    let h2 = rt.pmu_open()?;
    rt.pmu_close(h)?;
    assert_eq!(rt.pmu.open_count(), 1);
    rt.pmu_close(h2)?;
    assert_eq!(rt.pmu.open_count(), 0);
    Ok(())
}
