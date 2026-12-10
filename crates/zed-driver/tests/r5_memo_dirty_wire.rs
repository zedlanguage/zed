//! End-to-end integration tests closing `R5-02b` (`fact-cache`, `dirty-cone`,
//! `gallery-suite`):
//! 1. Compiled `@memoized` Zed functions (`fib(60)`, 2D DP `grid_paths`,
//!    heap-returning & heap-parameter functions, bit-exact IEEE-754 `-0.0` vs
//!    `+0.0` float keys, persistent caller scopes) verified across BOTH
//!    `SyntaxMode::Legacy` and `SyntaxMode::DotAssign` with 4-way differential
//!    parity (`zed-kernel == Pre-PE JIT == Post-PE JIT == stripped AOT ELF < 1 MB`,
//!    `0` compiler symbols, `live_objects() == 0`) and explicit `MemoArena`
//!    hit/miss telemetry proofs;
//! 2. Fail-closed `@memoized` negative controls (`E_MEMOIZED_IMPURE` for direct
//!    and transitive external port reads/writes, `E_MEMOIZED_CRYPTOSAFE` for
//!    `@memoized` + `@cryptosafe`);
//! 3. `IncrementalWorkspaceSession` (`DirtyConeEngine`) multi-unit diamond &
//!    on-disk workspace edits, Adapton/BSalaC early cutoff (`ExportAddress` &
//!    `InterfaceOnly`), glitch-free rank ordering, `live_objects() == 0`, and
//!    fail-closed cyclic-graph / tampered `TraceOrderCert` / `VersionRank` checks.

#![forbid(unsafe_code)]

use std::error::Error;
use std::fs;
use std::path::{Path, PathBuf};
use std::sync::atomic::{AtomicU64, Ordering};

use zed_check::effects::{E_MEMOIZED_CRYPTOSAFE, E_MEMOIZED_IMPURE};
use zed_codegen::{
    AotConfig, AotOutputMode, COMPILER_SYMBOL_DENYLIST, JitConfig, JitModule, LinkConfig, OptLevel,
    emit_module_object, link_executable,
};
use zed_driver::{
    CompileConfig, CutoffGranularity, DiagFormat, DirtyConeError, IncrementalSessionConfig,
    IncrementalUnitInput, IncrementalWorkspaceSession, MAX_STANDALONE_AOT_BYTES, MiddleEndLevel,
    OracleConfig, PackageConfig, SyntaxMode, compile_source, compile_source_with_mode,
    inspect_elf64, verify_certified_zir_cone, verify_differential_with_mode,
};
use zed_rt::{OwnedWord, RtContext};
use zed_zir::VersionRank;

type TestRes = Result<(), Box<dyn Error>>;

static TMP_SEQ: AtomicU64 = AtomicU64::new(0);

struct TempDirGuard(PathBuf);

impl TempDirGuard {
    fn new(tag: &str) -> Result<Self, Box<dyn Error>> {
        let dir = std::env::temp_dir().join(format!(
            "zed_r5_memo_dirty_{tag}_{}_{}",
            std::process::id(),
            TMP_SEQ.fetch_add(1, Ordering::Relaxed)
        ));
        fs::create_dir_all(&dir)?;
        Ok(Self(fs::canonicalize(&dir)?))
    }

    fn path(&self) -> &Path {
        &self.0
    }
}

impl Drop for TempDirGuard {
    fn drop(&mut self) {
        let _ = fs::remove_dir_all(&self.0);
    }
}

fn assert_4way_mode(tag: &str, src: &str, want: &str, mode: SyntaxMode) -> TestRes {
    let rep = verify_differential_with_mode(tag, src, &OracleConfig::default(), mode)?;
    assert_eq!(rep.kernel_canonical, rep.jit_pre_pe_canonical);
    assert_eq!(rep.jit_pre_pe_canonical, rep.jit_post_pe_canonical);
    assert_eq!(rep.jit_post_pe_canonical, rep.aot_canonical);
    assert_eq!(rep.aot_canonical, want);
    assert!(rep.max_check_executions <= 1);
    assert!(
        rep.aot_size_bytes < MAX_STANDALONE_AOT_BYTES,
        "stripped AOT ELF `{tag}` was {} B (>= 1 MB)",
        rep.aot_size_bytes
    );
    Ok(())
}

fn assert_stripped_elf_zero_compiler_symbols(tag: &str, src: &str) -> TestRes {
    let unit = compile_source(&format!("{tag}.zed"), src, CompileConfig::default())?;
    assert!(
        !unit.has_errors(),
        "{}",
        unit.render_diagnostics(DiagFormat::Plain)
    );
    let res = unit.residual().ok_or("missing residual ZIR")?;
    let obj = emit_module_object(
        &res.residual_module,
        &res.residual_rc_plan,
        None,
        Some(&unit.interner),
        &AotConfig {
            atoms: unit.atoms,
            opt_level: OptLevel::Speed,
            output_mode: AotOutputMode::PrintResult,
            emit_dwarf: false,
            ..AotConfig::default()
        },
    )?;
    let tmp = TempDirGuard::new(tag)?;
    let exe_path = tmp.path().join(tag);
    let mut link_cfg = LinkConfig::new(&exe_path);
    link_cfg.strip = true;
    let linked = link_executable(&obj, &link_cfg)?;
    assert!(linked.size_bytes < MAX_STANDALONE_AOT_BYTES);
    let elf_bytes = fs::read(&linked.path)?;
    let info = inspect_elf64(&elf_bytes)?;
    for sym in info
        .defined
        .iter()
        .map(|s| s.name.as_str())
        .chain(info.undefined.iter().map(String::as_str))
    {
        for bad in COMPILER_SYMBOL_DENYLIST {
            assert!(
                !sym.to_ascii_lowercase().contains(bad),
                "[{tag}] compiler symbol `{sym}` leaked into stripped AOT ELF"
            );
        }
    }
    Ok(())
}

#[test]
fn r5_memoized_fib60_and_2d_dp_4way_parity_both_modes_and_hit_telemetry() -> TestRes {
    // Exponential `O(2^60)` without `@memoized`, `O(n)` (`61` misses, `58` hits) with `@memoized`!
    let fib_src = r#"
@memoized
fib(n: int) -> int =
    if n <= 1 { n } else { fib(n - 1) + fib(n - 2) };
main() -> int = fib(60);
"#;
    for (mode, suffix) in [
        (SyntaxMode::Legacy, "legacy"),
        (SyntaxMode::DotAssign, "dot"),
    ] {
        assert_4way_mode(
            &format!("memo_fib60_{suffix}"),
            fib_src,
            "int:1548008755920",
            mode,
        )?;
    }
    assert_stripped_elf_zero_compiler_symbols("memo_fib60_elf", fib_src)?;

    // Verify genuine runtime `MemoArena` hits & zero leaks on BOTH Pre-PE and Post-PE JIT!
    let unit = compile_source("memo_fib60_jit.zed", fib_src, CompileConfig::default())?;
    let elab = unit.elaborated().ok_or("missing pre-PE ZIR")?;
    let res = unit.residual().ok_or("missing post-PE ZIR")?;
    assert!(
        !elab.module.memoized_funcs.is_empty(),
        "PreSpecZir must retain memoized_funcs"
    );
    assert!(
        !res.residual_module.memoized_funcs.is_empty(),
        "ResidualZir must retain memoized_funcs"
    );

    let fib_sym = unit.interner.get("fib").ok_or("missing fib sym")?;
    let n60 = OwnedWord::int(60);
    for (label, zir, rc) in [
        ("pre_pe", &elab.module, &elab.rc_plan),
        ("post_pe", &res.residual_module, &res.residual_rc_plan),
    ] {
        let jit = JitModule::compile(
            zir,
            rc,
            JitConfig {
                opt_level: OptLevel::Speed,
                atoms: unit.atoms,
                ..JitConfig::default()
            },
        )?;
        let mut ctx = RtContext::default();
        let out = jit.call_by_name_owned(fib_sym, &mut ctx, &[&n60])?;
        assert_eq!(out.as_int(), Some(1_548_008_755_920), "[{label}] fib(60)");
        let st = ctx.memo.stats();
        assert!(
            st.hits >= 58 && st.misses == 61 && st.entries == 0,
            "[{label}] expected >=58 hits, 61 misses, 0 entries after scope exit; got {st:?}"
        );
        ctx.heap.release(out)?;
        assert_eq!(ctx.heap.live_objects(), 0, "[{label}] leaked RtHeap");

        // Persistent caller scope keeps entries warm across separate JIT invocations!
        ctx.memo.enter_scope();
        let out1 = jit.call_by_name_owned(fib_sym, &mut ctx, &[&n60])?;
        let hits_after_1 = ctx.memo.stats().hits;
        let misses_after_1 = ctx.memo.stats().misses;
        assert_eq!(ctx.memo.arena().len(), 61);
        let out2 = jit.call_by_name_owned(fib_sym, &mut ctx, &[&n60])?;
        assert_eq!(out1.as_int(), out2.as_int());
        assert_eq!(ctx.memo.stats().hits, hits_after_1 + 1);
        assert_eq!(ctx.memo.stats().misses, misses_after_1);
        ctx.heap.release(out1)?;
        ctx.heap.release(out2)?;
        let released = ctx.memo.exit_scope(&mut ctx.heap)?;
        assert_eq!(released, 61);
        assert_eq!(ctx.heap.live_objects(), 0);
    }

    // 2D DP `@memoized`: C(30, 15) = 155117520 (exponential without memo, O(r*c) with memo!).
    let dp2d_src = r#"
@memoized
grid_paths(r: int, c: int) -> int =
    if r == 0 || c == 0 {
        1
    } else {
        grid_paths(r - 1, c) + grid_paths(r, c - 1)
    };
main() -> int = grid_paths(15, 15);
"#;
    for (mode, suffix) in [
        (SyntaxMode::Legacy, "legacy"),
        (SyntaxMode::DotAssign, "dot"),
    ] {
        assert_4way_mode(
            &format!("memo_grid_15x15_{suffix}"),
            dp2d_src,
            "int:155117520",
            mode,
        )?;
    }
    Ok(())
}

#[test]
fn r5_memoized_heap_values_and_bit_exact_float_keys_zero_leaks() -> TestRes {
    // Heap-returning and heap-parameter `@memoized` functions exercising Owned param drops on hit
    // and Arena teardown release on exit (`live_objects() == 0`).
    let heap_legacy = r#"
@memoized
tag_str(n: int) -> Utf8String =
    if n <= 0 { "z" } else { "a" ++ tag_str(n - 1) };
@memoized
str_score(s: Utf8String) -> int = s.byte_len * 3 + 1;
main() -> (Utf8String, int) = {
    local a = tag_str(6);
    local b = tag_str(6);
    local score = str_score(a) + str_score(b);
    (b, score)
};
"#;
    assert_4way_mode(
        "memo_heap_legacy",
        heap_legacy,
        "tuple:(str:\"aaaaaaz\",int:44)",
        SyntaxMode::Legacy,
    )?;

    let heap_dot = r#"
@memoized
tag_str(n: int) -> Utf8String =
    if n <= 0 { "z" } else { "a" ++ tag_str(n - 1) };
@memoized
str_score(s: Utf8String) -> int = s.byte_len * 3 + 1;
main() -> (Utf8String, int) = {
    a = tag_str(6);
    b = tag_str(6);
    score = str_score(a) + str_score(b);
    (b, score)
};
"#;
    assert_4way_mode(
        "memo_heap_dot",
        heap_dot,
        "tuple:(str:\"aaaaaaz\",int:44)",
        SyntaxMode::DotAssign,
    )?;

    // Verify direct Pre-PE JIT execution on heap-param + heap-return has zero leaks & real hits!
    let unit = compile_source(
        "memo_heap_jit.zed",
        heap_legacy,
        CompileConfig::at(MiddleEndLevel::Off),
    )?;
    let elab = unit.elaborated().ok_or("missing elaborated")?;
    let jit = JitModule::compile(
        &elab.module,
        &elab.rc_plan,
        JitConfig {
            opt_level: OptLevel::Speed,
            atoms: unit.atoms,
            ..JitConfig::default()
        },
    )?;
    let mut ctx = RtContext::default();
    let res_word = jit.call_entry_owned(&mut ctx)?;
    assert!(
        ctx.memo.stats().hits >= 2,
        "expected cache hits on repeated tag_str(6) and str_score(a): {:?}",
        ctx.memo.stats()
    );
    ctx.heap.release(res_word)?;
    assert_eq!(ctx.heap.live_objects(), 0);

    // Bit-exact IEEE-754 float keys: `-0.0` and `+0.0` must NOT collide!
    let float_key_src = r#"
@memoized
recip_sign(x: f64) -> int = if (1.0 / x) < 0.0 { -1 } else { 1 };
main() -> (int, int) = (recip_sign(-0.0), recip_sign(0.0));
"#;
    for (mode, suffix) in [
        (SyntaxMode::Legacy, "legacy"),
        (SyntaxMode::DotAssign, "dot"),
    ] {
        assert_4way_mode(
            &format!("memo_float_signed_zero_{suffix}"),
            float_key_src,
            "tuple:(int:-1,int:1)",
            mode,
        )?;
    }
    Ok(())
}

#[test]
fn r5_memoized_negative_controls_reject_impure_and_cryptosafe_fail_closed() -> TestRes {
    let cases = [
        (
            "impure_direct_write",
            r#"
@memoized
bad_write(m: MainArgs, x: int) -> int = {
    m.stdout <- "boom";
    x + 1
};
"#,
            E_MEMOIZED_IMPURE,
        ),
        (
            "impure_transitive_read",
            r#"
read_line_helper(m: MainArgs) -> Utf8String = m.stdin[0] else #outOfBounds -> "";
@memoized
bad_read(m: MainArgs) -> Utf8String = read_line_helper(m);
"#,
            E_MEMOIZED_IMPURE,
        ),
        (
            "cryptosafe_conflict",
            r#"
@memoized
@cryptosafe
bad_ct(x: i64) -> i64 = x;
"#,
            E_MEMOIZED_CRYPTOSAFE,
        ),
    ];
    for (tag, src, expected_code) in cases {
        for mode in [SyntaxMode::Legacy, SyntaxMode::DotAssign] {
            let unit = compile_source_with_mode(
                &format!("{tag}.zed"),
                src,
                CompileConfig::default(),
                mode,
            )?;
            assert!(
                unit.has_errors(),
                "[{tag}/{mode:?}] expected compile error {expected_code}"
            );
            assert!(
                unit.diagnostics
                    .as_slice()
                    .iter()
                    .any(|d| d.code == expected_code),
                "[{tag}/{mode:?}] expected {expected_code}, got:\n{}",
                unit.render_diagnostics(DiagFormat::Plain)
            );
        }
    }
    Ok(())
}

#[test]
fn r5_dirty_cone_incremental_session_workspace_cutoff_and_tamper_controls() -> TestRes {
    // 1. Multi-unit on-disk workspace loaded through `IncrementalWorkspaceSession::from_workspace_file`.
    let tmp = TempDirGuard::new("ws_inc")?;
    fs::write(tmp.path().join("zed.manifest"), "version = \"1.0.0\";\n")?;
    fs::write(
        tmp.path().join("leaf.zed"),
        "base_val(x: int) -> int = x + 10;\n",
    )?;
    fs::write(
        tmp.path().join("mid.zed"),
        "import leaf;\nscale_val(x: int) -> int = leaf.base_val(x) * 2;\n",
    )?;
    let app_path = tmp.path().join("app.zed");
    fs::write(
        &app_path,
        "import mid;\nmain() -> int = mid.scale_val(5);\n",
    )?;

    let (mut sess, w1, ws) = IncrementalWorkspaceSession::from_workspace_file(
        &app_path,
        PackageConfig::default(),
        IncrementalSessionConfig::default(),
    )?;
    assert_eq!(ws.units.len(), 3);
    assert_eq!(sess.unit_count(), 3);
    assert!(sess.verify_rank_consistency());
    assert_eq!(w1.evaluated_units, vec!["leaf", "mid", "app"]);
    assert_eq!(w1.calm_barriers_fired, vec!["app"]);
    assert_eq!(w1.total_syntax_errors, 0);

    // Comment/formatting edit on `leaf`: early cutoff at `leaf`, `mid` and `app` untouched!
    let w2 = sess.apply_edits(&[("leaf", "// docs\nbase_val(x: int) -> int = x + 10;\n")])?;
    assert_eq!(w2.evaluated_units, vec!["leaf"]);
    assert_eq!(w2.cutoff_units, vec!["leaf"]);
    assert_eq!(sess.snapshot("mid").map(|s| s.eval_count), Some(1));
    assert_eq!(sess.snapshot("app").map(|s| s.eval_count), Some(1));

    // Semantic edit on `leaf`: propagates strictly in rank order `leaf -> mid -> app`.
    let w3 = sess.apply_edits(&[("leaf", "base_val(x: int) -> int = x + 20;\n")])?;
    assert_eq!(w3.evaluated_units, vec!["leaf", "mid", "app"]);
    assert_eq!(sess.snapshot("app").map(|s| s.eval_count), Some(2));
    let _ = sess.close()?;

    // 2. InterfaceOnly mode in `SyntaxMode::DotAssign`: body-only change cuts off at `leaf`!
    let (mut dot_sess, _) = IncrementalWorkspaceSession::from_units(
        vec![
            IncrementalUnitInput {
                name: "a".to_owned(),
                source: "f(x: int) -> int = { y = x + 1; y };\n".to_owned(),
                deps: vec![],
            },
            IncrementalUnitInput {
                name: "b".to_owned(),
                source: "main() -> int = 0;\n".to_owned(),
                deps: vec!["a".to_owned()],
            },
        ],
        IncrementalSessionConfig {
            syntax_mode: SyntaxMode::DotAssign,
            cutoff: CutoffGranularity::InterfaceOnly,
            ..IncrementalSessionConfig::default()
        },
    )?;
    let wi = dot_sess.apply_edits(&[("a", "f(x: int) -> int = { y = x * 7; y };\n")])?;
    assert_eq!(wi.evaluated_units, vec!["a"]);
    assert_eq!(wi.cutoff_units, vec!["a"]);
    let _ = dot_sess.close()?;

    // 3. Fail-closed `TraceOrderCert` / tampered `VersionRank` verification!
    let ok_unit = compile_source(
        "cert_check.zed",
        "main() -> int = 1 + 2;\n",
        CompileConfig::default(),
    )?;
    let cert = ok_unit
        .trace_order_cert
        .as_ref()
        .ok_or("missing residual trace_order_cert")?;
    let res_mod = &ok_unit
        .residual()
        .ok_or("missing residual")?
        .residual_module;
    let certified_graph = verify_certified_zir_cone(res_mod, cert, &ok_unit.interner)?;
    assert!(certified_graph.verify_all_edge_ranks());

    // Tamper a `VersionRank` in `ddg_ranks` -> must fail closed!
    let mut tampered = res_mod.clone();
    assert!(
        !tampered.ddg_ranks.is_empty(),
        "residual module must carry ddg_ranks for non-vacuous tamper test"
    );
    tampered.ddg_ranks[0].version_rank = VersionRank::new(999_999, 999_999);
    let tamper_res = verify_certified_zir_cone(&tampered, cert, &ok_unit.interner);
    assert!(
        tamper_res.is_err(),
        "tampered VersionRank must fail verify_certified_zir_cone closed"
    );

    // Cyclic dependency graph -> fails closed with `RankViolation`.
    let cyc_res = IncrementalWorkspaceSession::from_units(
        vec![
            IncrementalUnitInput {
                name: "x".to_owned(),
                source: "fx() -> int = 1;\n".to_owned(),
                deps: vec!["y".to_owned()],
            },
            IncrementalUnitInput {
                name: "y".to_owned(),
                source: "fy() -> int = 2;\n".to_owned(),
                deps: vec!["x".to_owned()],
            },
        ],
        IncrementalSessionConfig::default(),
    );
    assert!(matches!(cyc_res, Err(DirtyConeError::RankViolation { .. })));
    Ok(())
}
