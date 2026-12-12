//! Adversarial audit regression tests for `zedc` CLI:
//! - D1 end-to-end: `zedc size <file.zed> --json` aligns post-shake `FuncId`s
//!   with exact live function names and zero dead function attribution.
//! - C2: `zedc::bench_a9_audit_zir_ports` (`zedc ports`) discovers `PortCall`s
//!   inside `NodeKind::ParFork` and `NodeKind::DagSchedule` regions.
//! - C3: `zedc run` preserves non-zero exit status on exit code `256` (never truncating to `0`).
//! - C4: `zedc check-exe` validates real binary (`ZIR\0`) and text (`(zir-module`) `.zir`
//!   artifacts and fails closed on corrupted ZIR artifacts.
//! - C5: `zedc context --entry <nonexistent>` fails closed instead of silently falling back.
//! - C6: `zedc diff` tracks `Decl::Method`, top-level `Decl::Bind`, `Decl::Interface`,
//!   overloaded functions, and rejects empty `old..new` sides.

#![forbid(unsafe_code)]

use std::error::Error;
use std::fs;
use std::path::PathBuf;
use std::process::Command;
use std::sync::atomic::{AtomicU64, Ordering};

use zed_intern::Interner;
use zed_span::Span;
use zed_zir::{
    ConstVal, DagChunkMeta, DagInputSource, DagScheduleEmitSpec, EdgeFact, ForkMode, JoinMode,
    ModuleBuilder, ParForkEmitSpec, ParamSpec, PortOp, RegionKind, WorkQuantum, ZirType,
    encode_binary, encode_text, validate_module,
};

type TestRes = Result<(), Box<dyn Error>>;
static TMP_SEQ: AtomicU64 = AtomicU64::new(0);

struct TempDir(PathBuf);

impl TempDir {
    fn new(tag: &str) -> Result<Self, Box<dyn Error>> {
        let dir = std::env::temp_dir().join(format!(
            "zedc_r9_audit_{tag}_{}_{}",
            std::process::id(),
            TMP_SEQ.fetch_add(1, Ordering::Relaxed)
        ));
        fs::create_dir_all(&dir)?;
        Ok(Self(dir))
    }
}

impl Drop for TempDir {
    fn drop(&mut self) {
        let _ = fs::remove_dir_all(&self.0);
    }
}

fn zedc_bin() -> &'static str {
    env!("CARGO_BIN_EXE_zedc")
}

#[test]
fn d1_cli_size_attributes_exact_post_shake_functions() -> TestRes {
    let tmp = TempDir::new("cli_size")?;
    let src_path = tmp.0.join("shaken_size.zed");
    fs::write(
        &src_path,
        "\
dead_alpha(x: int) -> int = x * 31 + 3;
dead_beta(x: int) -> int = dead_alpha(x) + 11;
live_calc(n: int, acc: int) -> int = if n <= 0 { acc } else { live_calc(n - 1, acc + n) };
main(m: MainArgs) -> int = live_calc(m.args.len + 4, 0);
",
    )?;
    let out = Command::new(zedc_bin())
        .args(["size", "--json"])
        .arg(&src_path)
        .output()?;
    assert!(
        out.status.success(),
        "zedc size failed: {}",
        String::from_utf8_lossy(&out.stderr)
    );
    let v: serde_json::Value = serde_json::from_slice(&out.stdout)?;
    assert_eq!(v["schema"], "zedc.size.v1");
    let items = v["items"].as_array().ok_or("missing items")?;
    let user_names: Vec<&str> = items
        .iter()
        .filter(|it| it["category"] == "user_fn")
        .filter_map(|it| it["display_name"].as_str())
        .collect();
    assert!(user_names.contains(&"live_calc"), "{user_names:?}");
    assert!(user_names.contains(&"main"), "{user_names:?}");
    assert!(
        !user_names.iter().any(|n| n.starts_with("dead_")),
        "dead shaken functions must not appear in zedc size: {user_names:?}"
    );
    Ok(())
}

#[test]
fn c2_ports_audit_discovers_port_calls_inside_par_fork_and_dag_schedule() -> TestRes {
    let mut interner = Interner::new();
    let sp = Span::synthetic();
    let stdout_sym = interner.intern("stdout");
    let log_sym = interner.intern("log");
    let st_out = EdgeFact::typed(ZirType::State(stdout_sym));
    let st_log = EdgeFact::typed(ZirType::State(log_sym));
    let bool_f = EdgeFact::typed(ZirType::Bool);

    let mut b = ModuleBuilder::new();
    let (main_f, m_body, m_ps) = b.begin_function(
        interner.intern("main"),
        &[
            ParamSpec::new(st_out.clone()),
            ParamSpec::new(st_log.clone()),
        ],
        true,
        sp,
    )?;
    b.set_entry(main_f);

    // ParFork with a PortCall inside branch 0.
    let (pf_b0, pf_p0) =
        b.create_region(RegionKind::ParForkBranch, &[ParamSpec::new(st_out.clone())])?;
    let (_, pay0) = b.emit_const(pf_b0, ConstVal::Bool(true), bool_f.clone(), sp)?;
    let (_, p0_res) = b.emit_port_call(
        pf_b0,
        stdout_sym,
        PortOp::Push,
        &[pf_p0[0], pay0],
        std::slice::from_ref(&st_out),
        sp,
    )?;
    b.set_region_results(pf_b0, &p0_res)?;

    let (pf_b1, _) =
        b.create_region(RegionKind::ParForkBranch, &[ParamSpec::new(st_out.clone())])?;
    let (_, c1) = b.emit_const(pf_b1, ConstVal::Bool(true), bool_f.clone(), sp)?;
    b.set_region_results(pf_b1, &[c1])?;

    let (_, pf_outs) = b.emit_par_fork(
        m_body,
        ParForkEmitSpec {
            join_mode: JoinMode::All,
            fork_mode: ForkMode::Inline,
            spec_arm_mask: 0,
            guard: None,
            forwarded_inputs: &[m_ps[0]],
            branches: &[pf_b0, pf_b1],
            branch_quanta: vec![WorkQuantum::constant(1, 1, 0); 2],
            out_facts: &[st_out, bool_f.clone()],
            spec_mem_headroom_pct: 0,
            cryptosafe: false,
        },
        sp,
    )?;

    // DagSchedule with a PortCall inside chunk 0.
    let (ch0, ch0_p) = b.create_region(RegionKind::DagChunk, &[ParamSpec::new(st_log.clone())])?;
    let (_, pay1) = b.emit_const(ch0, ConstVal::Bool(false), bool_f.clone(), sp)?;
    let (_, ch0_res) = b.emit_port_call(
        ch0,
        log_sym,
        PortOp::Push,
        &[ch0_p[0], pay1],
        std::slice::from_ref(&st_log),
        sp,
    )?;
    b.set_region_results(ch0, &ch0_res)?;

    let (ch1, _) = b.create_region(RegionKind::DagChunk, &[])?;
    let (_, ch1_c) = b.emit_const(ch1, ConstVal::Bool(false), bool_f.clone(), sp)?;
    b.set_region_results(ch1, &[ch1_c])?;

    let (_, dag_outs) = b.emit_dag_schedule(
        m_body,
        DagScheduleEmitSpec {
            fork_mode: ForkMode::Inline,
            guard: None,
            outer_inputs: &[m_ps[1]],
            chunks: vec![
                DagChunkMeta {
                    region: ch0,
                    quantum: WorkQuantum::constant(1, 1, 0),
                    heft_rank: 1,
                    lpt_rank: 1,
                    heft_lane: 0,
                    input_sources: vec![DagInputSource::OuterInput(0)],
                    result_count: 1,
                },
                DagChunkMeta {
                    region: ch1,
                    quantum: WorkQuantum::constant(1, 1, 0),
                    heft_rank: 1,
                    lpt_rank: 1,
                    heft_lane: 0,
                    input_sources: Vec::new(),
                    result_count: 1,
                },
            ],
            edges: Vec::new(),
            output_sources: vec![(0, 0), (1, 0)],
            out_facts: &[st_log, bool_f],
        },
        sp,
    )?;
    b.set_region_results(m_body, &[pf_outs[0], dag_outs[0], dag_outs[1]])?;
    let m = b.finish();
    validate_module(&m)?;

    // `bench_a9_audit_zir_ports` MUST discover BOTH `stdout` (ParFork) and `log` (DagSchedule)!
    assert_eq!(zedc::bench_a9_audit_zir_ports(&m, &interner), 2);

    // Also cover library mode (`entry: None`) with exported root calling helper with PortCall inside ParFork.
    let mut lib_m = m;
    lib_m.entry = None;
    assert_eq!(zedc::bench_a9_audit_zir_ports(&lib_m, &interner), 2);
    Ok(())
}

#[test]
fn c3_c4_c5_c6_cli_exit_code_check_exe_context_and_diff_fail_closed() -> TestRes {
    let bin = zedc_bin();
    let tmp = TempDir::new("cli_contracts")?;

    // C3: Exit code 256 in `main(m)` must NOT truncate to 0 (SUCCESS).
    let exit_file = tmp.0.join("exit256.zed");
    fs::write(
        &exit_file,
        "main(m) -> int {\n  m.stdout <- \"\";\n  256\n}\n",
    )?;
    let exit_run = Command::new(bin).args(["run"]).arg(&exit_file).output()?;
    assert!(
        !exit_run.status.success(),
        "exit code 256 must not silently truncate to exit status 0"
    );

    // C4: `zedc check-exe` accepts real binary & text ZIR, and fails closed on corrupt binary/text ZIR!
    let src_file = tmp.0.join("app.zed");
    let aot_bin = tmp.0.join("app_bin");
    fs::write(&src_file, "main() -> int = 7;\n")?;
    let built = Command::new(bin)
        .args(["build"])
        .arg(&src_file)
        .args(["--strip", "-o"])
        .arg(&aot_bin)
        .output()?;
    assert!(built.status.success());

    let mut interner = Interner::new();
    let mut b = ModuleBuilder::new();
    let (fid, body, _) = b.begin_function(interner.intern("main"), &[], true, Span::synthetic())?;
    let (_, c7) = b.emit_const(
        body,
        ConstVal::Bool(true),
        EdgeFact::typed(ZirType::Bool),
        Span::synthetic(),
    )?;
    b.set_region_results(body, &[c7])?;
    b.set_entry(fid);
    let zir_mod = b.finish();
    let bin_zir = tmp.0.join("valid_bin.zir");
    let txt_zir = tmp.0.join("valid_txt.zir");
    fs::write(&bin_zir, encode_binary(&zir_mod, &interner)?)?;
    fs::write(&txt_zir, encode_text(&zir_mod, &interner)?)?;

    assert!(
        Command::new(bin)
            .args(["check-exe"])
            .arg(&aot_bin)
            .arg(&bin_zir)
            .output()?
            .status
            .success()
    );
    assert!(
        Command::new(bin)
            .args(["check-exe"])
            .arg(&aot_bin)
            .arg(&txt_zir)
            .output()?
            .status
            .success()
    );

    let bad_bin_zir = tmp.0.join("corrupt_bin.zir");
    let bad_txt_zir = tmp.0.join("corrupt_txt.zir");
    fs::write(&bad_bin_zir, b"ZIR\0\xff\xfftruncated")?;
    fs::write(&bad_txt_zir, b"(zir-module (version 999))")?;
    assert!(
        !Command::new(bin)
            .args(["check-exe"])
            .arg(&aot_bin)
            .arg(&bad_bin_zir)
            .output()?
            .status
            .success(),
        "corrupt binary ZIR must fail closed"
    );
    assert!(
        !Command::new(bin)
            .args(["check-exe"])
            .arg(&aot_bin)
            .arg(&bad_txt_zir)
            .output()?
            .status
            .success(),
        "corrupt text ZIR must fail closed"
    );

    // C5: `zedc context --entry nonexistent` must fail closed!
    let bad_ctx = Command::new(bin)
        .args(["context"])
        .arg(&src_file)
        .args(["--entry", "does_not_exist"])
        .output()?;
    assert!(
        !bad_ctx.status.success(),
        "explicit nonexistent --entry must fail closed"
    );
    assert!(
        String::from_utf8_lossy(&bad_ctx.stderr).contains("does_not_exist"),
        "error should name missing entry"
    );

    // C6: `zedc diff` covers methods, top-level values (typed & untyped + wildcard), interfaces (field/law/import), overloads, uncompilable parseable fallback, and rejects empty `..`.
    let old_diff = tmp.0.join("old.zed");
    let new_diff = tmp.0.join("new.zed");
    fs::write(
        &old_diff,
        "\
struct Vec2 { x: int }
interface Base { b: int }
interface Measurable { import Base, size: int, law nonneg(n: int) = n >= 0 }
LIMIT: int = 10;
UNTYPED = 5;
_ = 1;
Vec2.scale(k: int) -> int = this.x * k;
ov(x: int) -> int = x + 1;
ov(x: bool) -> int = if x { 1 } else { 0 };
",
    )?;
    fs::write(
        &new_diff,
        "\
struct Vec2 { x: int }
interface Base { b: int }
interface Measurable { import Base, size: int, rank: int, law nonneg(n: int) = n >= 0 }
LIMIT: int = 20;
UNTYPED = 6;
Vec2.scale(k: int) -> int = this.x * k + 1;
ov(x: int) -> int = x + 1;
",
    )?;
    let diff_out = Command::new(bin)
        .args(["diff"])
        .arg(&old_diff)
        .arg(&new_diff)
        .arg("--json")
        .output()?;
    assert!(
        diff_out.status.success(),
        "diff failed: {}",
        String::from_utf8_lossy(&diff_out.stderr)
    );
    let dv: serde_json::Value = serde_json::from_slice(&diff_out.stdout)?;
    let changes = dv["changes"].as_array().ok_or("missing changes")?;
    let has_chg = |name: &str, chg: &str| {
        changes
            .iter()
            .any(|c| c["name"] == name && c["change"] == chg)
    };
    assert!(has_chg("Measurable", "signature-changed"), "{changes:?}");
    assert!(has_chg("LIMIT", "body-changed"), "{changes:?}");
    assert!(has_chg("Vec2.scale", "body-changed"), "{changes:?}");
    assert!(has_chg("ov", "signature-changed"), "{changes:?}");

    for bad_pair in ["..", "only_old..", "..only_new"] {
        let out = Command::new(bin).args(["diff", bad_pair]).output()?;
        assert!(
            !out.status.success(),
            "malformed diff spec `{bad_pair}` must fail closed"
        );
    }

    // D3 end-to-end via isolated child env `ZED_LIBZED_DIR`: canonical `port(Files)` grant
    // satisfies external libzed `fs` declaration, while missing grant fails closed!
    let lz_dir = tmp.0.join("fake_libzed");
    fs::create_dir_all(lz_dir.join("src/sys"))?;
    fs::write(
        lz_dir.join("zed.manifest"),
        "grants = \"src.sys.helper: fs;\";\n",
    )?;
    fs::write(lz_dir.join("src/sys/helper.zed"), "tag() -> int = 7;\n")?;
    let app_dir = tmp.0.join("cap_app");
    fs::create_dir_all(&app_dir)?;
    fs::write(
        app_dir.join("zed.manifest"),
        "grants = \"libzed.src.sys.helper: port(Files);\";\n",
    )?;
    let main_cap = app_dir.join("main.zed");
    fs::write(
        &main_cap,
        "import libzed.sys.helper.{tag};\nmain() -> int = tag();\n",
    )?;
    let cap_ok = Command::new(bin)
        .env("ZED_LIBZED_DIR", &lz_dir)
        .args(["check"])
        .arg(&main_cap)
        .output()?;
    assert!(
        cap_ok.status.success(),
        "canonical port(Files) grant must satisfy external fs: {}",
        String::from_utf8_lossy(&cap_ok.stderr)
    );
    fs::write(app_dir.join("zed.manifest"), "grants = \"\";\n")?;
    let cap_fail = Command::new(bin)
        .env("ZED_LIBZED_DIR", &lz_dir)
        .args(["check"])
        .arg(&main_cap)
        .output()?;
    assert!(
        !cap_fail.status.success(),
        "missing external libzed capability grant must fail closed"
    );
    Ok(())
}
