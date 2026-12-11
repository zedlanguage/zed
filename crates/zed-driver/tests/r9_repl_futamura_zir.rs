//! WP-C verification suite (`crates/zed-driver/tests/r9_repl_futamura_zir.rs`):
//! Covers derived Perceus RC verification (`NEW-P1-3`), independent M4 native executor
//! parity and mutation control (`P1-2`), live `repl_exec_futamura` command routing and
//! `:undo` capability gating (`P1-3`), and 4-way `< 1 MB` stripped AOT ELF parity.

#![forbid(unsafe_code)]

use std::error::Error;
use std::fs;
use std::path::{Path, PathBuf};
use std::process::Command;
use std::sync::atomic::{AtomicU64, Ordering};

use zed_codegen::ffi_call::{extract_elf_rpaths, extract_elf_symbol_records};
use zed_codegen::{
    AotConfig, AotOutputMode, COMPILER_SYMBOL_DENYLIST, LinkConfig, OptLevel, emit_module_object,
    link_executable,
};
use zed_driver::{
    CompileConfig, DiagFormat, MAX_STANDALONE_AOT_BYTES, OracleConfig, RunConfig,
    compile_source_with_mode, inspect_elf64, run_jit, verify_differential_with_mode,
};
use zed_syntax::SyntaxMode;

type TestRes = Result<(), Box<dyn Error>>;
static TMP_SEQ: AtomicU64 = AtomicU64::new(0);

struct TempDirGuard(PathBuf);
impl TempDirGuard {
    fn new(tag: &str) -> Result<Self, Box<dyn Error>> {
        let dir = std::env::temp_dir().join(format!(
            "zed_r9_rfut_zir_{tag}_{}_{}",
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

fn read_tooling(rel: &str) -> Result<String, Box<dyn Error>> {
    Ok(fs::read_to_string(
        PathBuf::from(env!("CARGO_MANIFEST_DIR"))
            .join("../../zed/tooling")
            .join(rel),
    )?)
}

fn assemble_wpc_stack() -> Result<String, Box<dyn Error>> {
    let mut out = String::new();
    for rel in [
        "repl.zed",
        "repl/futamura_parse.zed",
        "repl/futamura_parse_expr.zed",
        "repl/futamura_zir.zed",
        "repl/futamura_zir_wx.zed",
        "repl/futamura_native.zed",
        "repl/futamura.zed",
        "repl/futamura_redef.zed",
        "repl/futamura_dispatch.zed",
    ] {
        out.push_str(&read_tooling(rel)?);
        out.push('\n');
    }
    Ok(out)
}

fn zed_bytes(s: &str) -> String {
    let xs: Vec<String> = s.bytes().map(|b| b.to_string()).collect();
    format!("Bytes({})", xs.join(", "))
}

fn run_jit_canon(tag: &str, src: &str) -> Result<String, Box<dyn Error>> {
    let unit = compile_source_with_mode(tag, src, CompileConfig::default(), SyntaxMode::DotAssign)?;
    assert!(
        !unit.has_errors(),
        "[{tag}] {}",
        unit.render_diagnostics(DiagFormat::Plain)
    );
    let out = run_jit(&unit, &RunConfig::default(), None)?;
    assert_eq!(out.live_objects, 0, "[{tag}] RtHeap leak");
    Ok(out.canonical)
}

fn assert_4way_elf(tag: &str, src: &str, expected: &str) -> TestRes {
    let unit = compile_source_with_mode(tag, src, CompileConfig::default(), SyntaxMode::DotAssign)?;
    assert!(
        !unit.has_errors(),
        "[{tag}] {}",
        unit.render_diagnostics(DiagFormat::Plain)
    );
    let jit_out = run_jit(&unit, &RunConfig::default(), None)?;
    assert!(jit_out.live_objects == 0 && jit_out.canonical == expected);
    let rep =
        verify_differential_with_mode(tag, src, &OracleConfig::default(), SyntaxMode::DotAssign)?;
    assert!(
        rep.kernel_canonical == expected
            && rep.jit_pre_pe_canonical == expected
            && rep.jit_post_pe_canonical == expected
            && rep.aot_canonical == expected
            && rep.max_check_executions <= 1
            && rep.aot_size_bytes < MAX_STANDALONE_AOT_BYTES
    );
    let res = unit.residual().ok_or("missing residual")?;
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
    assert!(
        !extract_elf_symbol_records(&obj.bytes)?.is_empty()
            && extract_elf_rpaths(&obj.bytes)?.is_empty()
    );
    let tmp = TempDirGuard::new(tag)?;
    let mut lcfg = LinkConfig::new(tmp.path().join(tag));
    lcfg.strip = true;
    let linked = link_executable(&obj, &lcfg)?;
    assert!(linked.size_bytes < MAX_STANDALONE_AOT_BYTES);
    let elf = fs::read(&linked.path)?;
    let info = inspect_elf64(&elf)?;
    for sym in info
        .defined
        .iter()
        .map(|s| s.name.as_str())
        .chain(info.undefined.iter().map(String::as_str))
    {
        let low = sym.to_ascii_lowercase();
        for bad in COMPILER_SYMBOL_DENYLIST {
            assert!(!low.contains(bad), "[{tag}] leaked compiler symbol `{sym}`");
        }
    }
    assert!(extract_elf_rpaths(&elf)?.is_empty());
    let out = Command::new(&linked.path).output()?;
    assert!(out.status.success() && String::from_utf8(out.stdout)?.trim() == expected);
    Ok(())
}

#[test]
fn r9_repl_futamura_zir_newp1_3_derived_rc_dups() -> TestRes {
    let stack = assemble_wpc_stack()?;
    let sq = zed_bytes("fn(p) = p * p");
    let driver = format!(
        r#"
main() -> (bool, bool, bool, bool) = {{
    ops = [1, 4, 12]; aa = [0, 0, 1]; ab = [0, 0, 0];
    ah = fzir_compute_alpha_hash(ops, aa, ab, 1, 1);
    bad_m = FzirModule(
        ops: ops, arg_a: aa, arg_b: ab, param_count: 1, ret_ty: 1, sig_hash: 101, alpha_hash: ah,
        required_caps: 0, taint_level: 0, reads_secret: false, cryptosafe: false,
        rc_allocs: 3, rc_dups: 0, rc_drops: 2, rc_live_out: 1,
        node_ranks: [0, 1, 2], rank_from: [0, 0, 1], rank_to: [1, 1, 2], verified: false,
    );
    good_m = bad_m with {{ rc_dups = 1, rc_drops = 3 }};
    rej_bad = match fzir_verify_module(bad_m, 768) {{ #invalidZir -> true, _ -> false }};
    acc_good = match fzir_verify_module(good_m, 768) {{ true -> true, _ -> false }};
    parsed_ok = match fparse_compile_source({sq}, 0, 0, false) {{
        #invalidZir -> false,
        pkt -> match fzir_verify_module(fzir_from_packet(pkt), 768) {{ true -> true, _ -> false }},
    }};
    affine_ok = match fzir_verify_module(fzir_build_affine_fn(3, 2, 0), 768) {{ true -> true, _ -> false }};
    (rej_bad, acc_good, parsed_ok, affine_ok)
}};
"#
    );
    assert_4way_elf(
        "r9_rfut_zir_newp1_3",
        &format!("{stack}\n{driver}"),
        "tuple:(bool:true,bool:true,bool:true,bool:true)",
    )
}

#[test]
fn r9_repl_futamura_zir_p1_2_independent_parity_and_mutation_control() -> TestRes {
    let stack = assemble_wpc_stack()?;
    let fn_src = zed_bytes("fn(p) = p * 6 + 6");
    let driver = format!(
        r#"
main() -> (bool, int) = {{
    mis = match fzir_check_four_mode_parity_src({fn_src}, fzir_build_affine_fn(6, 7, 0), 6, 768) {{
        #parityMismatch -> true, _ -> false,
    }};
    ok_val = match fzir_check_four_mode_parity_src({fn_src}, fzir_build_affine_fn(6, 6, 0), 6, 768) {{
        #invalidZir -> -1, #capDenied -> -2, #divByZero -> -3, #parityMismatch -> -4,
        v -> if v.agreed {{ v.val }} else {{ -5 }},
    }};
    (mis, ok_val)
}};
"#
    );
    assert_4way_elf(
        "r9_rfut_zir_p1_2",
        &format!("{stack}\n{driver}"),
        "tuple:(bool:true,int:42)",
    )?;

    // Mutation control: changing `fz_eval_ops` op 4 (`la * lb` -> `la + lb`) MUST trigger `#parityMismatch`
    // because M4 `fzn_exec_page` in `futamura_native.zed` is completely independent of `fz_eval_ops`.
    let needle = "else if op == 4 { la * lb }";
    assert!(stack.contains(needle), "missing fz_eval_ops mul needle");
    let mutated = stack.replacen(needle, "else if op == 4 { la + lb }", 1);
    let mut_driver = format!(
        "main() -> bool = match fzir_check_four_mode_parity_src({fn_src}, fzir_build_affine_fn(6, 6, 0), 6, 768) {{ #parityMismatch -> true, _ -> false }};\n"
    );
    assert_eq!(
        run_jit_canon("r9_rfut_zir_p1_2_mut", &format!("{mutated}\n{mut_driver}"))?,
        "bool:true"
    );
    Ok(())
}

#[test]
fn r9_repl_futamura_zir_p1_3_live_dispatch_and_undo_cap_gating() -> TestRes {
    let stack = assemble_wpc_stack()?;
    let c_redef = zed_bytes(":redef 0 fn(p) = p * 6 + 6");
    let c_eval = zed_bytes(":eval-zir 7");
    let c_comp = zed_bytes(":compile-zir 0");
    let c_mode_i = zed_bytes(":mode interp");
    let c_mode_a = zed_bytes(":mode auto");
    let c_zir = zed_bytes(":zir fn(p) = p * 2 + 1");
    let c_par = zed_bytes(":parity fn(p) = p * 6 + 6");
    let c_undo = zed_bytes(":undo");
    let driver = format!(
        r#"
local un_rf(r: ReplFutOut | #invalidScript | #unknownCommand | #missingArg | #invalidMode | #invalidArg | #invalidSlot | #fnRemoved | #capDenied | #invalidZir | #invalidConfig | #divByZero | #parityMismatch | #emptyHistory, fb: FutamuraSession) -> ReplFutOut =
    r else (#invalidScript | #unknownCommand | #missingArg | #invalidMode | #invalidArg
        | #invalidSlot | #fnRemoved | #capDenied | #invalidZir | #invalidConfig
        | #divByZero | #parityMismatch | #emptyHistory) -> fdisp_ok(fb, -1, 0, -999, 0);

main() -> (bool, int, int, bool) = {{
    s0 = match rfut_session_new(8, 1, 0, 768) {{ #invalidConfig -> rfut_dummy_sess(), st -> st }};
    o_def = un_rf(repl_exec_futamura(s0, 0, {c_redef}), s0);
    o_ev1 = un_rf(repl_exec_futamura(o_def.session, 0, {c_eval}), o_def.session);
    o_cmp = un_rf(repl_exec_futamura(o_ev1.session, 0, {c_comp}), o_ev1.session);
    o_ev2 = un_rf(repl_exec_futamura(o_cmp.session, 0, {c_eval}), o_cmp.session);
    o_mi = un_rf(repl_exec_futamura(o_ev2.session, 0, {c_mode_i}), o_ev2.session);
    o_ma = un_rf(repl_exec_futamura(o_mi.session, 0, {c_mode_a}), o_mi.session);
    o_zr = un_rf(repl_exec_futamura(o_ma.session, 0, {c_zir}), o_ma.session);
    o_pr = un_rf(repl_exec_futamura(o_zr.session, 0, {c_par}), o_zr.session);
    // Redefine slot 0 then undo via repl_exec_futamura.
    o_r2 = un_rf(repl_exec_futamura(o_pr.session, 0, {c_redef}), o_pr.session);
    o_u_empty = match repl_exec_futamura(o_r2.session, 0, {c_undo}) {{ #emptyHistory -> true, _ -> false }};
    undo_denied = match repl_dispatch_futamura_command({c_undo}, 256, -999, 1, 0, false, 0) {{
        #capDenied -> true, _ -> false,
    }};
    ok = o_def.reply.status == 0 && o_ev1.reply.val == 48 && o_cmp.reply.status == 0
        && o_ev2.reply.val == 48 && o_mi.session.exec_mode == 1 && o_ma.session.exec_mode == 0
        && o_zr.reply.status == 0 && o_zr.reply.val > 0 && o_pr.reply.val == 42
        && o_u_empty && undo_denied && rfut_verify_reconciled(o_r2.session);
    (ok, o_ev1.reply.val, o_pr.reply.val, undo_denied)
}};
"#
    );
    assert_4way_elf(
        "r9_rfut_zir_p1_3",
        &format!("{stack}\n{driver}"),
        "tuple:(bool:true,int:48,int:42,bool:true)",
    )
}
