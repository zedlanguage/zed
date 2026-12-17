//! End-to-end 4-way differential parity, `< 1 MB` stripped AOT ELF verification, and `@cryptosafe`
//! negative controls for `UMP-1B` Static Perceus Partial-Evaluation Lowering across all three
//! Pure-Zed backends (`x64_full`, `arm64_full`, `wasm_full`).

#![forbid(unsafe_code)]

mod ump_pure_zed_backends_support;

use std::error::Error;
use std::fs;
use std::process::Command;

use ump_pure_zed_backends_support::{
    TempDirGuard, link_and_compile_dot, repo_root, stage_backend_driver,
};
use zed_codegen::ffi_call::{extract_elf_rpaths, extract_elf_symbol_records};
use zed_codegen::{
    AotConfig, AotOutputMode, COMPILER_SYMBOL_DENYLIST, LinkConfig, OptLevel, emit_module_object,
    link_executable,
};
use zed_driver::SyntaxMode::DotAssign;
use zed_driver::{
    MAX_STANDALONE_AOT_BYTES, OracleConfig, inspect_elf64, verify_differential_with_mode,
};
use zed_span::FileId;
use zed_syntax::format_source_canonical_with_mode;

type TestRes = Result<(), Box<dyn Error>>;

fn verify_four_way_backend(
    backend_subpath: &str,
    tag: &str,
    drv_src: &str,
    expected: &str,
) -> TestRes {
    let (_tmp_d, entry) = stage_backend_driver(backend_subpath, tag, drv_src)?;
    let (linked, unit) = link_and_compile_dot(tag, &entry)?;
    let rep = verify_differential_with_mode(tag, &linked, &OracleConfig::default(), DotAssign)?;
    assert_eq!(rep.max_check_executions, 1, "[{tag}] duplicated check");
    assert_eq!(rep.kernel_canonical, rep.jit_pre_pe_canonical);
    assert_eq!(rep.jit_pre_pe_canonical, rep.jit_post_pe_canonical);
    assert_eq!(rep.jit_post_pe_canonical, rep.aot_canonical);
    assert_eq!(rep.aot_canonical, expected, "[{tag}] unexpected digest");
    assert!(
        rep.aot_size_bytes < MAX_STANDALONE_AOT_BYTES,
        "[{tag}] stripped AOT ELF {} B >= 1 MB",
        rep.aot_size_bytes
    );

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
            ..AotConfig::default()
        },
    )?;
    assert!(!extract_elf_symbol_records(&obj.bytes)?.is_empty());
    assert!(extract_elf_rpaths(&obj.bytes)?.is_empty());

    let tmp = TempDirGuard::new(tag)?;
    let exe_path = tmp.path().join(tag);
    let mut lcfg = LinkConfig::new(&exe_path);
    lcfg.strip = true;
    let linked_exe = link_executable(&obj, &lcfg)?;
    assert!(linked_exe.size_bytes < MAX_STANDALONE_AOT_BYTES);
    let elf_bytes = fs::read(&linked_exe.path)?;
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
    let run = Command::new(&linked_exe.path).output()?;
    assert!(run.status.success(), "[{tag}] AOT run failed: {run:?}");
    let stdout = String::from_utf8(run.stdout)?;
    assert_eq!(stdout.trim(), expected, "[{tag}] AOT stdout mismatch");
    Ok(())
}

#[test]
fn ump_pure_zed_backends_hygiene_elision_cryptosafe_and_4way_parity() -> TestRes {
    let ump_files = [
        "zed/backend/x64_full/ump_elide.zed",
        "zed/backend/x64_full/ump_elide_test.zed",
        "zed/backend/arm64_full/ump_elide.zed",
        "zed/backend/wasm_full/ump_elide.zed",
    ];
    for rel in ump_files {
        let src = fs::read_to_string(repo_root().join(rel))?;
        let lines: Vec<&str> = src.lines().collect();
        assert!(
            lines.len() <= 500,
            "{rel} exceeds 500 LOC ({})",
            lines.len()
        );
        let max_col = lines.iter().map(|l| l.len()).max().unwrap_or(0);
        assert!(max_col <= 110, "{rel} exceeds 110 cols ({max_col})");
        let fmt = format_source_canonical_with_mode(FileId(0), &src, DotAssign)
            .map_err(|e| format!("{rel} format error: {e:?}"))?;
        assert_eq!(src, fmt.formatted, "{rel} drifts from CanonFmt(DotAssign)");
    }

    verify_four_way_backend(
        "zed/backend/x64_full",
        "ump_x64_full_4way",
        r#"
import inst.{REG_RBX, REG_RDI, REG_RSI};
import ump_elide.{
  UMP_DROP_DYNAMIC, UMP_DROP_SHARED, UMP_DROP_UNIQUE, UmpNodeElision,
  emit_x64_cow_guard, emit_x64_dismantle_take, emit_x64_drop, emit_x64_try_reuse,
  ump_emit_empty, ump_node_dynamic,
};
main() -> int {
  p_el = UmpNodeElision(
    elide_cow_check: true, unconditional_reuse: true, unconditional_dismantle: true,
    unique_pre_drop_mask: 1, unique_post_drop_mask: 0, shared_pre_drop_mask: 2, shared_post_drop_mask: 0,
  );
  d_drop = emit_x64_drop(ump_emit_empty(), REG_RBX, UMP_DROP_DYNAMIC, false, false);
  u_drop = emit_x64_drop(ump_emit_empty(), REG_RBX, UMP_DROP_UNIQUE, false, false);
  s_drop = emit_x64_drop(ump_emit_empty(), REG_RDI, UMP_DROP_SHARED, false, false);
  c_drop = emit_x64_drop(ump_emit_empty(), REG_RBX, UMP_DROP_UNIQUE, true, true);
  d_cow = emit_x64_cow_guard(ump_emit_empty(), REG_RBX, ump_node_dynamic(), false, false);
  e_cow = emit_x64_cow_guard(ump_emit_empty(), REG_RBX, p_el, false, false);
  p_cow = emit_x64_cow_guard(ump_emit_empty(), REG_RBX, p_el, false, true);
  c_cow = emit_x64_cow_guard(ump_emit_empty(), REG_RBX, p_el, true, true);
  d_re = emit_x64_try_reuse(ump_emit_empty(), REG_RBX, REG_RSI, 32, ump_node_dynamic(), false, false);
  e_re = emit_x64_try_reuse(ump_emit_empty(), REG_RBX, REG_RSI, 32, p_el, false, false);
  d_dm = emit_x64_dismantle_take(ump_emit_empty(), REG_RBX, REG_RSI, 16, ump_node_dynamic(), false, false);
  e_dm = emit_x64_dismantle_take(ump_emit_empty(), REG_RBX, REG_RSI, 16, p_el, false, false);
  ok = u_drop.buf.len < d_drop.buf.len && s_drop.buf.len == 4 && s_drop.buf.len < d_drop.buf.len
    && u_drop.cmp_rc_count == 0 && s_drop.cmp_rc_count == 0 && s_drop.branch_count == 0
    && e_cow.buf.len == 0 && e_cow.buf.len < d_cow.buf.len && p_cow.assert_unique_calls == 1
    && e_re.buf.len < d_re.buf.len && e_re.cmp_rc_count == 0
    && e_dm.buf.len < d_dm.buf.len && e_dm.cmp_rc_count == 0
    && c_drop.buf.len == d_drop.buf.len && c_drop.unique_elisions == 0
    && c_cow.buf.len == d_cow.buf.len && c_cow.cow_elisions == 0;
  if ok then 101 else -1
}
"#,
        "int:101",
    )?;

    verify_four_way_backend(
        "zed/backend/arm64_full",
        "ump_arm64_full_4way",
        r#"
import consts.{A64_REG_X0, A64_REG_X1, A64_REG_X2};
import ump_elide.{
  UMP_DROP_DYNAMIC, UMP_DROP_SHARED, UMP_DROP_UNIQUE, UmpNodeElision,
  emit_arm64_cow_guard, emit_arm64_dismantle_take, emit_arm64_drop, emit_arm64_try_reuse,
  ump_arm64_empty, ump_node_dynamic,
};
main() -> int {
  p_el = UmpNodeElision(
    elide_cow_check: true, unconditional_reuse: true, unconditional_dismantle: true,
    unique_pre_drop_mask: 1, unique_post_drop_mask: 0, shared_pre_drop_mask: 2, shared_post_drop_mask: 0,
  );
  d_drop = emit_arm64_drop(ump_arm64_empty(), A64_REG_X1, UMP_DROP_DYNAMIC, false, false);
  u_drop = emit_arm64_drop(ump_arm64_empty(), A64_REG_X1, UMP_DROP_UNIQUE, false, false);
  s_drop = emit_arm64_drop(ump_arm64_empty(), A64_REG_X1, UMP_DROP_SHARED, false, false);
  c_drop = emit_arm64_drop(ump_arm64_empty(), A64_REG_X1, UMP_DROP_UNIQUE, true, true);
  d_cow = emit_arm64_cow_guard(ump_arm64_empty(), A64_REG_X1, ump_node_dynamic(), false, false);
  e_cow = emit_arm64_cow_guard(ump_arm64_empty(), A64_REG_X1, p_el, false, false);
  p_cow = emit_arm64_cow_guard(ump_arm64_empty(), A64_REG_X0, p_el, false, true);
  c_cow = emit_arm64_cow_guard(ump_arm64_empty(), A64_REG_X1, p_el, true, true);
  d_re = emit_arm64_try_reuse(ump_arm64_empty(), A64_REG_X1, A64_REG_X2, 32, ump_node_dynamic(), false, false);
  e_re = emit_arm64_try_reuse(ump_arm64_empty(), A64_REG_X1, A64_REG_X2, 32, p_el, false, false);
  d_dm = emit_arm64_dismantle_take(ump_arm64_empty(), A64_REG_X1, A64_REG_X2, 16, ump_node_dynamic(), false, false);
  e_dm = emit_arm64_dismantle_take(ump_arm64_empty(), A64_REG_X1, A64_REG_X2, 16, p_el, false, false);
  ok = u_drop.words.len < d_drop.words.len && s_drop.words.len == 3 && s_drop.words.len < d_drop.words.len
    && u_drop.cmp_rc_count == 0 && s_drop.cmp_rc_count == 0 && s_drop.branch_count == 0
    && e_cow.words.len == 0 && e_cow.words.len < d_cow.words.len && p_cow.assert_unique_calls == 1
    && e_re.words.len < d_re.words.len && e_re.cmp_rc_count == 0
    && e_dm.words.len == 1 && e_dm.words.len < d_dm.words.len && e_dm.cmp_rc_count == 0
    && c_drop.words.len == d_drop.words.len && c_drop.unique_elisions == 0
    && c_cow.words.len == d_cow.words.len && c_cow.cow_elisions == 0;
  if ok then 202 else -2
}
"#,
        "int:202",
    )?;

    verify_four_way_backend(
        "zed/backend/wasm_full",
        "ump_wasm_full_4way",
        r#"
import ump_elide.{
  UMP_DROP_DYNAMIC, UMP_DROP_SHARED, UMP_DROP_UNIQUE, UmpNodeElision,
  emit_wasm_cow_guard, emit_wasm_dismantle_take, emit_wasm_drop, emit_wasm_try_reuse,
  ump_node_dynamic, ump_wasm_empty,
};
main() -> int {
  p_el = UmpNodeElision(
    elide_cow_check: true, unconditional_reuse: true, unconditional_dismantle: true,
    unique_pre_drop_mask: 1, unique_post_drop_mask: 0, shared_pre_drop_mask: 2, shared_post_drop_mask: 0,
  );
  d_drop = emit_wasm_drop(ump_wasm_empty(), 0, 3, UMP_DROP_DYNAMIC, false, false);
  u_drop = emit_wasm_drop(ump_wasm_empty(), 0, 3, UMP_DROP_UNIQUE, false, false);
  s_drop = emit_wasm_drop(ump_wasm_empty(), 0, 3, UMP_DROP_SHARED, false, false);
  c_drop = emit_wasm_drop(ump_wasm_empty(), 0, 3, UMP_DROP_UNIQUE, true, true);
  d_cow = emit_wasm_cow_guard(ump_wasm_empty(), 0, ump_node_dynamic(), false, false);
  e_cow = emit_wasm_cow_guard(ump_wasm_empty(), 0, p_el, false, false);
  p_cow = emit_wasm_cow_guard(ump_wasm_empty(), 0, p_el, false, true);
  c_cow = emit_wasm_cow_guard(ump_wasm_empty(), 0, p_el, true, true);
  d_re = emit_wasm_try_reuse(ump_wasm_empty(), 1, 0, 32, ump_node_dynamic(), false, false);
  e_re = emit_wasm_try_reuse(ump_wasm_empty(), 1, 0, 32, p_el, false, false);
  d_dm = emit_wasm_dismantle_take(ump_wasm_empty(), 1, 0, 16, ump_node_dynamic(), false, false);
  e_dm = emit_wasm_dismantle_take(ump_wasm_empty(), 1, 0, 16, p_el, false, false);
  ok = u_drop.buf.len < d_drop.buf.len && s_drop.buf.len < d_drop.buf.len
    && u_drop.cmp_rc_count == 0 && s_drop.cmp_rc_count == 0 && s_drop.branch_count == 0
    && e_cow.buf.len == 0 && e_cow.buf.len < d_cow.buf.len && p_cow.assert_unique_calls == 1
    && e_re.buf.len < d_re.buf.len && e_re.cmp_rc_count == 0
    && e_dm.buf.len < d_dm.buf.len && e_dm.cmp_rc_count == 0
    && c_drop.buf.len == d_drop.buf.len && c_drop.unique_elisions == 0
    && c_cow.buf.len == d_cow.buf.len && c_cow.cow_elisions == 0;
  if ok then 303 else -3
}
"#,
        "int:303",
    )?;
    Ok(())
}
