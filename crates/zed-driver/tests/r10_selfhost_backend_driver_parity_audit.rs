//! Pre-`v0.0.1` adversarial Rust-vs-Selfhost differential parity audit for
//! `zed/selfhost/{codegen,driver,zedc,stage1_driver}/`:
//! 1. `codegen/proof_taint.zed` vs `crates/zed-codegen/src/proof_taint.rs` (`997d0c0a`, CG-01..03):
//!    unguarded `@foreign` import return values MUST be marked `UNTRACKED_BIT` (`forced_boxed`).
//! 2. `codegen/mlir/{primitive,runtime,low_float}.zed` vs `crates/zed-codegen/src/mlir/` (`4963a233`):
//!    `PrimOp::CastFloatFormat` -> `"cast_float_fmt"`, `#define INVALID`, and portable `z_cast_float_fmt`.
//! 3. `driver/live_patch/{live_exec,live_exec_zir}.zed` vs `crates/zed-driver/src/live_patch/` (`e8c2c25d`):
//!    reactive unit edits MUST automatically tombstone functions deleted from that unit.
//! 4. `zedc/{zedc_lib_parse,zedc_lib_parse_core}.zed` & `stage1_driver/cli_post_retire.zed` vs
//!    `crates/zedc/src/commands.rs` (`25d3bf2f`): fail-closed rejection of `--standalone` on native CPU
//!    or explicit `wasm32-wasi`/`wasm32-wasip1` targets (for both global and subcommand flags).
//! 5. 4-way differential parity (`zed-kernel == Pre-PE JIT == Post-PE JIT == stripped AOT ELF < 1 MB`,
//!    0 compiler symbols, `live_objects() == 0`).
//! 6. Hardware-PMU `1x -> 8x` scaling (`zed-benchkit`) with negative controls.

#![forbid(unsafe_code)]

#[expect(
    dead_code,
    reason = "shared codegen_s1 harness exposes helpers for sibling suites"
)]
#[path = "r8_selfhost_port_codegen_s1/helpers.rs"]
mod cg_helpers;

#[expect(
    dead_code,
    reason = "shared driver_s2 harness exposes helpers for sibling suites"
)]
#[path = "r8_selfhost_port_driver_s2/helpers.rs"]
mod drv_helpers;

#[expect(
    dead_code,
    reason = "shared zedc harness exposes helpers for sibling suites"
)]
#[path = "r8_selfhost_port_zedc/helpers.rs"]
mod zedc_helpers;

use std::error::Error;
use std::fs;
use std::path::{Path, PathBuf};

use zed_benchkit::{
    BytesExpectation, CountingAllocator, WorkExpectation, black_box, check_scaling,
};
use zed_driver::SyntaxMode::DotAssign;
use zed_driver::{
    CompileConfig, DiagFormat, MAX_STANDALONE_AOT_BYTES, OracleConfig, PackageConfig,
    compile_source_with_mode, link_workspace_to_source, load_workspace_from_file,
    render_diagnostics, verify_differential_with_mode,
};
use zed_rt::{DEFAULT_STACK_LIMIT, OwnedWord, RtContext};

#[global_allocator]
static ALLOC: CountingAllocator = CountingAllocator;

type TestRes = Result<(), Box<dyn Error>>;

fn repo_root() -> PathBuf {
    Path::new(env!("CARGO_MANIFEST_DIR"))
        .parent()
        .and_then(Path::parent)
        .map(Path::to_path_buf)
        .unwrap_or_else(|| PathBuf::from("."))
}

fn stage_zedc_with_stage1(tag: &str) -> Result<zedc_helpers::StagedWorkspace, Box<dyn Error>> {
    let ws = zedc_helpers::StagedWorkspace::new(tag)?;
    let s1_dst = ws.root.join("stage1_driver");
    fs::create_dir_all(&s1_dst)?;
    fs::copy(
        repo_root().join("zed/selfhost/stage1_driver/cli_post_retire.zed"),
        s1_dst.join("cli_post_retire.zed"),
    )?;
    Ok(ws)
}

#[test]
fn diff_proof_taint_foreign_import_parity() -> TestRes {
    let probe = r##"
import codegen.proof_taint.{analyze_taint_and_calls};
import intern.interner.{sym_id};
import span.types.{span_synthetic};
import zir.builder.{
  builder_add_function,
  builder_create_region,
  builder_finish,
  builder_new,
  builder_set_region_results,
};
import zir.builder_emit.{builder_emit_const};
import zir.facts.{edge_fact_typed};
import zir.ffi_meta.{ZirFfiPrim, ZirForeignImport};
import zir.ffi_meta_mod.{builder_record_foreign_import};
import zir.rc_insert.{plan_module_rc};

local build_mod(is_foreign: bool) -> int {
  sp = span_synthetic();
  b0 = builder_new();
  (b1, r0, _) = builder_create_region(b0, #function, []) else _ -> (b0, 0, []);
  (b2, _, v0) = builder_emit_const(b1, r0, #int(42), edge_fact_typed(#int), sp) else _ -> (b1, 0, 0);
  b3 = builder_set_region_results(b2, r0, [v0]) else _ -> b2;
  (b4, fid) = builder_add_function(b3, sym_id(0), r0, true, sp) else _ -> (b3, 0);
  ret_p: ZirFfiPrim = #i64;
  b5 = if is_foreign {
    builder_record_foreign_import(
      b4,
      ZirForeignImport(
        func: fid,
        library: "libm.so.6",
        symbol: "c_ret_int",
        isolated: false,
        commutes_all: false,
        params: [],
        param_consumes: [],
        ret: ret_p,
        ret_must_consume: false,
        release_symbol: #none,
        lost_atom: 0,
        signal_atom: 0,
        exit_atom: 0,
        none_atom: 0,
      ),
    )
  } else { b4 };
  m = builder_finish(b5);
  match plan_module_rc(m) {
    #ok(rc) -> {
      ta = analyze_taint_and_calls(m, rc, [r0]);
      boxed = ta.forced_boxed[v0] else #outOfBounds -> false;
      if boxed then 1 else 0
    },
    _ -> -1,
  }
}

probe() -> int = build_mod(true) * 10 + build_mod(false);
main() -> int = 1;
"##;
    let sh = cg_helpers::Oracle::compile("proof_taint_ffi", probe, &["probe"])?;
    let code = sh.call_int("probe", &[])?;
    assert_eq!(
        code, 10,
        "expected foreign import boxed=1 and plain leaf boxed=0 (10), got {code}"
    );
    Ok(())
}

#[test]
fn diff_mlir_cast_float_fmt_and_runtime_parity() -> TestRes {
    let probe = r##"
import codegen.atom_table.{atom_table_default};
import codegen.mlir.primitive.{mlir_scalar_name};
import codegen.mlir.runtime.{mlir_runtime_operations};

local str_contains(h: Utf8String, n: Utf8String) -> bool = if n.byte_len == 0 { true }
  else if n.byte_len > h.byte_len { false } else {
    loop i {
      initial .found = false;
      while i + n.byte_len <= h.byte_len && !found;
      found' = loop j {
        initial .eq = true;
        while j < n.byte_len && eq;
        a = h.byte_at(i + j) else #outOfBounds -> -1;
        b = n.byte_at(j) else #outOfBounds -> -2;
        eq' = a == b;
      }.eq;
    }.found
  };

probe() -> int {
  op_ok = match mlir_scalar_name(#castFloatFormat) {
    #some(n) -> n == "cast_float_fmt",
    #none -> false,
  };
  atoms = atom_table_default();
  rt = mlir_runtime_operations(atoms);
  has_inv = str_contains(rt, "#define INVALID ");
  has_fn = str_contains(rt, "z_cast_float_fmt(");
  (if op_ok then 100 else 0) + (if has_inv then 10 else 0) + (if has_fn then 1 else 0)
}
main() -> int = 1;
"##;
    let sh = cg_helpers::Oracle::compile("mlir_low_float", probe, &["probe"])?;
    let code = sh.call_int("probe", &[])?;
    assert_eq!(
        code, 111,
        "expected mlir_scalar_name=100, #define INVALID=10, z_cast_float_fmt=1 (111), got {code}"
    );
    Ok(())
}

#[test]
fn diff_live_patch_deleted_fn_auto_tombstone_parity() -> TestRes {
    let probe = r##"
import driver.live_eval.cap.{live_table_config_default};
import driver.live_patch.live_exec.{
  wx_engine_apply_reactive_zir_edits,
  wx_engine_invoke_native_slot,
  wx_engine_register_zir_module,
  wx_live_patch_engine_new,
};
import driver.live_patch.live_exec_zir.{extract_zir_module_entries};
import driver.live_patch.wx_bridge_undo.{wx_patch_cap_new};
import driver.s2_core.types.{port_caps_deny_all};
import intern.interner.{StringInterner, interner_intern, interner_new};
import span.types.{span_synthetic};
import zir.builder.{
  builder_add_function,
  builder_create_region,
  builder_finish,
  builder_new,
  builder_set_region_results,
};
import zir.builder_emit.{builder_emit_const};
import zir.facts.{edge_fact_typed};
import zir.ir.{ZirModule};

local mk_two_fn_mod(include_drop: bool, keep_val: int) -> (ZirModule, StringInterner) {
  sp = span_synthetic();
  (in1, s_keep) = interner_intern(interner_new(), "keep_fn");
  (in2, s_drop) = interner_intern(in1, "drop_fn");
  b0 = builder_new();
  (b1, r0, _) = builder_create_region(b0, #function, []) else _ -> (b0, 0, []);
  (b2, _, v0) = builder_emit_const(b1, r0, #int(keep_val), edge_fact_typed(#int), sp) else _ -> (b1, 0, 0);
  b3 = builder_set_region_results(b2, r0, [v0]) else _ -> b2;
  (b4, _) = builder_add_function(b3, s_keep, r0, true, sp) else _ -> (b3, 0);
  b5 = if include_drop {
    (ba, r1, _) = builder_create_region(b4, #function, []) else _ -> (b4, 0, []);
    (bb, _, v1) = builder_emit_const(ba, r1, #int(20), edge_fact_typed(#int), sp) else _ -> (ba, 0, 0);
    bc = builder_set_region_results(bb, r1, [v1]) else _ -> bb;
    (bd, _) = builder_add_function(bc, s_drop, r1, true, sp) else _ -> (bc, 0);
    bd
  } else { b4 };
  (builder_finish(b5), in2)
}

probe() -> int {
  cap = wx_patch_cap_new(port_caps_deny_all(), true);
  eng0 = wx_live_patch_engine_new(live_table_config_default());
  (m1, in1) = mk_two_fn_mod(true, 10);
  match wx_engine_register_zir_module(eng0, cap, m1, in1) {
    #err(_) -> -1,
    #ok(r1) -> {
      (eng1, slots) = r1;
      s_keep = slots[0] else #outOfBounds -> -1;
      s_drop = slots[1] else #outOfBounds -> -1;
      (m2, in2) = mk_two_fn_mod(false, 11);
      match extract_zir_module_entries(m2, in2) {
        #err(_) -> -2,
        #ok(emod) -> match wx_engine_apply_reactive_zir_edits(eng1, cap, emod) {
          #err(_) -> -3,
          #ok(r2) -> {
            (eng2, _) = r2;
            k_res = match wx_engine_invoke_native_slot(eng2, s_keep, []) {
              #ok(r3) -> { (_, lv) = r3; match lv { #vInt(v) -> v, _ -> -5 } },
              #err(_) -> -4,
            };
            d_tomb = match wx_engine_invoke_native_slot(eng2, s_drop, []) {
              #err(#lpFunctionRemoved(_)) -> 1,
              #err(_) -> 2,
              #ok(_) -> 0,
            };
            k_res * 10 + d_tomb
          },
        },
      }
    },
  }
}
main() -> int = 1;
"##;
    let sh = drv_helpers::DriverOracle::compile("live_patch_tomb", probe, &["probe"], false)?;
    let code = sh.call_int("probe", &[])?;
    assert_eq!(
        code, 111,
        "expected keep_fn=11 and deleted drop_fn tombstoned=1 (111), got {code}"
    );
    Ok(())
}

#[test]
fn diff_cli_standalone_on_explicit_wasm32_wasi_parity() -> TestRes {
    let ws = stage_zedc_with_stage1("cli_standalone_wasi")?;
    let probe = r##"
import stage1_driver.cli_post_retire.{parse_build_args};
import zedc.zedc_lib.{validate_cli_target_routing};
import zedc.zedc_lib_parse.{parse_cli_args};

local zedc_allows(argv: [Utf8String]) -> bool = match parse_cli_args(argv) {
  #err(_) -> false,
  #ok(cli) -> match validate_cli_target_routing(cli) {
    #ok -> true,
    #err(_) -> false,
  },
};

local s1_allows(argv: [Utf8String]) -> bool = match parse_build_args(argv) {
  #usageErr(_) -> false,
  _ -> true,
};

probe() -> int {
  c1 = if !zedc_allows(["zedc", "build", "--standalone", "a.zed"]) then 1 else 0;
  c2 = if !zedc_allows(["zedc", "build", "--wasi", "a.zed"]) then 1 else 0;
  c3 = if !zedc_allows(["zedc", "build", "--target", "wasm32-wasi", "--standalone", "a.zed"]) then 1 else 0;
  c4 = if !zedc_allows(["zedc", "build", "--target", "wasm32-wasip1", "--standalone", "a.zed"]) then 1 else 0;
  c5 = if zedc_allows(["zedc", "build", "--target", "wasm", "--standalone", "a.zed"]) then 1 else 0;
  c6 = if zedc_allows(["zedc", "build", "--target", "wasm32-wasi", "--wasi", "a.zed"]) then 1 else 0;
  c7 = if !s1_allows(["stage1", "build", "--target", "wasm32-wasi", "--standalone", "a.zed"]) then 1 else 0;
  c8 = if !s1_allows(["stage1", "build", "--target", "wasm32-wasip1", "--standalone", "a.zed"]) then 1 else 0;
  c9 = if s1_allows(["stage1", "build", "--target", "wasm", "--standalone", "a.zed"]) then 1 else 0;
  c1 + c2 * 2 + c3 * 4 + c4 * 8 + c5 * 16 + c6 * 32 + c7 * 64 + c8 * 128 + c9 * 256
}
main() -> int = 1;
"##;
    let sh = zedc_helpers::Oracle::compile_with_ws("cli_standalone_wasi", ws, probe, &["probe"])?;
    let code = sh.call_int("probe", &[])?;
    assert_eq!(
        code, 511,
        "expected all 9 CLI standalone/wasi parity bits set (511), got {code:#b} ({code})"
    );
    Ok(())
}

#[test]
fn four_way_and_stripped_aot_elf_parity() -> TestRes {
    let ws = stage_zedc_with_stage1("four_way_cli")?;
    let probe = r##"
import stage1_driver.cli_post_retire.{parse_build_args};

main() -> int {
  bad = match parse_build_args(["stage1", "build", "--target", "wasm32-wasi", "--standalone", "a.zed"]) {
    #usageErr(_) -> 1,
    _ -> 0,
  };
  good = match parse_build_args(["stage1", "build", "--target", "wasm", "--standalone", "a.zed"]) {
    #usageErr(_) -> 0,
    _ -> 1,
  };
  bad * 10 + good
}
"##;
    let entry = ws.write_entry("probe.zed", probe)?;
    let cfg = PackageConfig {
        syntax_mode: DotAssign,
        ..PackageConfig::default()
    };
    let loaded = load_workspace_from_file(&entry, &cfg)?;
    assert!(
        loaded.diagnostics.is_empty(),
        "{}",
        render_diagnostics(
            loaded.diagnostics.as_slice(),
            &loaded.sources,
            DiagFormat::Plain
        )
    );
    let linked = link_workspace_to_source(&loaded);
    let rep = verify_differential_with_mode(
        "r10_selfhost_backend_driver_4way",
        &linked,
        &OracleConfig::default(),
        DotAssign,
    )?;
    assert_eq!(rep.kernel_canonical, "int:11");
    assert_eq!(rep.jit_pre_pe_canonical, "int:11");
    assert_eq!(rep.jit_post_pe_canonical, "int:11");
    assert_eq!(rep.aot_canonical, "int:11");
    assert!(
        rep.aot_size_bytes < MAX_STANDALONE_AOT_BYTES,
        "stripped AOT ELF {} >= {MAX_STANDALONE_AOT_BYTES}",
        rep.aot_size_bytes
    );
    let unit =
        compile_source_with_mode("four_way_rc", &linked, CompileConfig::default(), DotAssign)?;
    let res = unit.residual().ok_or("missing residual")?;
    let jit = zed_codegen::JitModule::compile(
        &res.residual_module,
        &res.residual_rc_plan,
        zed_codegen::JitConfig {
            atoms: unit.atoms,
            opt_level: zed_codegen::OptLevel::Fast,
            ..zed_codegen::JitConfig::default()
        },
    )?;
    let main_sym = unit.interner.get("main").ok_or("missing main")?;
    let mut ctx = RtContext::new(DEFAULT_STACK_LIMIT);
    let out = jit.call_by_name_owned(main_sym, &mut ctx, &[])?;
    assert_eq!(out.as_int(), Some(11));
    assert_eq!(ctx.heap.live_objects(), 0, "live_objects must be 0");
    Ok(())
}

#[test]
fn pmu_scaling_1x_to_8x_with_negative_controls() -> TestRes {
    let ws = stage_zedc_with_stage1("pmu_cli_scaling")?;
    let probe = r##"
import stage1_driver.cli_post_retire.{parse_build_args};

work(n: int) -> int = loop i {
  initial .acc = 0;
  while i < n;
  r = match parse_build_args(["stage1", "build", "--target", "wasm32-wasi", "--standalone", "a.zed"]) {
    #usageErr(_) -> 1,
    _ -> 0,
  };
  acc' = acc + r;
}.acc;
main() -> int = 1;
"##;
    let sh = zedc_helpers::Oracle::compile_with_ws("pmu_cli_scaling", ws, probe, &["work"])?;
    let sym = sh.sym("work")?;
    let mut ctx = RtContext::new(DEFAULT_STACK_LIMIT);
    let reps = if cfg!(debug_assertions) { 3 } else { 5 };
    let rep = check_scaling(
        "cli_post_retire_parse_build_args_1x_8x",
        500,
        reps,
        |n| OwnedWord::int(n as i64),
        |arg| {
            let out = sh
                .call_sym_owned(sym, &mut ctx, &[arg])
                .expect("work failed");
            let v = out.as_int().expect("int return");
            black_box(v);
        },
    )?;
    assert_eq!(ctx.heap.live_objects(), 0);
    rep.assert_work(WorkExpectation::Linear { min_ratio: 4.0 })?;
    rep.assert_bytes(BytesExpectation::MustAllocate)?;
    assert!(
        rep.assert_work(WorkExpectation::Sublinear { max_ratio: 1.5 })
            .is_err(),
        "negative control must reject linear 8x work under Sublinear(1.5)"
    );
    assert!(
        rep.assert_bytes(BytesExpectation::ExpectZero).is_err(),
        "negative control must reject allocating workload under ExpectZero"
    );
    Ok(())
}
