//! End-to-end verification, 4-way differential parity, live x86-64 hardware execution, hermetic
//! cross-directory determinism, and fail-closed negative controls for the real Pure-Zed `stage1`
//! compiler driver (`zed/selfhost/stage1_driver/`, bridging `zed/selfhost/` -> `zed/backend/x64_full/`).

#![forbid(unsafe_code)]

use std::error::Error;
use std::fs;
use std::path::{Path, PathBuf};
use std::process::Command;
use std::sync::atomic::{AtomicU64, Ordering};

use zed_codegen::ffi_call::extract_elf_rpaths;
use zed_codegen::{
    COMPILER_SYMBOL_DENYLIST, LinkConfig, OptLevel, check_standalone_elf, link_executable,
};
use zed_driver::SyntaxMode::DotAssign;
use zed_driver::{
    BuildConfig, CompileConfig, DiagFormat, DocSiteConfig, MAX_STANDALONE_AOT_BYTES, OracleConfig,
    PackageConfig, RunConfig, compile_source_with_mode, compile_workspace_file, emit_aot_object,
    extract_doc_workspace, format_doc_issue, inspect_elf64, link_workspace_to_source,
    load_workspace_from_file, render_diagnostics, run_jit, verify_differential_with_mode,
    verify_doc_workspace,
};
use zed_intern::Interner;
use zed_rt::PortCaps;
use zed_span::FileId;
use zed_syntax::ast::Decl;
use zed_syntax::{
    check_modules_structurally_equal_with_mode, format_source_canonical_with_mode,
    parse_module_with_mode,
};

type TestRes = Result<(), Box<dyn Error>>;

static TMP_SEQ: AtomicU64 = AtomicU64::new(0);

struct TempDirGuard(PathBuf);

impl TempDirGuard {
    fn new(tag: &str) -> Result<Self, Box<dyn Error>> {
        let dir = std::env::temp_dir().join(format!(
            "s1_real_{tag}_{}_{}",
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

fn repo_root() -> PathBuf {
    PathBuf::from(env!("CARGO_MANIFEST_DIR")).join("../..")
}

fn stage1_driver_dir() -> PathBuf {
    repo_root().join("zed/selfhost/stage1_driver")
}

fn dot_pkg_config() -> PackageConfig {
    PackageConfig {
        syntax_mode: DotAssign,
        ..PackageConfig::default()
    }
}

fn sorted_zed_files(dir: &Path) -> Result<Vec<PathBuf>, Box<dyn Error>> {
    let mut out = Vec::new();
    for entry in fs::read_dir(dir)? {
        let p = entry?.path();
        if p.extension().is_some_and(|e| e == "zed") {
            out.push(p);
        }
    }
    out.sort();
    Ok(out)
}

fn copy_tree(src: &Path, dst: &Path) -> TestRes {
    fs::create_dir_all(dst)?;
    for entry in fs::read_dir(src)? {
        let path = entry?.path();
        let target = dst.join(path.file_name().ok_or("missing file name")?);
        if path.is_dir() {
            copy_tree(&path, &target)?;
        } else {
            fs::copy(&path, &target)?;
        }
    }
    Ok(())
}

/// Stages the combined pure-Zed workspace (`zed/selfhost/{span,intern,hash,ds,syntax,stage1_driver}`
/// + `zed/backend/x64_full/*.zed` + `stage1_driver/zed.manifest`) under a temporary package root.
fn stage_combined_workspace(tag: &str) -> Result<TempDirGuard, Box<dyn Error>> {
    let tmp = TempDirGuard::new(tag)?;
    let selfhost = repo_root().join("zed/selfhost");
    let x64_full = repo_root().join("zed/backend/x64_full");
    fs::copy(
        selfhost.join("stage1_driver/zed.manifest"),
        tmp.path().join("zed.manifest"),
    )?;
    for pkg in ["span", "intern", "hash", "ds", "syntax", "stage1_driver"] {
        copy_tree(&selfhost.join(pkg), &tmp.path().join(pkg))?;
    }
    let _ = fs::remove_file(tmp.path().join("stage1_driver/zed.manifest"));
    for file in sorted_zed_files(&x64_full)? {
        let name = file.file_name().ok_or("missing x64_full filename")?;
        fs::copy(&file, tmp.path().join(name))?;
    }
    Ok(tmp)
}

fn build_native_stage1_exe(ws_root: &Path, exe_path: &Path) -> Result<u64, Box<dyn Error>> {
    let entry = ws_root.join("stage1_driver/main.zed");
    let cw = compile_workspace_file(&entry, dot_pkg_config())?;
    assert!(
        !cw.has_errors() && cw.diagnostics.warning_count() == 0,
        "stage1 main.zed compile failed:\n{}",
        cw.render_diagnostics(DiagFormat::Plain)
    );
    let unit = cw.require_compiled()?;
    assert!(unit.metrics().max_check_executions <= 1);
    let mut bcfg = BuildConfig::new(exe_path);
    bcfg.strip = true;
    bcfg.emit_dwarf = false;
    bcfg.opt_level = OptLevel::Speed;
    bcfg.stack_limit = 4096;
    bcfg.port_caps = PortCaps::stdio()
        .allow_read("/")?
        .allow_read(".")?
        .allow_write("/")?
        .allow_write(".")?;
    let obj = emit_aot_object(unit, &bcfg)?;
    let mut lcfg = LinkConfig::new(exe_path);
    lcfg.strip = true;
    let linked = link_executable(&obj, &lcfg)?;
    let elf_bytes = fs::read(&linked.path)?;
    let summary = check_standalone_elf(&elf_bytes, COMPILER_SYMBOL_DENYLIST, None)?;
    assert_eq!(summary.debug_bytes, 0, "stripped stage1 has debug sections");
    let rpaths = extract_elf_rpaths(&elf_bytes)?;
    assert!(rpaths.is_empty(), "stage1 leaked host rpaths: {rpaths:?}");
    eprintln!(
        "[r8_stage1_real_compiler] built standalone native stage1 ELF: {} B (text={} B, 0 compiler syms, 0 RPATHs)",
        linked.size_bytes, summary.text_bytes
    );
    Ok(linked.size_bytes)
}

fn eval_host_zedc_i64(tag: &str, src: &str) -> Result<i64, Box<dyn Error>> {
    let unit = compile_source_with_mode(tag, src, CompileConfig::default(), DotAssign)?;
    assert!(
        !unit.has_errors(),
        "[{tag}] host zedc compile failed:\n{}",
        unit.render_diagnostics(DiagFormat::Plain)
    );
    let out = run_jit(&unit, &RunConfig::default(), None)?;
    assert_eq!(out.live_objects, 0, "[{tag}] host zedc JIT leaked heap");
    let raw = out
        .canonical
        .strip_prefix("int:")
        .ok_or_else(|| format!("[{tag}] expected int result, got `{}`", out.canonical))?;
    Ok(raw.parse::<i64>()?)
}

fn sha256_hex(path: &Path) -> Result<String, Box<dyn Error>> {
    let out = Command::new("/usr/bin/sha256sum").arg(path).output()?;
    assert!(
        out.status.success(),
        "sha256sum failed: {}",
        String::from_utf8_lossy(&out.stderr)
    );
    let line = String::from_utf8(out.stdout)?;
    let hex = line
        .split_whitespace()
        .next()
        .ok_or("empty sha256sum output")?;
    assert_eq!(hex.len(), 64, "unexpected sha256 digest `{hex}`");
    Ok(hex.to_owned())
}

fn audit_four_way_stripped_under_1mb(tag: &str, linked_src: &str, want: &str) -> TestRes {
    let rep = verify_differential_with_mode(tag, linked_src, &OracleConfig::default(), DotAssign)?;
    assert_eq!(rep.max_check_executions, 1, "[{tag}] duplicated check");
    assert_eq!(rep.kernel_canonical, rep.jit_pre_pe_canonical);
    assert_eq!(rep.jit_pre_pe_canonical, rep.jit_post_pe_canonical);
    assert_eq!(rep.jit_post_pe_canonical, rep.aot_canonical);
    if !want.is_empty() {
        assert_eq!(rep.aot_canonical, want, "[{tag}] unexpected parity value");
    }
    assert!(
        rep.aot_size_bytes < MAX_STANDALONE_AOT_BYTES,
        "[{tag}] stripped AOT ELF {} B >= 1 MB",
        rep.aot_size_bytes
    );
    eprintln!(
        "[r8_stage1_real_compiler] 4-way parity OK ({tag}): {} ({} B stripped ELF < 1 MB)",
        rep.aot_canonical, rep.aot_size_bytes
    );
    Ok(())
}

// --- 9 Real End-to-End `.zed` Programs Compiled by `stage1` & Executed Live on x86-64 Hardware ---

struct RealProgramCase {
    name: &'static str,
    source: &'static str,
    expected: i64,
    extra_c_checks: &'static str,
}

const REAL_PROGRAMS: &[RealProgramCase] = &[
    RealProgramCase {
        name: "01_arith_bitwise_const",
        source: r#"SCALE = 7;

compute(a: int, b: int) -> int {
  x = (a + b) * SCALE - (a div 2);
  y = bitXor(bitOr(a, b), bitAnd(a, 15));
  z = shl(1, 4) + shr(64, 2);
  flag = if (a > 0) && (b != 0) then 1 else 0;
  neg = -b + (if !false then 3 else 0);
  x + y + z + flag + neg
}

main() -> int = compute(19, 5);
"#,
        expected: 210,
        extra_c_checks: "extern int64_t compute(int64_t, int64_t); if (compute(19, 5) != 210) return 10;",
    },
    RealProgramCase {
        name: "02_recursive_fib",
        source: r#"fib(n: int) -> int = if n <= 1 then n else fib(n - 1) + fib(n - 2);

main() -> int = fib(20);
"#,
        expected: 6765,
        extra_c_checks: "extern int64_t fib(int64_t); if (fib(0) != 0 || fib(1) != 1 || fib(10) != 55) return 11;",
    },
    RealProgramCase {
        name: "03_while_loop_sum",
        source: r#"sum_to(n: int) -> int = loop {
  initial i = 1;
  initial acc = 0;
  while i <= n;
  acc' = acc + i;
  i' = i + 1;
  acc
};

sum_even_capped(n: int, cap: int) -> int {
  r = loop i {
    initial .acc = 0;
    while i <= n;
    if acc >= cap {
      break;
    };
    if i mod 2 == 0 {
      acc' = acc + i;
    };
  };
  r.acc
}

main() -> int = sum_to(100) + sum_even_capped(30, 50);
"#,
        expected: 5106,
        extra_c_checks: "extern int64_t sum_to(int64_t); if (sum_to(10) != 55 || sum_to(100) != 5050) return 12;",
    },
    RealProgramCase {
        name: "04_mutual_calls",
        source: r#"is_even(n: int) -> int = if n == 0 then 1 else is_odd(n - 1);

is_odd(n: int) -> int = if n == 0 then 0 else is_even(n - 1);

collatz(n: int) -> int = loop {
  initial x = n;
  initial steps = 0;
  while x > 1;
  if x mod 2 == 0 {
    x' = x div 2;
  } else {
    x' = x * 3 + 1;
  };
  steps' = steps + 1;
  steps
};

main() -> int = is_even(42) * 1000 + is_odd(43) * 100 + collatz(27);
"#,
        expected: 1211,
        extra_c_checks: "extern int64_t is_even(int64_t); extern int64_t is_odd(int64_t); if (is_even(100000) != 1 || is_odd(100001) != 1) return 13;",
    },
    RealProgramCase {
        name: "05_tail_countdown",
        source: r#"tail_sum(n: int, acc: int) -> int = if n <= 0 then acc else tail_sum(n - 1, acc + n);

main() -> int = tail_sum(200000, 0);
"#,
        expected: 20_000_100_000,
        extra_c_checks: "extern int64_t tail_sum(int64_t, int64_t); if (tail_sum(200000, 0) != 20000100000LL) return 14;",
    },
    RealProgramCase {
        name: "06_if_else_branching",
        source: r#"classify(x: int) -> int {
  if x < 0 {
    neg = -x;
    neg * 3
  } else if x == 0 {
    77
  } else if x > 10 {
    x + 100
  } else {
    x * 2
  }
}

main() -> int = classify(-5) + classify(0) + classify(6) + classify(25);
"#,
        expected: 229,
        extra_c_checks: "extern int64_t classify(int64_t); if (classify(-5) != 15 || classify(0) != 77 || classify(6) != 12 || classify(25) != 125) return 15;",
    },
    RealProgramCase {
        name: "07_cryptosafe_cmov_select",
        source: r#"@cryptosafe
ct_select(cond: int with taint(#secret), a: int with taint(#secret), b: int with taint(#secret)) -> int = if cond != 0 then a else b;

main() -> int = ct_select(1, 1337, 9999) + ct_select(0, 1337, 42);
"#,
        expected: 1379,
        extra_c_checks: "extern int64_t ct_select(int64_t, int64_t, int64_t); if (ct_select(1, 1337, 9999) != 1337 || ct_select(0, 1337, 9999) != 9999 || ct_select(-7, -55, 88) != -55) return 16;",
    },
    RealProgramCase {
        name: "08_structs_and_tuples",
        source: r#"struct Vec2 {
  x: int,
  y: int,
}

norm_sq_shifted(x: int, y: int) -> int {
  p = Vec2(x:, y:);
  q = p with { x = p.x + 1 };
  pair = (q.x * q.x, q.y * q.y);
  (dx, dy) = pair;
  dx + dy + pair[0]
}

main() -> int = norm_sq_shifted(3, 4);
"#,
        expected: 48,
        extra_c_checks: "extern int64_t norm_sq_shifted(int64_t, int64_t); if (norm_sq_shifted(3, 4) != 48) return 17;",
    },
    RealProgramCase {
        name: "09_multi_fn_pipeline",
        source: r#"BASE = 10;

sq(x: int) -> int = x * x;

step_mix(k: int, acc: int) -> int = if k mod 2 == 0 then acc + sq(k) else acc + k + BASE;

run_pipeline(n: int) -> int = loop {
  initial i = 1;
  initial acc = 0;
  while i <= n;
  acc' = step_mix(i, acc);
  i' = i + 1;
  acc
};

main() -> int = run_pipeline(12);
"#,
        expected: 460,
        extra_c_checks: "extern int64_t run_pipeline(int64_t); if (run_pipeline(12) != 460) return 18;",
    },
];

#[test]
fn stage1_driver_hygiene_canon_fmt_docs_and_four_way_parity() -> TestRes {
    let dir = stage1_driver_dir();
    let files = sorted_zed_files(&dir)?;
    assert!(
        files.len() >= 18,
        "expected modular stage1_driver tree, got {}",
        files.len()
    );
    for (idx, path) in files.iter().enumerate() {
        let src = fs::read_to_string(path)?;
        let rel = path.strip_prefix(repo_root())?;
        let loc = src.lines().count();
        assert!(loc <= 500, "{rel:?} has {loc} lines > 500");
        for (lno, line) in src.lines().enumerate() {
            assert!(
                line.chars().count() <= 110,
                "{rel:?}:{} exceeds 110 cols ({})",
                lno + 1,
                line.chars().count()
            );
            assert!(
                !line.contains("else _ ->")
                    && !(line.starts_with(' ') && line.trim_start().starts_with("local ")),
                "{rel:?}:{} violates DotAssign hygiene: {line}",
                lno + 1
            );
        }
        let fid = FileId(u32::try_from(idx)?);
        let mut int1 = Interner::new();
        let p1 = parse_module_with_mode(fid, &src, &mut int1, DotAssign);
        assert!(p1.errors.is_empty(), "{rel:?}: {:?}", p1.errors);
        for decl_id in &p1.top_decls {
            if matches!(p1.arena.decl(*decl_id), Some(Decl::Function { .. })) {
                let sp = p1.arena.decl_span(*decl_id).ok_or("missing span")?;
                let fn_lines = src[sp.start.as_usize()..sp.end.as_usize()].lines().count();
                assert!(
                    fn_lines <= 85,
                    "{rel:?} has overlong function ({fn_lines} lines)"
                );
            }
        }
        let fmt1 = format_source_canonical_with_mode(fid, &src, DotAssign)
            .map_err(|e| format!("{rel:?} fmt error: {e:?}"))?;
        let fmt2 = format_source_canonical_with_mode(fid, &fmt1.formatted, DotAssign)
            .map_err(|e| format!("{rel:?} fmt2 error: {e:?}"))?;
        assert_eq!(fmt1.formatted, fmt2.formatted, "{rel:?} fmt not idempotent");
        let mut int2 = Interner::new();
        let p2 =
            parse_module_with_mode(FileId(fid.0 + 1000), &fmt1.formatted, &mut int2, DotAssign);
        assert!(p2.errors.is_empty(), "{rel:?} reparse: {:?}", p2.errors);
        check_modules_structurally_equal_with_mode(
            &p1.arena,
            &int1,
            &p1.top_decls,
            &p2.arena,
            &int2,
            &p2.top_decls,
            DotAssign,
        )
        .map_err(|m| format!("{rel:?} AST drift after CanonFmt: {m:?}"))?;
        assert_eq!(
            src, fmt1.formatted,
            "{rel:?} drifts from CanonFmt(DotAssign)"
        );
    }

    // Strict doc verification (`zedc doc --test --document-private --strict-links --dot-assign`).
    let doc_cfg = DocSiteConfig {
        syntax_mode: DotAssign,
        document_private: true,
        strict_links: true,
    };
    let doc_ws = extract_doc_workspace(&dir, doc_cfg)?;
    let doc_rep = verify_doc_workspace(&doc_ws, DotAssign)?;
    assert!(
        doc_rep.errors.is_empty(),
        "doc verification errors:\n{}",
        doc_rep
            .errors
            .iter()
            .map(format_doc_issue)
            .collect::<Vec<_>>()
            .join("\n")
    );
    assert!(doc_rep.links_checked > 100);

    // Pure `stage1_driver` library cones 4-way differential parity (`< 1 MB` stripped AOT ELF each):
    // Cone A: `types` + `classify` + `ir_build` + `x64_full/{ir_validate,regalloc,elf64}`.
    let ws_tmp = stage_combined_workspace("four_way")?;
    let drv_a = ws_tmp.path().join("_s1_core_4way_a.zed");
    fs::write(
        &drv_a,
        r#"
import elf64.{Elf64Input, elf64_emit_object};
import ir.{IR_ADD, TY_I64};
import ir_validate.{ir_build_block_map, ir_validate};
import regalloc.{regalloc_fn};
import stage1_driver.classify.{bench_o1_classify_probe, classify_keyword_o1, lookup_ir_opcode_o1};
import stage1_driver.ir_build.{
  irb_const_i64, irb_emit, irb_emit_ret_checked, irb_finish, irb_new, irb_param,
};
import stage1_driver.types.{parse_int_lit};

main() -> int {
  k = parse_int_lit("0x2a") else #badInt -> -1;
  (b0, p0) = irb_param(irb_new(false), 0, 0);
  (b1, c0) = irb_const_i64(b0, k);
  (b2, s0) = irb_emit(b1, IR_ADD, TY_I64, p0, c0, 0, 0, 0);
  irf = irb_finish(irb_emit_ret_checked(b2, s0, []));
  elf_len = match ir_validate(irf) {
    #invalidIr -> -1,
    #cryptoViolation -> -2,
    _t -> match ir_build_block_map(irf) {
      #invalidIr -> -3,
      vblk -> {
        ra = regalloc_fn(irf, vblk, 5, 4, 13);
        stub = [72, 137, 248, 72, 131, 192, 42, 195];
        elf = elf64_emit_object(Elf64Input(
          code: stub, rodata: [], fn_offs: [0], fn_lens: [8], fn_names: ["zed_add42"],
          ext_names: [], ro_sym_names: [], ro_sym_offs: [], ro_sym_lens: [],
          reloc_offs: [], reloc_kinds: [], reloc_syms: [], reloc_addends: [],
        )) else #elfError -> [];
        if ((ra.callee_count * 8 + ra.sub_rsp) mod 16) == 0 then elf.len else -4
      },
    },
  };
  o1 = bench_o1_classify_probe(7) + classify_keyword_o1(5) + lookup_ir_opcode_o1(IR_ADD);
  elf_len * 10000 + o1
}
"#,
    )?;
    let loaded_a = load_workspace_from_file(&drv_a, &dot_pkg_config())?;
    assert!(
        !loaded_a.has_errors(),
        "four-way cone A load errors:\n{}",
        render_diagnostics(
            loaded_a.diagnostics.as_slice(),
            &loaded_a.sources,
            DiagFormat::Plain
        )
    );
    audit_four_way_stripped_under_1mb(
        "stage1_pure_ir_regalloc_elf64",
        &link_workspace_to_source(&loaded_a),
        "",
    )?;

    // Cone B: `check` + `types` + `ir_build` + `x64_full/ir_validate`.
    let drv_b = ws_tmp.path().join("_s1_core_4way_b.zed");
    fs::write(
        &drv_b,
        r#"
import intern.interner.{interner_intern, interner_new};
import ir.{IR_ADD, TY_I64};
import ir_validate.{ir_validate};
import span.types.{span_synthetic};
import syntax.ast.{arena_alloc_decl, arena_alloc_expr, arena_new};
import syntax.ast.decl_item.{DeclFunction};
import syntax.ast.expr.{ExprBinary};
import syntax.ast.expr_ops.{Param};
import stage1_driver.check.{build_module_env};
import stage1_driver.ir_build.{irb_const_i64, irb_emit, irb_emit_ret_checked, irb_finish, irb_new, irb_param};
import stage1_driver.lower_util.{bin_op_to_arith_ir, is_pure_ct_expr};
import stage1_driver.types.{empty_fn_sig};

main() -> int {
  sp = span_synthetic();
  (it1, s_fn) = interner_intern(interner_new(), "add_one");
  (it2, s_x) = interner_intern(it1, "x");
  (it3, s_one) = interner_intern(it2, "1");
  (a1, e_x) = arena_alloc_expr(arena_new(), #name(s_x), sp);
  (a2, e_1) = arena_alloc_expr(a1, #int(s_one), sp);
  (a3, e_add) = arena_alloc_expr(a2, #binary(ExprBinary(op: #add, lhs: e_x, rhs: e_1)), sp);
  fdecl = #function(DeclFunction(
    is_local: false, name: s_fn,
    params: [Param(name: s_x, ty: #none, default: #none, span: sp)],
    ret_ty: #none, body: e_add, tests: [],
  ));
  (a4, d0) = arena_alloc_decl(a3, fdecl, sp);
  pure_ok = if is_pure_ct_expr(a4, it3, e_add) then 1 else 0;
  match build_module_env(a4, it3, [d0]) {
    #err(_) -> -1,
    menv -> {
      sig = menv.fns[0] else #outOfBounds -> empty_fn_sig();
      (b0, p0) = irb_param(irb_new(false), 0, 0);
      (b1, c1) = irb_const_i64(b0, 1);
      (b2, s0) = irb_emit(b1, bin_op_to_arith_ir(#add), TY_I64, p0, c1, 0, 0, 0);
      irf = irb_finish(irb_emit_ret_checked(b2, s0, []));
      match ir_validate(irf) {
        #invalidIr -> -3,
        #cryptoViolation -> -4,
        _t -> sig.arity * 10000 + pure_ok * 1000 + irf.ops.len,
      }
    },
  }
}
"#,
    )?;
    let loaded_b = load_workspace_from_file(&drv_b, &dot_pkg_config())?;
    assert!(
        !loaded_b.has_errors(),
        "four-way cone B load errors:\n{}",
        render_diagnostics(
            loaded_b.diagnostics.as_slice(),
            &loaded_b.sources,
            DiagFormat::Plain
        )
    );
    audit_four_way_stripped_under_1mb(
        "stage1_pure_check_lower_util_ir_validate",
        &link_workspace_to_source(&loaded_b),
        "int:11004",
    )?;
    Ok(())
}

#[test]
fn stage1_native_elf_compiles_9_programs_executes_on_hardware_hermetic_and_fail_closed() -> TestRes
{
    let ws = stage_combined_workspace("hw_e2e")?;
    let bin_dir = TempDirGuard::new("bin")?;
    let stage1_exe = bin_dir.path().join("stage1");
    let exe_size = build_native_stage1_exe(ws.path(), &stage1_exe)?;
    assert!(exe_size > 100_000, "unexpected tiny stage1 size {exe_size}");

    // 1. Subcommand `version`.
    let ver = Command::new(&stage1_exe).arg("version").output()?;
    assert!(ver.status.success());
    assert!(String::from_utf8(ver.stdout)?.contains("zed-stage1 0.1.0"));

    // 2. Compile & execute all 9 real `.zed` programs on disk, comparing bit-identically against host zedc!
    let work = TempDirGuard::new("progs")?;
    for case in REAL_PROGRAMS {
        let host_val = eval_host_zedc_i64(case.name, case.source)?;
        assert_eq!(
            host_val, case.expected,
            "[{}] host zedc mismatch",
            case.name
        );

        let src_path = work.path().join(format!("{}.zed", case.name));
        let obj_path = work.path().join(format!("{}.o", case.name));
        fs::write(&src_path, case.source)?;

        // `stage1 check <prog.zed>`
        let chk = Command::new(&stage1_exe)
            .args(["check"])
            .arg(&src_path)
            .output()?;
        assert!(
            chk.status.success(),
            "[{}] stage1 check failed: {}",
            case.name,
            String::from_utf8_lossy(&chk.stderr)
        );
        assert!(String::from_utf8(chk.stdout)?.starts_with("ok: functions="));

        // `stage1 fmt <prog.zed>` produces valid re-parseable canonical Zed.
        let fmt_out = Command::new(&stage1_exe)
            .args(["fmt"])
            .arg(&src_path)
            .output()?;
        assert!(
            fmt_out.status.success(),
            "[{}] stage1 fmt failed: {}",
            case.name,
            String::from_utf8_lossy(&fmt_out.stderr)
        );
        let fmt_txt = String::from_utf8(fmt_out.stdout)?;
        let mut fi = Interner::new();
        let fp = parse_module_with_mode(FileId(0), &fmt_txt, &mut fi, DotAssign);
        assert!(
            fp.errors.is_empty(),
            "[{}] stage1 fmt output unparseable:\n{fmt_txt}",
            case.name
        );

        // `stage1 emit-obj <prog.zed> <prog.o>`
        let emit = Command::new(&stage1_exe)
            .args(["emit-obj"])
            .arg(&src_path)
            .arg(&obj_path)
            .output()?;
        assert!(
            emit.status.success(),
            "[{}] stage1 emit-obj failed: {}",
            case.name,
            String::from_utf8_lossy(&emit.stderr)
        );
        let obj_bytes = fs::read(&obj_path)?;
        assert!(obj_bytes.len() > 256 && &obj_bytes[0..4] == b"\x7fELF");
        assert_eq!((obj_bytes[4], obj_bytes[18]), (2, 62));
        let elf_info = inspect_elf64(&obj_bytes)?;
        assert!(
            elf_info.defined.iter().any(|s| s.name == "zed_main"),
            "[{}] missing zed_main in ELF symtab",
            case.name
        );

        // Disassembly invariants for tail recursion and `@cryptosafe` `cmovne`.
        if case.name == "05_tail_countdown" || case.name == "07_cryptosafe_cmov_select" {
            let dis = Command::new("/usr/bin/objdump")
                .args(["-d", "-M", "intel"])
                .arg(&obj_path)
                .output()?;
            assert!(dis.status.success());
            let asm = String::from_utf8(dis.stdout)?;
            if case.name == "05_tail_countdown" {
                let s = asm.find("<tail_sum>:").ok_or("missing <tail_sum>:")?;
                let e = asm[s..].find("<zed_main>:").unwrap_or(asm.len() - s);
                let fn_asm = &asm[s..s + e];
                assert!(
                    fn_asm.contains("\tjmp ") && !fn_asm.contains("\tcall "),
                    "tail_sum must use O(1) tail jmp, not call:\n{fn_asm}"
                );
            } else {
                let s = asm.find("<ct_select>:").ok_or("missing <ct_select>:")?;
                let e = asm[s..].find("<zed_main>:").unwrap_or(asm.len() - s);
                let fn_asm = &asm[s..s + e];
                assert!(
                    fn_asm.contains("cmovne") && fn_asm.contains("xor"),
                    "@cryptosafe ct_select missing cmovne/wipe:\n{fn_asm}"
                );
                for bad in [
                    "\tje ", "\tjne ", "\tjz ", "\tjnz ", "\tjl ", "\tjg ", "\tjle ", "\tjge ",
                    "\tidiv ", "\tdiv ",
                ] {
                    assert!(
                        !fn_asm.contains(bad),
                        "@cryptosafe ct_select emitted forbidden `{bad}`:\n{fn_asm}"
                    );
                }
            }
        }

        // Link `<prog.o>` with a tiny C harness and execute LIVE on host x86-64 hardware!
        let c_src = format!(
            "#include <stdint.h>\n#include <stdio.h>\nextern int64_t zed_main(void);\n\
             int main(void) {{\n  {}\n  int64_t r = zed_main();\n  printf(\"%lld\\n\", (long long)r);\n  return 0;\n}}\n",
            case.extra_c_checks
        );
        let c_path = work.path().join(format!("{}_harness.c", case.name));
        let native_exe = work.path().join(format!("{}_native", case.name));
        fs::write(&c_path, c_src)?;
        let cc = Command::new("/usr/bin/cc")
            .args(["-O2", "-no-pie"])
            .arg(&c_path)
            .arg(&obj_path)
            .args(["-o"])
            .arg(&native_exe)
            .output()?;
        assert!(
            cc.status.success(),
            "[{}] cc link failed: {}",
            case.name,
            String::from_utf8_lossy(&cc.stderr)
        );
        let hw = Command::new(&native_exe).output()?;
        assert!(
            hw.status.success(),
            "[{}] native hardware run failed: {:?}",
            case.name,
            hw.status
        );
        let got: i64 = String::from_utf8(hw.stdout)?.trim().parse()?;
        assert_eq!(
            got, host_val,
            "[{}] hardware result {got} != host zedc {host_val}",
            case.name
        );
        eprintln!(
            "[r8_stage1_real_compiler] LIVE HW PARITY OK `{}`: stage1_x64 == host_zedc == {got} ({} B .o)",
            case.name,
            obj_bytes.len()
        );
    }

    // 3. Hermetic cross-directory determinism (`PATH=/nonexistent`, two different temp dirs -> identical SHA-256).
    let dir_a = TempDirGuard::new("hermetic_alpha_dir")?;
    let dir_b = TempDirGuard::new("hermetic_beta_completely_different_path")?;
    let prog_src = REAL_PROGRAMS[8].source;
    let in_a = dir_a.path().join("prog.zed");
    let out_a = dir_a.path().join("out_a.o");
    let in_b = dir_b.path().join("prog.zed");
    let out_b = dir_b.path().join("out_b.o");
    fs::write(&in_a, prog_src)?;
    fs::write(&in_b, prog_src)?;
    for (dir, inp, outp) in [(dir_a.path(), &in_a, &out_a), (dir_b.path(), &in_b, &out_b)] {
        let r = Command::new(&stage1_exe)
            .current_dir(dir)
            .env_clear()
            .env("PATH", "/nonexistent")
            .args(["emit-obj"])
            .arg(inp)
            .arg(outp)
            .output()?;
        assert!(
            r.status.success(),
            "hermetic emit-obj failed: {}",
            String::from_utf8_lossy(&r.stderr)
        );
    }
    let bytes_a = fs::read(&out_a)?;
    let bytes_b = fs::read(&out_b)?;
    assert_eq!(bytes_a, bytes_b, "cross-directory ELF64 .o bytes diverged!");
    let sha_a = sha256_hex(&out_a)?;
    let sha_b = sha256_hex(&out_b)?;
    assert_eq!(sha_a, sha_b, "cross-directory SHA-256 diverged!");
    eprintln!(
        "[r8_stage1_real_compiler] hermetic determinism OK (`PATH=/nonexistent`): sha256={sha_a} ({} B)",
        bytes_a.len()
    );

    // 4. Fail-closed negative controls (non-zero exit, diagnostic on stderr, NO `.o` written!).
    let neg_cases = [
        (
            "neg_malformed_syntax",
            "broken(x: int -> int = x + ;\n",
            "parse error:",
        ),
        (
            "neg_crypto_ir_secret_branch",
            "helper(x: int) -> int = x + 1;\n@cryptosafe\nleaky(s: int with taint(#secret), a: int) -> int = if s > 0 { helper(a) } else { a };\nmain() -> int = leaky(1, 2);\n",
            "cryptosafe error:",
        ),
        (
            "neg_crypto_mop_verify_branch",
            "helper(x: int) -> int = x + 1;\n@cryptosafe\nleaky_mop(pub_flag: int, k: int with taint(#secret)) -> int = if pub_flag > 0 { helper(k) } else { k };\nmain() -> int = leaky_mop(1, 2);\n",
            "mop_verify rejected @cryptosafe CT violation",
        ),
        (
            "neg_crypto_secret_div",
            "@cryptosafe\nbad_div(a: int, b: int) -> int = a div b;\nmain() -> int = bad_div(10, 2);\n",
            "cryptosafe error:",
        ),
    ];
    for (tag, bad_src, want_err) in neg_cases {
        let in_p = work.path().join(format!("{tag}.zed"));
        let out_p = work.path().join(format!("{tag}.o"));
        fs::write(&in_p, bad_src)?;
        let res = Command::new(&stage1_exe)
            .args(["emit-obj"])
            .arg(&in_p)
            .arg(&out_p)
            .output()?;
        assert!(
            !res.status.success(),
            "[{tag}] expected non-zero exit for invalid input"
        );
        let stderr = String::from_utf8(res.stderr)?;
        assert!(
            stderr.contains(want_err),
            "[{tag}] stderr `{stderr}` missing `{want_err}`"
        );
        assert!(
            !out_p.exists(),
            "[{tag}] fail-closed violation: `{}` was written on error!",
            out_p.display()
        );
    }

    // Missing input file & bad CLI usage fail closed.
    let bad_usage = Command::new(&stage1_exe).args(["emit-obj"]).output()?;
    assert_eq!(bad_usage.status.code(), Some(2));
    let missing_in = Command::new(&stage1_exe)
        .args(["check"])
        .arg(work.path().join("does_not_exist.zed"))
        .output()?;
    assert_eq!(missing_in.status.code(), Some(1));
    Ok(())
}
