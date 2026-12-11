//! End-to-end verification, 4-way differential parity (`< 1 MB` stripped ELFs), live x86-64 hardware
//! execution (linked via BOTH GNU `ld` and `lld`), multi-module topological compilation, hermetic
//! cross-directory determinism (`PATH=/nonexistent`), and fail-closed negative controls for the upgraded
//! Pure-Zed `stage1` compiler driver (`zed/selfhost/stage1_driver/`, bridging `zed/selfhost/` ->
//! `zed/backend/x64_full/`).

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

fn stage1_driver_dir() -> PathBuf {
    PathBuf::from(env!("CARGO_MANIFEST_DIR")).join("../../zed/selfhost/stage1_driver")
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

fn stage_combined_workspace(tag: &str) -> Result<TempDirGuard, Box<dyn Error>> {
    let tmp = TempDirGuard::new(tag)?;
    let root = PathBuf::from(env!("CARGO_MANIFEST_DIR")).join("../..");
    let selfhost = root.join("zed/selfhost");
    fs::copy(
        selfhost.join("stage1_driver/zed.manifest"),
        tmp.path().join("zed.manifest"),
    )?;
    for pkg in ["span", "intern", "hash", "ds", "syntax", "stage1_driver"] {
        copy_tree(&selfhost.join(pkg), &tmp.path().join(pkg))?;
    }
    let _ = fs::remove_file(tmp.path().join("stage1_driver/zed.manifest"));
    for file in sorted_zed_files(&root.join("zed/backend/x64_full"))? {
        fs::copy(
            &file,
            tmp.path().join(file.file_name().ok_or("missing name")?),
        )?;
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
    assert!(summary.debug_bytes == 0 && extract_elf_rpaths(&elf_bytes)?.is_empty());
    eprintln!(
        "[r8_stage1_real_compiler] built standalone native stage1 ELF: {} B (text={} B, 0 compiler syms, 0 RPATHs)",
        linked.size_bytes, summary.text_bytes
    );
    Ok(linked.size_bytes)
}

fn run_jit_i64(tag: &str, unit: &zed_driver::CompiledUnit) -> Result<i64, Box<dyn Error>> {
    let out = run_jit(unit, &RunConfig::default(), None)?;
    assert_eq!(out.live_objects, 0, "[{tag}] host zedc JIT leaked heap");
    Ok(out
        .canonical
        .strip_prefix("int:")
        .ok_or_else(|| format!("[{tag}] expected int result, got `{}`", out.canonical))?
        .parse::<i64>()?)
}

fn eval_host_zedc_i64(tag: &str, src: &str) -> Result<i64, Box<dyn Error>> {
    let unit = compile_source_with_mode(tag, src, CompileConfig::default(), DotAssign)?;
    assert!(
        !unit.has_errors(),
        "[{tag}] compile failed:\n{}",
        unit.render_diagnostics(DiagFormat::Plain)
    );
    run_jit_i64(tag, &unit)
}

fn eval_host_zedc_workspace_i64(tag: &str, entry_file: &Path) -> Result<i64, Box<dyn Error>> {
    let cw = compile_workspace_file(entry_file, dot_pkg_config())?;
    assert!(
        !cw.has_errors(),
        "[{tag}] ws compile failed:\n{}",
        cw.render_diagnostics(DiagFormat::Plain)
    );
    run_jit_i64(tag, cw.require_compiled()?)
}

fn sha256_hex(path: &Path) -> Result<String, Box<dyn Error>> {
    let out = Command::new("/usr/bin/sha256sum").arg(path).output()?;
    assert!(out.status.success());
    let s = String::from_utf8(out.stdout)?;
    let hex = s.split_whitespace().next().ok_or("empty sha256sum")?;
    assert_eq!(hex.len(), 64);
    Ok(hex.to_owned())
}

fn audit_four_way_cone(ws_root: &Path, tag: &str, fname: &str, src: &str, want: &str) -> TestRes {
    let drv = ws_root.join(fname);
    fs::write(&drv, src)?;
    let loaded = load_workspace_from_file(&drv, &dot_pkg_config())?;
    assert!(
        !loaded.has_errors(),
        "[{tag}] load errors:\n{}",
        render_diagnostics(
            loaded.diagnostics.as_slice(),
            &loaded.sources,
            DiagFormat::Plain
        )
    );
    let rep = verify_differential_with_mode(
        tag,
        &link_workspace_to_source(&loaded),
        &OracleConfig::default(),
        DotAssign,
    )?;
    assert_eq!(rep.max_check_executions, 1, "[{tag}] duplicated check");
    assert_eq!(
        (
            &rep.kernel_canonical,
            &rep.jit_pre_pe_canonical,
            &rep.jit_post_pe_canonical
        ),
        (
            &rep.jit_pre_pe_canonical,
            &rep.jit_post_pe_canonical,
            &rep.aot_canonical
        )
    );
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

fn link_dual_and_run_hw(
    work: &Path,
    tag: &str,
    obj_path: &Path,
    extra_c_checks: &str,
    include_rt_shim: bool,
    want: i64,
) -> TestRes {
    let c_path = work.join(format!("{tag}_harness.c"));
    fs::write(
        &c_path,
        format!(
            "#include <stdint.h>\n#include <stdio.h>\nextern int64_t zed_main(void);\nint main(void) {{ {extra_c_checks} printf(\"%lld\\n\", (long long)zed_main()); return 0; }}\n"
        ),
    )?;
    let shim = stage1_driver_dir().join("rt_shim.c");
    for (ld_tag, ld_flag) in [("gnu_ld", "-fuse-ld=bfd"), ("lld", "-fuse-ld=lld")] {
        let exe = work.join(format!("{tag}_{ld_tag}"));
        let mut cmd = Command::new("/usr/bin/cc");
        cmd.args(["-O2", "-no-pie", "-fno-strict-aliasing", ld_flag])
            .arg(&c_path);
        if include_rt_shim {
            cmd.arg(&shim);
        }
        let cc = cmd.arg(obj_path).args(["-o"]).arg(&exe).output()?;
        assert!(
            cc.status.success(),
            "[{tag}/{ld_tag}] cc link failed: {}",
            String::from_utf8_lossy(&cc.stderr)
        );
        let hw = Command::new(&exe).output()?;
        assert!(hw.status.success(), "[{tag}/{ld_tag}] hw run failed");
        let got: i64 = String::from_utf8(hw.stdout)?.trim().parse()?;
        assert_eq!(got, want, "[{tag}/{ld_tag}] hw {got} != host {want}");
    }
    Ok(())
}

fn link_stage_cli_exe(work: &Path, tag: &str, obj_path: &Path, out_exe: &Path) -> TestRes {
    let entry_c = work.join("s1_cli_entry.c");
    if !entry_c.exists() {
        fs::write(
            &entry_c,
            "#include <stdint.h>\nextern void s1_init_argv(int argc, char **argv);\nextern int64_t zed_main(int64_t m);\nint main(int argc, char **argv) { s1_init_argv(argc, argv); return (int)zed_main(0); }\n",
        )?;
    }
    let cc = Command::new("/usr/bin/cc")
        .args([
            "-O2",
            "-no-pie",
            "-fno-strict-aliasing",
            "-Wl,--build-id=none",
        ])
        .arg(&entry_c)
        .arg(stage1_driver_dir().join("rt_shim.c"))
        .arg(obj_path)
        .args(["-o"])
        .arg(out_exe)
        .output()?;
    assert!(
        cc.status.success(),
        "[{tag}] cc link failed: {}",
        String::from_utf8_lossy(&cc.stderr)
    );
    Ok(())
}

/// `(name, source, expected, extra_c_checks, needs_rt_shim)`
const SINGLE_FILE_PROGRAMS: &[(&str, &str, i64, &str, bool)] = &[
    (
        "01_arith_bitwise_const",
        "SCALE = 7;\ncompute(a: int, b: int) -> int {\n  x = (a + b) * SCALE - (a div 2);\n  y = bitXor(bitOr(a, b), bitAnd(a, 15));\n  z = shl(1, 4) + shr(64, 2);\n  flag = if (a > 0) && (b != 0) then 1 else 0;\n  neg = -b + (if !false then 3 else 0);\n  x + y + z + flag + neg\n}\nmain() -> int = compute(19, 5);\n",
        210,
        "extern int64_t compute(int64_t, int64_t); if (compute(19, 5) != 210) return 10;",
        false,
    ),
    (
        "02_recursive_fib",
        "fib(n: int) -> int = if n <= 1 then n else fib(n - 1) + fib(n - 2);\nmain() -> int = fib(20);\n",
        6765,
        "extern int64_t fib(int64_t); if (fib(0) != 0 || fib(1) != 1 || fib(10) != 55) return 11;",
        false,
    ),
    (
        "03_while_loop_sum",
        "sum_to(n: int) -> int = loop {\n  initial i = 1;\n  initial acc = 0;\n  while i <= n;\n  acc' = acc + i;\n  i' = i + 1;\n  acc\n};\nsum_even_capped(n: int, cap: int) -> int {\n  r = loop i {\n    initial .acc = 0;\n    while i <= n;\n    if acc >= cap { break; };\n    if i mod 2 == 0 { acc' = acc + i; };\n  };\n  r.acc\n}\nmain() -> int = sum_to(100) + sum_even_capped(30, 50);\n",
        5106,
        "extern int64_t sum_to(int64_t); if (sum_to(10) != 55 || sum_to(100) != 5050) return 12;",
        false,
    ),
    (
        "04_mutual_calls",
        "is_even(n: int) -> int = if n == 0 then 1 else is_odd(n - 1);\nis_odd(n: int) -> int = if n == 0 then 0 else is_even(n - 1);\ncollatz(n: int) -> int = loop {\n  initial x = n;\n  initial steps = 0;\n  while x > 1;\n  if x mod 2 == 0 { x' = x div 2; } else { x' = x * 3 + 1; };\n  steps' = steps + 1;\n  steps\n};\nmain() -> int = is_even(42) * 1000 + is_odd(43) * 100 + collatz(27);\n",
        1211,
        "extern int64_t is_even(int64_t); extern int64_t is_odd(int64_t); if (is_even(100000) != 1 || is_odd(100001) != 1) return 13;",
        false,
    ),
    (
        "05_tail_countdown",
        "tail_sum(n: int, acc: int) -> int = if n <= 0 then acc else tail_sum(n - 1, acc + n);\nmain() -> int = tail_sum(200000, 0);\n",
        20_000_100_000,
        "extern int64_t tail_sum(int64_t, int64_t); if (tail_sum(200000, 0) != 20000100000LL) return 14;",
        false,
    ),
    (
        "06_if_else_branching",
        "classify(x: int) -> int {\n  if x < 0 { neg = -x; neg * 3 } else if x == 0 { 77 } else if x > 10 { x + 100 } else { x * 2 }\n}\nmain() -> int = classify(-5) + classify(0) + classify(6) + classify(25);\n",
        229,
        "extern int64_t classify(int64_t); if (classify(-5) != 15 || classify(0) != 77 || classify(6) != 12 || classify(25) != 125) return 15;",
        false,
    ),
    (
        "07_cryptosafe_cmov_select",
        "@cryptosafe\nct_select(cond: int with taint(#secret), a: int with taint(#secret), b: int with taint(#secret)) -> int = if cond != 0 then a else b;\nmain() -> int = ct_select(1, 1337, 9999) + ct_select(0, 1337, 42);\n",
        1379,
        "extern int64_t ct_select(int64_t, int64_t, int64_t); if (ct_select(1, 1337, 9999) != 1337 || ct_select(0, 1337, 9999) != 9999 || ct_select(-7, -55, 88) != -55) return 16;",
        false,
    ),
    (
        "08_structs_and_tuples",
        "struct Vec2 { x: int, y: int }\nnorm_sq_shifted(x: int, y: int) -> int {\n  p = Vec2(x:, y:);\n  q = p with { x = p.x + 1 };\n  pair = (q.x * q.x, q.y * q.y);\n  (dx, dy) = pair;\n  dx + dy + pair[0]\n}\nmain() -> int = norm_sq_shifted(3, 4);\n",
        48,
        "extern int64_t norm_sq_shifted(int64_t, int64_t); if (norm_sq_shifted(3, 4) != 48) return 17;",
        false,
    ),
    (
        "09_multi_fn_pipeline",
        "BASE = 10;\nsq(x: int) -> int = x * x;\nstep_mix(k: int, acc: int) -> int = if k mod 2 == 0 then acc + sq(k) else acc + k + BASE;\nrun_pipeline(n: int) -> int = loop {\n  initial i = 1;\n  initial acc = 0;\n  while i <= n;\n  acc' = step_mix(i, acc);\n  i' = i + 1;\n  acc\n};\nmain() -> int = run_pipeline(12);\n",
        460,
        "extern int64_t run_pipeline(int64_t); if (run_pipeline(12) != 460) return 18;",
        false,
    ),
    (
        "11_dot_assign_loops_and_ifs",
        "struct Pair { a: int, b: int }\nfib_pair(n: int) -> int = loop {\n  initial p: Pair = Pair(a: 1, b: 1);\n  initial i = 0;\n  while i < n;\n  p' = p with { a = p.b, b = p.a + p.b };\n  i' = i + 1;\n  p.a\n};\nstep_scan(n: int) -> int {\n  r = loop k {\n    initial .total = 0;\n    initial .hits = 0;\n    while k < n;\n    if k >= 12 { break; };\n    w = if k mod 3 == 0 then k * 2 else if k mod 2 == 0 then k + 1 else 0;\n    if w > 0 { total' = total + w; hits' = hits + 1; };\n  };\n  box_r = if r.hits > 5 { .lo = r.hits; .hi = r.total; } else { .lo = 0; .hi = r.total + 1; };\n  box_r.lo * 100 + box_r.hi\n}\nuntil_pow2(lim: int) -> int = loop {\n  initial v = 1;\n  v' = v * 2;\n  until v >= lim;\n  v\n};\nmain() -> int = fib_pair(10) + step_scan(20) + until_pow2(50);\n",
        981,
        "extern int64_t fib_pair(int64_t); extern int64_t until_pow2(int64_t); if (fib_pair(10) != 89 || until_pow2(50) != 128) return 21;",
        false,
    ),
    (
        "12_tagged_atoms_and_match",
        "type OptInt = #some(int) | #none;\ntype ResInt = #ok(int) | #err(int);\nsafe_div(a: int, b: int) -> ResInt = if b == 0 then #err(-1) else #ok(a div b);\nfind_pos(x: int) -> OptInt = if x > 0 then #some(x * 2) else #none;\nclassify_res(r: ResInt) -> int = match r { #ok(v) -> v + 100, #err(code) -> code * 7 };\nunwrap_opt(o: OptInt, dflt: int) -> int = match o { #some(v) -> v, #none -> dflt };\nguarded_match(n: int) -> int = match n { 0 -> 10, k where k < 0 -> -k, (1 | 2) -> 50, k -> k * 3 };\ndiv_else(a: int, b: int) -> int = a div b else #divByZero -> -99;\nmain() -> int {\n  a = classify_res(safe_div(84, 4));\n  b = classify_res(safe_div(84, 0));\n  c = unwrap_opt(find_pos(15), 9) + unwrap_opt(find_pos(-3), 9);\n  d = guarded_match(0) + guarded_match(-6) + guarded_match(2) + guarded_match(5);\n  e = div_else(35, 5) + div_else(35, 0);\n  a + b + c + d + e\n}\n",
        142,
        "extern int64_t guarded_match(int64_t); extern int64_t div_else(int64_t, int64_t); if (guarded_match(-9) != 9 || div_else(10, 0) != -99) return 22;",
        false,
    ),
    (
        "13_structs_records_arrays_pipeline",
        "struct Acc3 { sum: int, count: int, max_v: int }\nstep_acc(st: Acc3, v: int) -> Acc3 = st with {\n  sum = st.sum + v,\n  count = st.count + 1,\n  max_v = if v > st.max_v then v else st.max_v,\n};\nbuild_buf(n: int) -> [int] = loop i {\n  initial xs: [int] = [];\n  while i < n;\n  xs' = xs.push((i * 17 + 5) mod 256);\n  xs\n};\nfold_buf(buf: [int]) -> int {\n  st = loop i {\n    initial acc: Acc3 = Acc3(sum: 0, count: 0, max_v: -1);\n    initial oob_hits = 0;\n    while i < buf.len + 2;\n    v = buf[i] else #outOfBounds -> -1;\n    if v < 0 { oob_hits' = oob_hits + 1; } else { acc' = step_acc(acc, v); };\n    acc.sum + acc.count * 10 + acc.max_v + oob_hits * 100\n  };\n  neg_probe = buf[-1] else #outOfBounds -> 77;\n  st + neg_probe\n}\nmain() -> int {\n  base = [10, 20, 30];\n  ext = base.push(40);\n  rec0 = { lo: 3, hi: 9 };\n  rec1 = rec0 with { hi = rec0.hi + 3 };\n  buf = build_buf(6);\n  fold_buf(buf) + base.len * 1000 + ext.len * 100 + base[1] + rec1.lo + rec1.hi\n}\n",
        4147,
        "",
        true,
    ),
];

fn write_multimodule_program(dir: &Path) -> Result<PathBuf, Box<dyn Error>> {
    let files = [
        (
            "zed.manifest",
            "version = \"0.1.0\";\ncompiler = \"0.1.0\";\n",
        ),
        (
            "math_ops.zed",
            "FACTOR = 3;\nlocal hidden_bias(x: int) -> int = x + 1;\nscale_add(a: int, b: int) -> int = (a + b) * FACTOR + hidden_bias(a);\neuc_div_rem(a: int, b: int[1..]) -> int = (a div b) * 10 + (a mod b);\n",
        ),
        (
            "geom_ops.zed",
            "import math_ops.{FACTOR, scale_add};\nstruct Rect { w: int, h: int }\nrect_score(r: Rect) -> int = scale_add(r.w, r.h) + r.w * r.h * FACTOR;\ngrow_rect(r: Rect, dw: int) -> Rect = r with { w = r.w + dw };\n",
        ),
        (
            "main.zed",
            "import geom_ops.{Rect, grow_rect, rect_score};\nimport math_ops.{euc_div_rem, scale_add};\nlocal hidden_bias(x: int) -> int = x * 10;\nmain() -> int {\n  r0 = Rect(w: 4, h: 5);\n  r1 = grow_rect(r0, 2);\n  s = rect_score(r1);\n  d = euc_div_rem(-7, 3);\n  s + scale_add(2, 3) + d + hidden_bias(4)\n}\n",
        ),
    ];
    for (name, body) in files {
        fs::write(dir.join(name), body)?;
    }
    Ok(dir.join("main.zed"))
}

#[test]
fn stage1_driver_hygiene_canon_fmt_docs_and_four_way_parity() -> TestRes {
    let dir = stage1_driver_dir();
    let files = sorted_zed_files(&dir)?;
    assert!(files.len() >= 30);
    let root = PathBuf::from(env!("CARGO_MANIFEST_DIR")).join("../..");
    for (idx, path) in files.iter().enumerate() {
        let src = fs::read_to_string(path)?;
        let rel = path.strip_prefix(&root)?;
        assert!(src.lines().count() <= 500, "{rel:?} > 500 lines");
        for (lno, line) in src.lines().enumerate() {
            assert!(
                line.chars().count() <= 110,
                "{rel:?}:{} > 110 cols",
                lno + 1
            );
            assert!(
                !line.contains("else _ ->")
                    && !(line.starts_with(' ') && line.trim_start().starts_with("local ")),
                "{rel:?}:{} DotAssign hygiene: {line}",
                lno + 1
            );
        }
        let fid = FileId(u32::try_from(idx)?);
        let mut int1 = Interner::new();
        let p1 = parse_module_with_mode(fid, &src, &mut int1, DotAssign);
        assert!(p1.errors.is_empty(), "{rel:?}: {:?}", p1.errors);
        for decl_id in &p1.top_decls {
            if let Some(Decl::Function { name, .. }) = p1.arena.decl(*decl_id) {
                let sp = p1.arena.decl_span(*decl_id).ok_or("missing span")?;
                let n = src[sp.start.as_usize()..sp.end.as_usize()].lines().count();
                assert!(
                    n <= 80,
                    "{rel:?}::{} has {n} lines > 80",
                    int1.resolve(*name).unwrap_or("?")
                );
            }
        }
        let fmt1 = format_source_canonical_with_mode(fid, &src, DotAssign)
            .map_err(|e| format!("{rel:?} fmt: {e:?}"))?;
        let fmt2 = format_source_canonical_with_mode(fid, &fmt1.formatted, DotAssign)
            .map_err(|e| format!("{rel:?} fmt2: {e:?}"))?;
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
        .map_err(|m| format!("{rel:?} AST drift: {m:?}"))?;
        assert_eq!(
            src, fmt1.formatted,
            "{rel:?} drifts from CanonFmt(DotAssign)"
        );
    }
    let doc_ws = extract_doc_workspace(
        &dir,
        DocSiteConfig {
            syntax_mode: DotAssign,
            document_private: true,
            strict_links: true,
        },
    )?;
    let doc_rep = verify_doc_workspace(&doc_ws, DotAssign)?;
    assert!(
        doc_rep.errors.is_empty(),
        "doc errors:\n{}",
        doc_rep
            .errors
            .iter()
            .map(format_doc_issue)
            .collect::<Vec<_>>()
            .join("\n")
    );
    assert!(doc_rep.links_checked > 150);

    // 3 focused pure `stage1_driver` 4-way differential parity cones (`< 1 MB` stripped ELF each).
    let ws_tmp = stage_combined_workspace("four_way")?;
    audit_four_way_cone(
        ws_tmp.path(),
        "stage1_pure_ir_regalloc_elf64",
        "_s1_4way_a.zed",
        "import elf64.{Elf64Input, elf64_emit_object};\nimport ir.{IR_ADD, TY_I64};\nimport regalloc.{regalloc_fn};\nimport stage1_driver.classify.{bench_o1_classify_probe, classify_keyword_o1, lookup_ir_opcode_o1};\nimport stage1_driver.ir_build.{irb_const_i64, irb_emit, irb_emit_ret_checked, irb_finish, irb_new, irb_param};\nimport stage1_driver.types.{parse_int_lit};\nmain() -> int {\n  k = parse_int_lit(\"0x2a\") else #badInt -> -1;\n  (b0, p0) = irb_param(irb_new(false), 0, 0);\n  (b1, c0) = irb_const_i64(b0, k);\n  (b2, s0) = irb_emit(b1, IR_ADD, TY_I64, p0, c0, 0, 0, 0);\n  irf = irb_finish(irb_emit_ret_checked(b2, s0, []));\n  ra = regalloc_fn(irf, [0, 0, 0, 0], 5, 4, 13);\n  elf = elf64_emit_object(Elf64Input(code: [72, 137, 248, 72, 131, 192, 42, 195], rodata: [], fn_offs: [0], fn_lens: [8], fn_names: [\"zed_add42\"], ext_names: [], ro_sym_names: [], ro_sym_offs: [], ro_sym_lens: [], reloc_offs: [], reloc_kinds: [], reloc_syms: [], reloc_addends: [])) else #elfError -> [];\n  elf_len = if ((ra.callee_count * 8 + ra.sub_rsp) mod 16) == 0 then elf.len else -4;\n  elf_len * 10000 + bench_o1_classify_probe(7) + classify_keyword_o1(5) + lookup_ir_opcode_o1(IR_ADD)\n}\n",
        "",
    )?;
    audit_four_way_cone(
        ws_tmp.path(),
        "stage1_pure_check_const_eval",
        "_s1_4way_b.zed",
        "import intern.interner.{interner_intern, interner_new};\nimport span.types.{span_synthetic};\nimport syntax.ast.{arena_alloc_decl, arena_alloc_expr, arena_new};\nimport syntax.ast.decl_item.{DeclFunction};\nimport syntax.ast.expr.{ExprBinary};\nimport syntax.ast.expr_ops.{Param};\nimport stage1_driver.check.{build_module_env};\nimport stage1_driver.const_eval.{eval_const_expr};\nimport stage1_driver.types.{empty_fn_sig};\nmain() -> int {\n  sp = span_synthetic();\n  (it1, s_fn) = interner_intern(interner_new(), \"add_one\");\n  (it2, s_x) = interner_intern(it1, \"x\");\n  (it3, s_one) = interner_intern(it2, \"1\");\n  (it4, s_six) = interner_intern(it3, \"6\");\n  (a1, e_x) = arena_alloc_expr(arena_new(), #name(s_x), sp);\n  (a2, e_1) = arena_alloc_expr(a1, #int(s_one), sp);\n  (a3, e_6) = arena_alloc_expr(a2, #int(s_six), sp);\n  (a4, e_add) = arena_alloc_expr(a3, #binary(ExprBinary(op: #add, lhs: e_x, rhs: e_1)), sp);\n  (a5, e_c) = arena_alloc_expr(a4, #binary(ExprBinary(op: #mul, lhs: e_6, rhs: e_1)), sp);\n  (a6, d0) = arena_alloc_decl(a5, #function(DeclFunction(is_local: false, name: s_fn, params: [Param(name: s_x, ty: #none, default: #none, span: sp)], ret_ty: #none, body: e_add, tests: [])), sp);\n  cv = match eval_const_expr(a6, it4, Map(), e_c) { #err(_) -> -1, v -> v };\n  match build_module_env(a6, it4, [d0]) {\n    #err(_) -> -2,\n    menv -> (menv.fns[0] else #outOfBounds -> empty_fn_sig()).arity * 10000 + cv,\n  }\n}\n",
        "int:10006",
    )?;
    audit_four_way_cone(
        ws_tmp.path(),
        "stage1_pure_mod_topo_s1_types_lower_util_ir_validate",
        "_s1_4way_c.zed",
        "import intern.interner.{interner_intern, interner_new};\nimport ir.{IR_ADD, TY_I64};\nimport ir_validate.{ir_validate};\nimport span.types.{span_synthetic};\nimport syntax.ast.{arena_alloc_expr, arena_new};\nimport syntax.ast.expr.{ExprBinary};\nimport stage1_driver.ir_build.{irb_const_i64, irb_emit, irb_emit_ret_checked, irb_finish, irb_new, irb_param};\nimport stage1_driver.lower_util.{bin_op_to_arith_ir, is_pure_ct_expr};\nimport stage1_driver.mod_topo.{ImportSpec, kahn_topo_sort, split_path_dir_stem};\nimport stage1_driver.s1_types.{atom_tag_id, s1_assignable, s1_union_merge};\nimport stage1_driver.types.{parse_int_lit_signed};\nmain() -> int {\n  sp = span_synthetic();\n  (it1, s_x) = interner_intern(interner_new(), \"x\");\n  (it2, s_1) = interner_intern(it1, \"1\");\n  (a1, ex) = arena_alloc_expr(arena_new(), #name(s_x), sp);\n  (a2, e1) = arena_alloc_expr(a1, #int(s_1), sp);\n  (a3, ea) = arena_alloc_expr(a2, #binary(ExprBinary(op: #add, lhs: ex, rhs: e1)), sp);\n  ct_ok = if is_pure_ct_expr(a3, it2, ea) && bin_op_to_arith_ir(#add) == IR_ADD then 1 else 0;\n  (b0, p0) = irb_param(irb_new(false), 0, 0);\n  (b1, c1) = irb_const_i64(b0, 1);\n  (b2, s0) = irb_emit(b1, IR_ADD, TY_I64, p0, c1, 0, 0, 0);\n  irf = irb_finish(irb_emit_ret_checked(b2, s0, []));\n  ir_ok = match ir_validate(irf) { #invalidIr -> 0, #cryptoViolation -> 0, _t -> 1 };\n  imps = [[ImportSpec(mod_name: \"b\", rel_path: \"b.zed\", is_selective: true, names: [\"f\"])], [ImportSpec(mod_name: \"a\", rel_path: \"a.zed\", is_selective: true, names: [\"g\"])], []];\n  topo_ok = match kahn_topo_sort([\"main\", \"b\", \"a\"], Map().set(\"main\", 0).set(\"b\", 1).set(\"a\", 2), imps) { #err(_) -> 0, ord -> if (ord[0] else #outOfBounds -> -1) == 2 && (ord[2] else #outOfBounds -> -1) == 0 then 1 else 0 };\n  cyc_imps = [[ImportSpec(mod_name: \"b\", rel_path: \"b.zed\", is_selective: true, names: [\"f\"])], [ImportSpec(mod_name: \"main\", rel_path: \"main.zed\", is_selective: true, names: [\"m\"])]];\n  cyc_ok = match kahn_topo_sort([\"main\", \"b\"], Map().set(\"main\", 0).set(\"b\", 1), cyc_imps) { #err(d) -> match d.kind { #importCycle -> 1, _ -> 0 }, _ -> 0 };\n  u_ty = s1_union_merge(#atomVal(\"some\", #int), #atom(\"none\"));\n  sub_ok = if s1_assignable(#atom(\"none\"), u_ty) && !s1_assignable(#bool, #int) then 1 else 0;\n  tag_ok = if atom_tag_id(\"ok\") > 0 && atom_tag_id(\"ok\") != atom_tag_id(\"err\") then 1 else 0;\n  ovf_ok = match parse_int_lit_signed(\"9223372036854775808\", false) { #badInt -> 1, _ -> 0 };\n  min_ok = match parse_int_lit_signed(\"9223372036854775808\", true) { #badInt -> 0, v -> if v < 0 then 1 else 0 };\n  (_dir, stem) = split_path_dir_stem(\"/tmp/pkg/main.zed\");\n  ir_ok * 100000000 + ct_ok * 10000000 + topo_ok * 1000000 + cyc_ok * 100000 + sub_ok * 10000 + tag_ok * 1000 + ovf_ok * 100 + min_ok * 10 + (if stem == \"main\" then 1 else 0)\n}\n",
        "int:111111111",
    )?;
    Ok(())
}

fn verify_disasm_invariants(case_name: &str, obj_path: &Path) -> TestRes {
    let (sym, is_tail) = match case_name {
        "05_tail_countdown" => ("<tail_sum>:", true),
        "07_cryptosafe_cmov_select" => ("<ct_select>:", false),
        _ => return Ok(()),
    };
    let dis = Command::new("/usr/bin/objdump")
        .args(["-d", "-M", "intel"])
        .arg(obj_path)
        .output()?;
    assert!(dis.status.success());
    let asm = String::from_utf8(dis.stdout)?;
    let s = asm.find(sym).ok_or_else(|| format!("missing {sym}"))?;
    let fn_asm = &asm[s..s + asm[s..].find("<zed_main>:").unwrap_or(asm.len() - s)];
    if is_tail {
        assert!(fn_asm.contains("\tjmp ") && !fn_asm.contains("\tcall "));
    } else {
        assert!(fn_asm.contains("cmovne") && fn_asm.contains("xor"));
        for bad in [
            "\tje ", "\tjne ", "\tjz ", "\tjnz ", "\tjl ", "\tjg ", "\tjle ", "\tjge ", "\tidiv ",
            "\tdiv ",
        ] {
            assert!(!fn_asm.contains(bad), "forbidden `{bad}` in ct_select");
        }
    }
    Ok(())
}

fn assert_neg_emit(exe: &Path, tag: &str, in_p: &Path, out_p: &Path, want: &str) -> TestRes {
    let res = Command::new(exe)
        .arg("emit-obj")
        .arg(in_p)
        .arg(out_p)
        .output()?;
    assert!(!res.status.success(), "[{tag}] expected non-zero exit");
    let stderr = String::from_utf8(res.stderr)?;
    assert!(stderr.contains(want), "[{tag}] `{stderr}` missing `{want}`");
    assert!(!out_p.exists(), "[{tag}] `.o` written on error");
    Ok(())
}

fn run_mm_neg(exe: &Path, tag: &str, files: &[(&str, &str)], entry: &str, want: &str) -> TestRes {
    let sub = TempDirGuard::new(tag)?;
    for &(fname, body) in files {
        fs::write(sub.path().join(fname), body)?;
    }
    assert_neg_emit(
        exe,
        tag,
        &sub.path().join(entry),
        &sub.path().join("out.o"),
        want,
    )
}

fn verify_cli_check_and_fmt(exe: &Path, src_path: &Path, tag: &str) -> TestRes {
    let chk = Command::new(exe)
        .env_clear()
        .env("PATH", "/nonexistent")
        .args(["check"])
        .arg(src_path)
        .output()?;
    assert!(
        chk.status.success(),
        "[{tag}] check failed: {}",
        String::from_utf8_lossy(&chk.stderr)
    );
    assert!(String::from_utf8(chk.stdout)?.starts_with("ok: functions="));
    let fmt_out = Command::new(exe)
        .env_clear()
        .env("PATH", "/nonexistent")
        .args(["fmt"])
        .arg(src_path)
        .output()?;
    assert!(fmt_out.status.success());
    let fmt_txt = String::from_utf8(fmt_out.stdout)?;
    let mut fi = Interner::new();
    assert!(
        parse_module_with_mode(FileId(0), &fmt_txt, &mut fi, DotAssign)
            .errors
            .is_empty(),
        "[{tag}] fmt output unparseable:\n{fmt_txt}"
    );
    Ok(())
}

fn verify_fail_closed_negatives(stage1_exe: &Path, work: &Path) -> TestRes {
    let neg_single: &[(&str, &str, &str)] = &[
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
        (
            "neg_unknown_identifier",
            "main() -> int = mystery_var + 1;\n",
            "unresolved identifier",
        ),
        (
            "neg_type_mismatch_ret",
            "main() -> int = true;\n",
            "type mismatch",
        ),
        (
            "neg_type_mismatch_arg",
            "inc(x: int) -> int = x + 1;\nmain() -> int = inc(false);\n",
            "type mismatch",
        ),
        (
            "neg_type_mismatch_cond",
            "main() -> int = if 42 then 1 else 2;\n",
            "type mismatch",
        ),
        (
            "neg_div_by_zero_const",
            "main() -> int = 10 div 0;\n",
            "division by zero",
        ),
        (
            "neg_div_by_zero_const_binding",
            "Z = 0;\nmain() -> int = 10 div Z;\n",
            "division by zero",
        ),
        (
            "neg_non_exhaustive_match",
            "type Opt = #some(int) | #none;\nf(o: Opt) -> int = match o { #some(v) -> v };\nmain() -> int = f(#none);\n",
            "non-exhaustive",
        ),
        (
            "neg_dup_next_state",
            "f(n: int) -> int = loop {\n  initial x = 0;\n  while x < n;\n  x' = x + 1;\n  x' = x + 2;\n  x\n};\nmain() -> int = f(5);\n",
            "duplicate next-state",
        ),
        (
            "neg_unknown_with_field",
            "struct S { a: int }\nmain() -> int { s = S(a: 1); q = s with { z = 2 }; q.a }\n",
            "unknown field",
        ),
        (
            "neg_mixed_if_then_block",
            "main() -> int = if true then 1 else { 2 };\n",
            "parse error:",
        ),
    ];
    for &(tag, bad_src, want_err) in neg_single {
        let in_p = work.join(format!("{tag}.zed"));
        fs::write(&in_p, bad_src)?;
        assert_neg_emit(
            stage1_exe,
            tag,
            &in_p,
            &work.join(format!("{tag}.o")),
            want_err,
        )?;
    }
    run_mm_neg(
        stage1_exe,
        "neg_import_cycle",
        &[
            (
                "a.zed",
                "import b.{fb};\nfa(x: int) -> int = fb(x) + 1;\nmain() -> int = fa(1);\n",
            ),
            ("b.zed", "import a.{fa};\nfb(x: int) -> int = fa(x) + 1;\n"),
        ],
        "a.zed",
        "#importCycle",
    )?;
    run_mm_neg(
        stage1_exe,
        "neg_import_self_cycle",
        &[(
            "self_c.zed",
            "import self_c.{f};\nf(x: int) -> int = x;\nmain() -> int = f(1);\n",
        )],
        "self_c.zed",
        "#importCycle",
    )?;
    run_mm_neg(
        stage1_exe,
        "neg_import_unknown_sym",
        &[
            ("helper.zed", "pub_fn(x: int) -> int = x + 1;\n"),
            (
                "entry.zed",
                "import helper.{does_not_exist};\nmain() -> int = does_not_exist(1);\n",
            ),
        ],
        "entry.zed",
        "unknown imported symbol",
    )?;
    run_mm_neg(
        stage1_exe,
        "neg_import_local_sym",
        &[
            (
                "helper.zed",
                "local secret_fn(x: int) -> int = x + 1;\npub_fn(x: int) -> int = secret_fn(x);\n",
            ),
            (
                "entry.zed",
                "import helper.{secret_fn};\nmain() -> int = secret_fn(1);\n",
            ),
        ],
        "entry.zed",
        "cannot import local symbol",
    )?;

    // Live runtime division-by-zero hardware trap guard (`ud2` on `b == 0`).
    let (div_src, div_obj) = (work.join("rt_div_guard.zed"), work.join("rt_div_guard.o"));
    fs::write(
        &div_src,
        "div_rt(a: int, b: int) -> int = a div b;\nmain() -> int = div_rt(10, 2);\n",
    )?;
    run_hermetic_emit("rt_div_guard", stage1_exe, work, &div_src, &div_obj)?;
    let dis = Command::new("/usr/bin/objdump")
        .args(["-d", "-M", "intel"])
        .arg(&div_obj)
        .output()?;
    assert!(String::from_utf8(dis.stdout)?.contains("ud2"));
    let (trap_c, trap_exe) = (work.join("rt_div_trap.c"), work.join("rt_div_trap"));
    fs::write(
        &trap_c,
        "#include <stdint.h>\nextern int64_t div_rt(int64_t, int64_t);\nint main(void) { return (int)div_rt(10, 0); }\n",
    )?;
    let cc = Command::new("/usr/bin/cc")
        .args(["-O2", "-no-pie"])
        .arg(&trap_c)
        .arg(&div_obj)
        .args(["-o"])
        .arg(&trap_exe)
        .output()?;
    assert!(cc.status.success() && !Command::new(&trap_exe).output()?.status.success());
    Ok(())
}

#[test]
fn stage1_native_elf_compiles_13_programs_executes_on_hardware_hermetic_and_fail_closed() -> TestRes
{
    let ws = stage_combined_workspace("hw_e2e")?;
    let bin_dir = TempDirGuard::new("bin")?;
    let stage1_exe = bin_dir.path().join("stage1");
    assert!(build_native_stage1_exe(ws.path(), &stage1_exe)? > 100_000);
    let ver = Command::new(&stage1_exe).arg("version").output()?;
    assert!(ver.status.success() && String::from_utf8(ver.stdout)?.contains("zed-stage1 0.1.0"));

    // All 12 single-file programs (`01`..`09`, `11`..`13`) linked via BOTH GNU `ld` and `lld`.
    let work = TempDirGuard::new("progs")?;
    for &(name, source, expected, extra_c, needs_rt) in SINGLE_FILE_PROGRAMS {
        let host_val = eval_host_zedc_i64(name, source)?;
        assert_eq!(host_val, expected, "[{name}] host zedc mismatch");
        let (src_path, obj_path) = (
            work.path().join(format!("{name}.zed")),
            work.path().join(format!("{name}.o")),
        );
        fs::write(&src_path, source)?;
        verify_cli_check_and_fmt(&stage1_exe, &src_path, name)?;
        run_hermetic_emit(name, &stage1_exe, work.path(), &src_path, &obj_path)?;
        let ob = fs::read(&obj_path)?;
        assert!(ob.len() > 256 && &ob[..4] == b"\x7fELF" && (ob[4], ob[18]) == (2, 62));
        let elf_info = inspect_elf64(&ob)?;
        assert!(elf_info.defined.iter().any(|s| s.name == "zed_main"));
        assert!(needs_rt || elf_info.undefined.is_empty());
        verify_disasm_invariants(name, &obj_path)?;
        link_dual_and_run_hw(work.path(), name, &obj_path, extra_c, needs_rt, host_val)?;
        eprintln!(
            "[r8_stage1_real_compiler] LIVE HW PARITY OK (ld+lld) `{name}`: stage1_x64 == host_zedc == {host_val} ({} B .o)",
            ob.len()
        );
    }

    // Program `10_multimodule_imports`: 3 sibling `.zed` files, hermetic `PATH=/nonexistent` SHA-256.
    let mm_dir_a = TempDirGuard::new("mm_alpha_dir")?;
    let mm_dir_b = TempDirGuard::new("mm_beta_different_path")?;
    let mm_entry_a = write_multimodule_program(mm_dir_a.path())?;
    let mm_entry_b = write_multimodule_program(mm_dir_b.path())?;
    let mm_host = eval_host_zedc_workspace_i64("10_multimodule_imports", &mm_entry_a)?;
    assert_eq!(mm_host, 160);
    verify_cli_check_and_fmt(&stage1_exe, &mm_entry_a, "10_multimodule_imports")?;
    let (mm_obj_a, mm_obj_b) = (
        mm_dir_a.path().join("mm_a.o"),
        mm_dir_b.path().join("mm_b.o"),
    );
    run_hermetic_emit("mm_a", &stage1_exe, mm_dir_a.path(), &mm_entry_a, &mm_obj_a)?;
    run_hermetic_emit("mm_b", &stage1_exe, mm_dir_b.path(), &mm_entry_b, &mm_obj_b)?;
    let mm_bytes_a = fs::read(&mm_obj_a)?;
    assert_eq!(mm_bytes_a, fs::read(&mm_obj_b)?);
    let mm_sha = sha256_hex(&mm_obj_a)?;
    assert_eq!(mm_sha, sha256_hex(&mm_obj_b)?);
    link_dual_and_run_hw(
        work.path(),
        "10_multimodule_imports",
        &mm_obj_a,
        "",
        false,
        mm_host,
    )?;
    eprintln!(
        "[r8_stage1_real_compiler] LIVE HW PARITY + HERMETIC OK (ld+lld, PATH=/nonexistent) `10_multimodule_imports`: stage1_x64 == host_zedc == {mm_host} (sha256={mm_sha}, {} B .o)",
        mm_bytes_a.len()
    );
    verify_fail_closed_negatives(&stage1_exe, work.path())?;
    let c1 = Command::new(&stage1_exe)
        .arg("emit-obj")
        .output()?
        .status
        .code();
    let c2 = Command::new(&stage1_exe)
        .arg("check")
        .arg(work.path().join("no.zed"))
        .output()?
        .status
        .code();
    assert_eq!((c1, c2), (Some(2), Some(1)));
    Ok(())
}

fn run_hermetic_emit(tag: &str, exe: &Path, cwd: &Path, entry: &Path, out_obj: &Path) -> TestRes {
    let r = Command::new(exe)
        .current_dir(cwd)
        .env_clear()
        .env("PATH", "/nonexistent")
        .arg("emit-obj")
        .arg(entry)
        .arg(out_obj)
        .output()?;
    assert!(
        r.status.success(),
        "[{tag}] emit-obj failed ({:?}):\n{}\n{}",
        r.status,
        String::from_utf8_lossy(&r.stdout),
        String::from_utf8_lossy(&r.stderr)
    );
    Ok(())
}

type StageArtifact = (PathBuf, PathBuf, String, String, usize, f64);

fn self_compile_stage(
    tag: &str,
    exe: &Path,
    ws: &Path,
    bins: &Path,
    name: &str,
) -> Result<StageArtifact, Box<dyn Error>> {
    let t0 = std::time::Instant::now();
    let obj = bins.join(format!("{name}.o"));
    run_hermetic_emit(tag, exe, ws, &ws.join("stage1_driver/main.zed"), &obj)?;
    let sec = t0.elapsed().as_secs_f64();
    let info = inspect_elf64(&fs::read(&obj)?)?;
    assert!(info.defined.iter().any(|s| s.name == "zed_main"));
    let out_exe = bins.join(name);
    link_stage_cli_exe(bins, name, &obj, &out_exe)?;
    let (osha, esha) = (sha256_hex(&obj)?, sha256_hex(&out_exe)?);
    Ok((obj, out_exe, osha, esha, info.defined.len(), sec))
}

fn emit_3stage_bit_exact(
    stages: &[(&str, &Path); 3],
    cwd: &Path,
    tag: &str,
    entry: &Path,
) -> Result<(PathBuf, String), Box<dyn Error>> {
    let mut shas = Vec::with_capacity(3);
    let mut last_o = PathBuf::new();
    for &(st, exe) in stages {
        let out_o = cwd.join(format!("{tag}_{st}.o"));
        run_hermetic_emit(&format!("{st}/{tag}"), exe, cwd, entry, &out_o)?;
        shas.push(sha256_hex(&out_o)?);
        last_o = out_o;
    }
    assert_eq!(shas[0], shas[1], "[{tag}] stage1(P) != stage2(P)");
    assert_eq!(shas[1], shas[2], "[{tag}] stage2(P) != stage3(P)");
    Ok((last_o, shas[2].clone()))
}

#[test]
fn stage1_compiles_stage2_and_stage3_bit_identical_fixpoint_on_live_hardware() -> TestRes {
    let t_start = std::time::Instant::now();
    let ws_a = stage_combined_workspace("selfcompile_ws_alpha")?;
    let ws_b = stage_combined_workspace("selfcompile_ws_beta_other_dir")?;
    let bin_dir = TempDirGuard::new("selfcompile_bins")?;

    // 1. Host Rust `zedc` builds standalone native Linux x86-64 `stage1`.
    let stage1_exe = bin_dir.path().join("stage1");
    assert!(build_native_stage1_exe(ws_a.path(), &stage1_exe)? > 100_000);

    // 2. `stage1` compiles its own full pure-Zed compiler tree -> `stage2.o` -> `stage2`.
    let (s2_obj, s2_exe, s2_osha, s2_esha, s2_fns, s2_sec) =
        self_compile_stage("s1->s2", &stage1_exe, ws_a.path(), bin_dir.path(), "stage2")?;
    eprintln!(
        "[r8_stage1_real_compiler] STAGE1 -> STAGE2 OK in {s2_sec:.2}s: stage2.o={} B (sha256={s2_osha}), stage2={} B (sha256={s2_esha}), defined_fns={s2_fns}",
        fs::metadata(&s2_obj)?.len(),
        fs::metadata(&s2_exe)?.len()
    );
    let s2_ver = Command::new(&s2_exe)
        .env_clear()
        .env("PATH", "/nonexistent")
        .arg("version")
        .output()?;
    assert!(s2_ver.status.success() && String::from_utf8(s2_ver.stdout)?.contains("zed-stage1"));

    // 3. `stage2` compiles the exact same tree (different dir) -> `stage3.o` -> `stage3`.
    let (s3_obj, s3_exe, s3_osha, s3_esha, _, s3_sec) =
        self_compile_stage("s2->s3", &s2_exe, ws_b.path(), bin_dir.path(), "stage3")?;
    eprintln!(
        "[r8_stage1_real_compiler] STAGE2 -> STAGE3 OK in {s3_sec:.2}s: stage3.o={} B (sha256={s3_osha}), stage3={} B (sha256={s3_esha})",
        fs::metadata(&s3_obj)?.len(),
        fs::metadata(&s3_exe)?.len()
    );

    // 4. PROVE EXACT BIT-FOR-BIT SELF-COMPILATION FIXPOINT (`stage2.o == stage3.o` AND `stage2 == stage3`).
    assert_eq!((&s2_osha, &s2_esha), (&s3_osha, &s3_esha));
    assert_eq!(fs::read(&s2_obj)?, fs::read(&s3_obj)?);
    assert_eq!(fs::read(&s2_exe)?, fs::read(&s3_exe)?);
    eprintln!(
        "[r8_stage1_real_compiler] BIT-IDENTICAL FIXPOINT PROVED: sha256(stage2.o)==sha256(stage3.o)=={s2_osha} AND sha256(stage2)==sha256(stage3)=={s2_esha}"
    );

    // 5. Prove `stage1`, `stage2`, AND `stage3` emit BIT-IDENTICAL `.o` on ALL 13 programs + HW parity!
    let stages = [
        ("s1", stage1_exe.as_path()),
        ("s2", s2_exe.as_path()),
        ("s3", s3_exe.as_path()),
    ];
    let work = TempDirGuard::new("selfcompile_13")?;
    for &(name, source, expected, extra_c, needs_rt) in SINGLE_FILE_PROGRAMS {
        let src = work.path().join(format!("{name}.zed"));
        fs::write(&src, source)?;
        let (o3, sha3) = emit_3stage_bit_exact(&stages, work.path(), name, &src)?;
        link_dual_and_run_hw(
            work.path(),
            &format!("s3_{name}"),
            &o3,
            extra_c,
            needs_rt,
            expected,
        )?;
        eprintln!(
            "[r8_stage1_real_compiler] 3-STAGE BIT-EXACT + HW OK `{name}`: sha256={sha3} ({} B, val={expected})",
            fs::metadata(&o3)?.len()
        );
    }
    let mm_dir = TempDirGuard::new("selfcompile_mm")?;
    let mm_entry = write_multimodule_program(mm_dir.path())?;
    let (mm_o3, msha3) = emit_3stage_bit_exact(&stages, mm_dir.path(), "10_mm", &mm_entry)?;
    link_dual_and_run_hw(work.path(), "s3_10_multimodule", &mm_o3, "", false, 160)?;
    verify_cli_check_and_fmt(&s2_exe, &mm_entry, "stage2_10_mm")?;
    eprintln!(
        "[r8_stage1_real_compiler] 3-STAGE BIT-EXACT + HW OK `10_multimodule_imports`: sha256={msha3} (total {:.2}s)",
        t_start.elapsed().as_secs_f64()
    );
    Ok(())
}
