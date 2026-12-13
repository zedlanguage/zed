//! End-to-end CLI and library verification suite for the release-grade Pure-Zed
//! native backend cutover (`R9-02c/pure-zed-be`, `design/05-04 §§2.2, 3, 5, 6`):
//!
//! 1. `zedc targets --check cpu --backend pure-zed` & `c-library` (`ready: true`,
//!    `lifecycle: release`) plus fail-closed `TargetBlocker` rejections for `wasm`,
//!    `gpu`, `cluster`, `hdl`, `mcu`.
//! 2. Rich `DotAssign` program matrix (arithmetic/bitwise, recursive fib, loops,
//!    structs/records/arrays, tagged atoms/`match`, `for` comprehensions, SSE2 `f64`,
//!    multi-interval `is`, closures/HOFs, UTF-8 strings, `bool`, `()`, `MainArgs`,
//!    and multi-module / `libzed` workspaces) compiled and executed via BOTH
//!    `zedc build --backend pure-zed` AND `zedc run --backend pure-zed`, proving exact
//!    runtime parity against Cranelift (`zedc run` + 4-way differential oracle) AND
//!    MLIR/LLVM (`zedc build --backend mlir-llvm`).
//! 3. `zedc check-exe` passes cleanly on every `pure-zed` executable (`< 1 MB`, `0`
//!    compiler symbols, `0` debug bytes, `0` RPATHs), plus `--emit-obj`, default `-o`,
//!    `--c-library` static archive linking, and hermetic bit-identical `.o` across two
//!    distinct source directories.
//! 4. Self-compiled `stage2` bootstrap (`bootstrap_stage2: true`) + explicit
//!    `ZED_PURE_ZED_BACKEND_BIN` override (zero Rust/Cranelift dependency).
//! 5. ARM64 ELF64 (`EM_AARCH64 = 183`) and Mach-O 64 (`0xFEEDFACF`) emission via
//!    `zed/backend/arm64_full/` verified with `readelf`, `llvm-objdump`, and header checks.
//! 6. Fail-closed negative controls proving ZERO silent fallback to Cranelift.

#![forbid(unsafe_code)]

use std::error::Error;
use std::fs;
use std::path::{Path, PathBuf};
use std::process::{Command, Output};
use std::sync::atomic::{AtomicU64, Ordering};

use zed_codegen::ffi_call::extract_elf_rpaths;
use zed_codegen::{
    COMPILER_SYMBOL_DENYLIST, LinkerKind, check_standalone_elf, inspect_elf_summary,
};
use zed_driver::pure_zed_be::{
    ENV_PURE_ZED_BACKEND_BIN, ENV_PURE_ZED_CACHE_DIR, ENV_PURE_ZED_RT_SHIM, PureZedBeError,
    PureZedCompilerOrigin, PureZedEntryAbi, PureZedObjectFormat, build_pure_zed_c_library,
    check_pure_zed_entry_frontend,
};
use zed_driver::{
    MAX_STANDALONE_AOT_BYTES, OracleConfig, PureZedArch, PureZedConfig, SyntaxMode,
    build_pure_zed_native_aot, discover_or_build_pure_zed_compiler, emit_pure_zed_arm64_object,
    emit_pure_zed_object, inspect_elf64, run_pure_zed_native_binary, verify_differential_with_mode,
};

type TestRes = Result<(), Box<dyn Error>>;
static TMP_SEQ: AtomicU64 = AtomicU64::new(0);

struct TempDirGuard(PathBuf);

impl TempDirGuard {
    fn new(tag: &str) -> Result<Self, Box<dyn Error>> {
        let dir = std::env::temp_dir().join(format!(
            "zed_r9_pz_cli_{tag}_{}_{}",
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

fn locate_or_build_zedc() -> Result<PathBuf, Box<dyn Error>> {
    if let Ok(p) = std::env::var("CARGO_BIN_EXE_zedc") {
        let pb = PathBuf::from(p);
        if pb.is_file() {
            return Ok(pb);
        }
    }
    let exe = std::env::current_exe()?;
    for anc in exe.ancestors().skip(1) {
        let cand = anc.join("zedc");
        if cand.is_file() {
            return Ok(cand);
        }
    }
    let mut profile_dir = None;
    let mut profile_name = "debug";
    for anc in exe.ancestors().skip(1) {
        if let Some(name) = anc.file_name().and_then(|n| n.to_str())
            && matches!(name, "debug" | "release" | "bench-test")
        {
            profile_dir = Some(anc.to_path_buf());
            profile_name = name;
            break;
        }
    }
    let root = PathBuf::from(env!("CARGO_MANIFEST_DIR")).join("../..");
    let profile_dir = profile_dir.unwrap_or_else(|| root.join("build/cargo/debug"));
    let mut cmd = Command::new("cargo");
    cmd.current_dir(&root)
        .args(["build", "--offline", "-p", "zedc", "--bin", "zedc"]);
    if profile_name == "release" {
        cmd.arg("--release");
    } else if profile_name != "debug" {
        cmd.args(["--profile", profile_name]);
    }
    let out = cmd.output()?;
    assert!(
        out.status.success(),
        "cargo build zedc failed: {}",
        String::from_utf8_lossy(&out.stderr)
    );
    let cand = profile_dir.join("zedc");
    assert!(cand.is_file(), "built zedc missing at {}", cand.display());
    Ok(cand)
}

fn run_zedc(
    zedc: &Path,
    cwd: &Path,
    args: &[&str],
    envs: &[(&str, &Path)],
) -> Result<Output, Box<dyn Error>> {
    let mut cmd = Command::new(zedc);
    cmd.current_dir(cwd).args(args);
    for (k, v) in envs {
        cmd.env(k, v);
    }
    Ok(cmd.output()?)
}

fn sha256_hex(path: &Path) -> Result<String, Box<dyn Error>> {
    let out = Command::new("/usr/bin/sha256sum").arg(path).output()?;
    assert!(out.status.success());
    let s = String::from_utf8(out.stdout)?;
    Ok(s.split_whitespace()
        .next()
        .ok_or("empty sha256sum")?
        .to_owned())
}

/// `(name, source, expected_stdout, check_mlir_parity)`
const PARITY_PROGRAMS: &[(&str, &str, &str, bool)] = &[
    (
        "01_arith_bitwise",
        "SCALE = 7;\ncompute(a: int, b: int) -> int {\n  x = (a + b) * SCALE - (a div 2);\n  y = bitXor(bitOr(a, b), bitAnd(a, 15));\n  z = shl(1, 4) + shr(64, 2);\n  flag = if (a > 0) && (b != 0) then 1 else 0;\n  neg = -b + (if !false then 3 else 0);\n  x + y + z + flag + neg\n}\nmain() -> int = compute(19, 5);\n",
        "210",
        true,
    ),
    (
        "02_recursive_fib",
        "fib(n: int) -> int = if n <= 1 then n else fib(n - 1) + fib(n - 2);\nmain() -> int = fib(20);\n",
        "6765",
        true,
    ),
    (
        "03_loops_dot_assign",
        "sum_to(n: int) -> int = loop {\n  initial i = 1;\n  initial acc = 0;\n  while i <= n;\n  acc' = acc + i;\n  i' = i + 1;\n  acc'\n};\nsum_even_capped(n: int, cap: int) -> int {\n  r = loop i {\n    initial .acc = 0;\n    while i <= n;\n    if acc >= cap { break; };\n    if i mod 2 == 0 { acc' = acc + i; };\n  };\n  r.acc\n}\nmain() -> int = sum_to(100) + sum_even_capped(30, 50);\n",
        "5106",
        true,
    ),
    (
        "04_structs_records_arrays",
        "struct Acc3 { sum: int, count: int, max_v: int }\nstep_acc(st: Acc3, v: int) -> Acc3 = st with {\n  sum = st.sum + v,\n  count = st.count + 1,\n  max_v = if v > st.max_v then v else st.max_v,\n};\nbuild_buf(n: int) -> [int] = loop i {\n  initial xs: [int] = [];\n  while i < n;\n  xs' = xs.push((i * 17 + 5) mod 256);\n  xs'\n};\nfold_buf(buf: [int]) -> int {\n  st = loop i {\n    initial acc: Acc3 = Acc3(sum: 0, count: 0, max_v: -1);\n    initial oob_hits = 0;\n    while i < buf.len + 2;\n    v = buf[i] else #outOfBounds -> -1;\n    if v < 0 { oob_hits' = oob_hits + 1; } else { acc' = step_acc(acc, v); };\n    acc'.sum + acc'.count * 10 + acc'.max_v + oob_hits' * 100\n  };\n  neg_probe = buf[-1] else #outOfBounds -> 77;\n  st + neg_probe\n}\nmain() -> int {\n  base = [10, 20, 30];\n  ext = base.push(40);\n  rec0 = { lo: 3, hi: 9 };\n  rec1 = rec0 with { hi = rec0.hi + 3 };\n  fold_buf(build_buf(6)) + base.len * 1000 + ext.len * 100 + base[1] + rec1.lo + rec1.hi\n}\n",
        "4147",
        false,
    ),
    (
        "05_tagged_atoms_match",
        "type OptInt = #some(int) | #none;\ntype ResInt = #ok(int) | #err(int);\nsafe_div(a: int, b: int) -> ResInt = if b == 0 then #err(-1) else #ok(a div b);\nfind_pos(x: int) -> OptInt = if x > 0 then #some(x * 2) else #none;\nclassify_res(r: ResInt) -> int = match r { #ok(v) -> v + 100, #err(code) -> code * 7 };\nunwrap_opt(o: OptInt, dflt: int) -> int = match o { #some(v) -> v, #none -> dflt };\nguarded_match(n: int) -> int = match n { 0 -> 10, k where k < 0 -> -k, (1 | 2) -> 50, k -> k * 3 };\ndiv_else(a: int, b: int) -> int = a div b else #divByZero -> -99;\nmain() -> int {\n  classify_res(safe_div(84, 4)) + classify_res(safe_div(84, 0)) + unwrap_opt(find_pos(15), 9) + unwrap_opt(find_pos(-3), 9) + guarded_match(0) + guarded_match(-6) + guarded_match(2) + guarded_match(5) + div_else(35, 5) + div_else(35, 0)\n}\n",
        "142",
        false,
    ),
    (
        "06_for_comprehensions",
        "sum_arr(xs: [int]) -> int = loop i {\n  initial acc = 0;\n  while i < xs.len;\n  acc' = acc + (xs[i] else #outOfBounds -> 0);\n  acc'\n};\nmain() -> int {\n  a = for x in 1..=6 { x * x };\n  b = for x in 0..<10 where x mod 2 == 1 { x * 3 };\n  c = for v in a where v > 5 { v + 1 };\n  d = for x in 1..=3, y in [10, 20] { x * 100 + y };\n  e = for _ in 0..<4 { 11 };\n  sum_arr(a) + sum_arr(b) + sum_arr(c) + sum_arr(d) + sum_arr(e)\n}\n",
        "1590",
        false,
    ),
    (
        "07_sse2_f64_int",
        "f64_ops(a: f64, b: f64) -> f64 {\n  s = a + b;\n  d = s - 1.25;\n  p = d * 2.0;\n  q = p / 0.5;\n  neg = -b;\n  if q > 10.0 && neg < 0.0 && a != b && a <= b then q + neg else 0.0\n}\nmain() -> int {\n  x = f64_ops(3.5, 4.75);\n  y = f64(7) * 1.5 + 0.25;\n  xi = int(x * 10.0) else #notFinite -> 0;\n  yi = int(y * 100.0) else #notFinite -> 0;\n  cmp = (if 2.5 < 3.0 then 1 else 0) * 100 + (if 3.0 >= 3.0 then 1 else 0) * 10 + (if 1.5 == 1.5 then 1 else 0);\n  xi * 100000 + yi * 10 + cmp\n}\n",
        "23210861",
        false,
    ),
    (
        "08_sse2_f64_direct",
        "hyp_sq(a: f64, b: f64) -> f64 = a * a + b * b;\nmain() -> f64 = hyp_sq(3.5, 1.5) / 2.0;\n",
        "7.25",
        true,
    ),
    (
        "09_is_multi_interval",
        "classify_is(x: int) -> int {\n  a = if x is int[0..=3, 7, 10..<13] { 100 } else { 0 };\n  b = if x is not int[-5..=5, 20..] { 10 } else { 0 };\n  a + b\n}\nclassify_match(x: int) -> int = match x {\n  (0..=3) -> 1,\n  (4..<8) -> 2,\n  (is int[10..=12, 20..]) -> 30,\n  (v is int[-10..=-1]) -> -v,\n  _ -> 9,\n};\nmain() -> int {\n  classify_is(2) + classify_is(7) + classify_is(11) + classify_is(25) + classify_is(-10) + classify_match(0) + classify_match(3) + classify_match(4) + classify_match(7) + classify_match(12) + classify_match(25) + classify_match(-5) + classify_match(99)\n}\n",
        "431",
        false,
    ),
    (
        "10_closures_and_hof",
        "apply_twice(f: (int) -> int, x: int) -> int = f(f(x));\nadd10(x: int) -> int = x + 10;\nmake_adder(base: int) -> (int) -> int = (x: int) -> x + base;\nfold_arr(xs: [int], init: int, step: (int, int) -> int) -> int = loop i {\n  initial acc = init;\n  while i < xs.len;\n  v = xs[i] else #outOfBounds -> 0;\n  acc' = step(acc, v);\n  acc'\n};\nmain() -> int {\n  bias = 7;\n  bump = (x: int) -> x * 2 + bias;\n  adder = make_adder(100);\n  scale = 3;\n  nested = (k: int) -> {\n    inner = (m: int) -> m + k + bias;\n    inner(k * 2)\n  };\n  apply_twice(bump, 3) + apply_twice(add10, 5) + adder(23) + adder(1) + fold_arr([1, 2, 3, 4], 10, (acc: int, v: int) -> acc + v * scale) + nested(5)\n}\n",
        "344",
        false,
    ),
    (
        "11_utf8_strings",
        "main() -> int {\n  s = from_codepoint(65) ++ from_codepoint(0x00E9) ++ from_codepoint(0x20AC);\n  bs = s.bytes();\n  rt = str_from_bytes(bs) else #badEncoding -> \"\";\n  bad = str_from_bytes(Bytes(255)) else #badEncoding -> \"ERR\";\n  same = if rt == s && bad == \"ERR\" then 1 else 0;\n  c0 = s.char_at(0) else #outOfBounds -> \"\";\n  c1 = s.char_at(1) else #outOfBounds -> \"\";\n  c2 = s.char_at(2) else #outOfBounds -> \"\";\n  sub = s.slice(1, 3);\n  b0 = s.byte_at(0) else #outOfBounds -> 0;\n  b1 = bs.get(1) else #outOfBounds -> 0;\n  same * 1000000 + s.byte_len * 100000 + sub.byte_len * 10000 + c0.byte_len * 1000 + c1.byte_len * 100 + c2.byte_len * 10 + b0 + b1\n}\n",
        "1651490",
        false,
    ),
    (
        "12_utf8_str_return",
        "main() -> Utf8String = \"hello\" ++ \"-\" ++ \"zed\";\n",
        "\"hello-zed\"",
        false,
    ),
    (
        "13_bool_and_unit",
        "is_ok(x: int) -> bool = x * 2 == 84;\nmain() -> bool = is_ok(42);\n",
        "true",
        true,
    ),
];

fn write_multimodule_ws(dir: &Path) -> Result<PathBuf, Box<dyn Error>> {
    fs::write(
        dir.join("zed.manifest"),
        "version = \"0.1.0\";\ncompiler = \"0.1.0\";\n",
    )?;
    fs::write(
        dir.join("math_ops.zed"),
        "FACTOR = 3;\nlocal hidden(x: int) -> int = x + 1;\nscale_add(a: int, b: int) -> int = (a + b) * FACTOR + hidden(a);\n",
    )?;
    fs::write(
        dir.join("geom_ops.zed"),
        "import math_ops.{FACTOR, scale_add};\nstruct Rect { w: int, h: int }\nrect_score(r: Rect) -> int = scale_add(r.w, r.h) + r.w * r.h * FACTOR;\n",
    )?;
    let entry = dir.join("main.zed");
    fs::write(
        &entry,
        "import geom_ops.{Rect, rect_score};\nimport math_ops.{scale_add};\nmain() -> int = rect_score(Rect(w: 6, h: 5)) + scale_add(2, 3);\n",
    )?;
    Ok(entry)
}

#[test]
fn targets_matrix_and_fail_closed_target_blockers() -> TestRes {
    let zedc = locate_or_build_zedc()?;
    let tmp = TempDirGuard::new("targets")?;

    // `zedc targets --check cpu --backend pure-zed` (JSON + plain)
    let ok_json = run_zedc(
        &zedc,
        tmp.path(),
        &[
            "targets",
            "--check",
            "cpu",
            "--backend",
            "pure-zed",
            "--json",
        ],
        &[],
    )?;
    assert!(
        ok_json.status.success(),
        "{}",
        String::from_utf8_lossy(&ok_json.stderr)
    );
    let j_txt = String::from_utf8(ok_json.stdout)?;
    assert!(
        j_txt.contains("\"ready\":true")
            && j_txt.contains("\"target\":\"cpu\"")
            && j_txt.contains("\"backend\":\"pure-zed\"")
            && j_txt.contains("\"lifecycle\":\"release\""),
        "unexpected target check JSON: {j_txt}"
    );

    let ok_plain = run_zedc(
        &zedc,
        tmp.path(),
        &["targets", "--check", "c-library", "--backend", "pure-zed"],
        &[],
    )?;
    assert!(ok_plain.status.success());
    let p_txt = String::from_utf8(ok_plain.stdout)?;
    assert!(p_txt.contains("ready on backend pure-zed (lifecycle=release)"));

    // `zedc targets --json` lists pure-zed as release.
    let all_json = run_zedc(&zedc, tmp.path(), &["targets", "--json"], &[])?;
    assert!(all_json.status.success());
    let all_txt = String::from_utf8(all_json.stdout)?;
    assert!(
        all_txt.contains("{\"id\":\"pure-zed\",\"lifecycle\":\"release\""),
        "expected pure-zed release lifecycle in targets JSON: {all_txt}"
    );

    // Fail-closed TargetBlocker rejections for incompatible/planned targets.
    for target in ["wasm", "gpu", "cluster", "hdl", "mcu"] {
        let rej = run_zedc(
            &zedc,
            tmp.path(),
            &[
                "targets",
                "--check",
                target,
                "--backend",
                "pure-zed",
                "--json",
            ],
            &[],
        )?;
        assert!(
            !rej.status.success(),
            "expected ({target}, pure-zed) to fail closed"
        );
        let err = String::from_utf8(rej.stderr)?;
        assert!(
            err.contains("E_TARGET_BLOCKED") && err.contains("\"target_blocker\":"),
            "expected TargetBlocker for {target}: {err}"
        );
    }
    Ok(())
}

#[test]
fn pure_zed_cli_matrix_three_way_parity_check_exe_hermetic_and_stage2_override() -> TestRes {
    let zedc = locate_or_build_zedc()?;
    let tmp = TempDirGuard::new("cli_matrix")?;

    // Warm up persistent content-hashed cache + verify self-compiled stage2 bootstrap/cache hit!
    let s2_cfg = PureZedConfig {
        bootstrap_stage2: true,
        ..PureZedConfig::default()
    };
    let s2_info = discover_or_build_pure_zed_compiler(&s2_cfg)?;
    assert!(matches!(
        s2_info.origin,
        PureZedCompilerOrigin::BootstrappedStage2 | PureZedCompilerOrigin::CachedStage2
    ));
    assert!(s2_info.compiler_bin.is_file());
    let s2_cached = discover_or_build_pure_zed_compiler(&s2_cfg)?;
    assert_eq!(s2_cached.origin, PureZedCompilerOrigin::CachedStage2);
    assert_eq!(s2_cached.compiler_bin, s2_info.compiler_bin);
    let env_s2 = [(ENV_PURE_ZED_BACKEND_BIN, s2_info.compiler_bin.as_path())];

    // 1. Compile & execute all 13 DotAssign programs via `zedc build --backend pure-zed` AND
    //    `zedc run --backend pure-zed`, verifying exact parity with Cranelift + MLIR/LLVM + 4-way oracle!
    for &(name, src, want, check_mlir) in PARITY_PROGRAMS {
        let src_path = tmp.path().join(format!("{name}.zed"));
        let bin_path = tmp.path().join(format!("{name}_pz"));
        fs::write(&src_path, src)?;

        // (a) `zedc build --backend pure-zed <file> -o <out>`
        let bld = run_zedc(
            &zedc,
            tmp.path(),
            &[
                "build",
                "--backend",
                "pure-zed",
                src_path.to_str().ok_or("utf8")?,
                "-o",
                bin_path.to_str().ok_or("utf8")?,
            ],
            &env_s2,
        )?;
        assert!(
            bld.status.success(),
            "[{name}] zedc build --backend pure-zed failed:\n{}",
            String::from_utf8_lossy(&bld.stderr)
        );
        let exe_out = Command::new(&bin_path).output()?;
        assert!(
            exe_out.status.success(),
            "[{name}] pure-zed binary exited non-zero"
        );
        let pz_build_val = String::from_utf8(exe_out.stdout)?.trim().to_owned();
        assert_eq!(
            pz_build_val, want,
            "[{name}] pure-zed build stdout mismatch"
        );

        // (b) `zedc check-exe <out> <src>` (`< 1 MB`, `0` compiler symbols, `0` RPATHs)
        let chk = run_zedc(
            &zedc,
            tmp.path(),
            &[
                "check-exe",
                bin_path.to_str().ok_or("utf8")?,
                src_path.to_str().ok_or("utf8")?,
                "--json",
            ],
            &[],
        )?;
        assert!(
            chk.status.success(),
            "[{name}] zedc check-exe failed:\n{}",
            String::from_utf8_lossy(&chk.stderr)
        );
        let chk_json = String::from_utf8(chk.stdout)?;
        assert!(
            chk_json.contains("\"ok\":true")
                && chk_json.contains("\"disallowed_symbols\":0")
                && chk_json.contains("\"rpath_count\":0")
                && chk_json.contains("\"debug_bytes\":0"),
            "[{name}] check-exe audit failed: {chk_json}"
        );
        let elf_bytes = fs::read(&bin_path)?;
        let summary = check_standalone_elf(
            &elf_bytes,
            COMPILER_SYMBOL_DENYLIST,
            Some(MAX_STANDALONE_AOT_BYTES),
        )?;
        assert!(summary.total_bytes < MAX_STANDALONE_AOT_BYTES);
        assert!(extract_elf_rpaths(&elf_bytes)?.is_empty());

        // (c) `zedc run --backend pure-zed <file>`
        let run_pz = run_zedc(
            &zedc,
            tmp.path(),
            &[
                "run",
                "--backend",
                "pure-zed",
                src_path.to_str().ok_or("utf8")?,
            ],
            &env_s2,
        )?;
        assert!(
            run_pz.status.success(),
            "[{name}] zedc run --backend pure-zed failed:\n{}",
            String::from_utf8_lossy(&run_pz.stderr)
        );
        let pz_run_val = String::from_utf8(run_pz.stdout)?.trim().to_owned();
        assert_eq!(pz_run_val, want, "[{name}] pure-zed run stdout mismatch");

        // (d) Cranelift `zedc run <file>` parity
        let run_cl = run_zedc(
            &zedc,
            tmp.path(),
            &["run", src_path.to_str().ok_or("utf8")?],
            &[],
        )?;
        assert!(
            run_cl.status.success(),
            "[{name}] Cranelift zedc run failed:\n{}",
            String::from_utf8_lossy(&run_cl.stderr)
        );
        let cl_val = String::from_utf8(run_cl.stdout)?.trim().to_owned();
        assert_eq!(pz_build_val, cl_val, "[{name}] pure-zed != Cranelift");

        // (e) MLIR/LLVM `zedc build --backend mlir-llvm` parity
        if check_mlir {
            let mlir_bin = tmp.path().join(format!("{name}_mlir"));
            let mlir_bld = run_zedc(
                &zedc,
                tmp.path(),
                &[
                    "build",
                    "--backend",
                    "mlir-llvm",
                    src_path.to_str().ok_or("utf8")?,
                    "-o",
                    mlir_bin.to_str().ok_or("utf8")?,
                ],
                &[],
            )?;
            assert!(
                mlir_bld.status.success(),
                "[{name}] MLIR/LLVM build failed:\n{}",
                String::from_utf8_lossy(&mlir_bld.stderr)
            );
            let mlir_out = Command::new(&mlir_bin).output()?;
            assert!(mlir_out.status.success());
            let mlir_val = String::from_utf8(mlir_out.stdout)?.trim().to_owned();
            assert_eq!(pz_build_val, mlir_val, "[{name}] pure-zed != MLIR/LLVM");
            eprintln!(
                "[r9_pure_zed_backend_cli] 3-BACKEND PARITY OK `{name}`: pure-zed == cranelift == mlir-llvm == `{want}` (pure-zed ELF={} B < 1 MB)",
                summary.total_bytes
            );
        } else {
            eprintln!(
                "[r9_pure_zed_backend_cli] PARITY OK `{name}`: pure-zed == cranelift == `{want}` (pure-zed ELF={} B < 1 MB)",
                summary.total_bytes
            );
        }
    }

    // 2. Permanent 4-way differential parity check (`zed-kernel == Pre-PE JIT == Post-PE JIT == stripped AOT < 1 MB`).
    for &(name, src, _, _) in &PARITY_PROGRAMS[..3] {
        let rep = verify_differential_with_mode(
            name,
            src,
            &OracleConfig::default(),
            SyntaxMode::DotAssign,
        )?;
        assert_eq!(rep.kernel_canonical, rep.jit_pre_pe_canonical);
        assert_eq!(rep.jit_pre_pe_canonical, rep.jit_post_pe_canonical);
        assert_eq!(rep.jit_post_pe_canonical, rep.aot_canonical);
        assert!(rep.aot_size_bytes < MAX_STANDALONE_AOT_BYTES);
    }

    // 3. `main(m: MainArgs) -> int` CLI args, stdout, stderr, and non-zero exit status propagation.
    let cli_app = tmp.path().join("cli_args.zed");
    fs::write(
        &cli_app,
        "main(m: MainArgs) -> int {\n  a1 = m.args[1] else #outOfBounds -> \"none\";\n  if a1 == \"fail\" {\n    m.stderr <- \"bad-arg\\n\";\n    7\n  } else {\n    m.stdout <- \"arg=\" ++ a1 ++ \"\\n\";\n    0\n  }\n}\n",
    )?;
    let cli_ok = run_zedc(
        &zedc,
        tmp.path(),
        &[
            "run",
            "--backend",
            "pure-zed",
            cli_app.to_str().ok_or("utf8")?,
            "--",
            "alpha",
        ],
        &env_s2,
    )?;
    assert!(cli_ok.status.success());
    assert_eq!(String::from_utf8(cli_ok.stdout)?.trim(), "arg=alpha");
    let cli_fail = run_zedc(
        &zedc,
        tmp.path(),
        &[
            "run",
            "--backend",
            "pure-zed",
            cli_app.to_str().ok_or("utf8")?,
            "--",
            "fail",
        ],
        &env_s2,
    )?;
    assert_eq!(cli_fail.status.code(), Some(7));
    assert_eq!(String::from_utf8(cli_fail.stderr)?.trim(), "bad-arg");

    // 4. Multi-module workspace + hermetic bit-identical `.o` across two distinct directories + default `-o` + `--c-library`.
    let dir_a = TempDirGuard::new("herm_alpha")?;
    let dir_b = TempDirGuard::new("herm_beta_other_path")?;
    let entry_a = write_multimodule_ws(dir_a.path())?;
    let entry_b = write_multimodule_ws(dir_b.path())?;
    let obj_a = dir_a.path().join("mm_a.o");
    let obj_b = dir_b.path().join("mm_b.o");
    for (dir, entry, obj) in [
        (dir_a.path(), &entry_a, &obj_a),
        (dir_b.path(), &entry_b, &obj_b),
    ] {
        let em = run_zedc(
            &zedc,
            dir,
            &[
                "build",
                "--backend",
                "pure-zed",
                "--emit-obj",
                "--json",
                entry.to_str().ok_or("utf8")?,
                "-o",
                obj.to_str().ok_or("utf8")?,
            ],
            &env_s2,
        )?;
        assert!(
            em.status.success(),
            "{}",
            String::from_utf8_lossy(&em.stderr)
        );
        assert!(String::from_utf8(em.stdout)?.contains("\"kind\":\"object\""));
    }
    let bytes_a = fs::read(&obj_a)?;
    assert_eq!(bytes_a, fs::read(&obj_b)?);
    let sha_a = sha256_hex(&obj_a)?;
    assert_eq!(sha_a, sha256_hex(&obj_b)?);
    assert!(
        inspect_elf64(&bytes_a)?
            .defined
            .iter()
            .any(|s| s.name == "zed_main")
    );
    eprintln!(
        "[r9_pure_zed_backend_cli] HERMETIC BIT-IDENTICAL .o OK: sha256={sha_a} ({} B)",
        bytes_a.len()
    );

    // Default output path (omitting `-o`) + multi-module execution parity vs Cranelift!
    let bld_default = run_zedc(
        &zedc,
        dir_a.path(),
        &["build", "--backend", "pure-zed", "main.zed"],
        &env_s2,
    )?;
    assert!(
        bld_default.status.success(),
        "{}",
        String::from_utf8_lossy(&bld_default.stderr)
    );
    let def_exe = dir_a.path().join("main");
    assert!(def_exe.is_file());
    let mm_pz = String::from_utf8(Command::new(&def_exe).output()?.stdout)?
        .trim()
        .to_owned();
    let mm_cl =
        String::from_utf8(run_zedc(&zedc, dir_a.path(), &["run", "main.zed"], &[])?.stdout)?
            .trim()
            .to_owned();
    assert_eq!(mm_pz, mm_cl);
    assert_eq!(mm_pz, "148");

    // `--c-library --backend pure-zed` static `.a` archive linked from pure C caller!
    let clib_src = tmp.path().join("math_lib.zed");
    fs::write(
        &clib_src,
        "add_scaled(a: int, b: int) -> int = a * 10 + b;\n",
    )?;
    let lib_a = tmp.path().join("libmath_pz.a");
    let clib_bld = run_zedc(
        &zedc,
        tmp.path(),
        &[
            "build",
            "--c-library",
            "--backend",
            "pure-zed",
            "--json",
            clib_src.to_str().ok_or("utf8")?,
            "-o",
            lib_a.to_str().ok_or("utf8")?,
        ],
        &env_s2,
    )?;
    assert!(
        clib_bld.status.success(),
        "{}",
        String::from_utf8_lossy(&clib_bld.stderr)
    );
    assert!(String::from_utf8(clib_bld.stdout)?.contains("\"kind\":\"c-library\""));
    let c_caller = tmp.path().join("c_caller.c");
    let c_exe = tmp.path().join("c_caller_exe");
    fs::write(
        &c_caller,
        "#include <stdint.h>\n#include <stdio.h>\nextern int64_t add_scaled(int64_t, int64_t);\nint main(void) { printf(\"%lld\\n\", (long long)add_scaled(4, 2)); return 0; }\n",
    )?;
    let cc = Command::new("cc")
        .args(["-O2", "-no-pie"])
        .arg(&c_caller)
        .arg(&lib_a)
        .arg("-o")
        .arg(&c_exe)
        .output()?;
    assert!(
        cc.status.success(),
        "{}",
        String::from_utf8_lossy(&cc.stderr)
    );
    assert_eq!(
        String::from_utf8(Command::new(&c_exe).output()?.stdout)?.trim(),
        "42"
    );

    // Also verify `ZED_PURE_ZED_CACHE_DIR` env lookup plus `.o`, runtime-shim `.a`, and `.so` C libraries!
    let clib_str_src = tmp.path().join("str_lib.zed");
    fs::write(
        &clib_str_src,
        "str_score(n: int) -> int { s = \"hello\" ++ \"-\" ++ \"zed\"; s.byte_len + n }\n",
    )?;
    let lib_o = tmp.path().join("libstr_pz.o");
    let lib_str_a = tmp.path().join("libstr_pz.a");
    let lib_str_so = tmp.path().join("libstr_pz.so");
    let s2_api_cfg = PureZedConfig {
        compiler_bin_override: Some(s2_info.compiler_bin.clone()),
        ..PureZedConfig::default()
    };
    assert!(build_pure_zed_c_library(&clib_str_src, &lib_o, &s2_api_cfg)?.size_bytes > 0);
    assert!(build_pure_zed_c_library(&clib_str_src, &lib_str_a, &s2_api_cfg)?.size_bytes > 0);
    assert!(build_pure_zed_c_library(&clib_str_src, &lib_str_so, &s2_api_cfg)?.size_bytes > 0);
    let lib_pure_so = tmp.path().join("libmath_pz.so");
    let sys_so_cfg = PureZedConfig {
        compiler_bin_override: Some(s2_info.compiler_bin.clone()),
        linker: LinkerKind::SystemDriver,
        ..PureZedConfig::default()
    };
    assert!(build_pure_zed_c_library(&clib_src, &lib_pure_so, &sys_so_cfg)?.size_bytes > 0);
    let so_hdr = Command::new("/usr/bin/readelf")
        .args(["-h"])
        .arg(&lib_str_so)
        .output()?;
    assert!(so_hdr.status.success());
    assert!(String::from_utf8(so_hdr.stdout)?.contains("DYN"));

    let cache_dir = s2_info.compiler_bin.parent().ok_or("cache dir parent")?;
    let rt_shim = s2_info.rt_shim_path.as_deref().ok_or("missing rt_shim")?;
    let env_cache_run = run_zedc(
        &zedc,
        tmp.path(),
        &[
            "run",
            "--backend",
            "pure-zed",
            tmp.path()
                .join("01_arith_bitwise.zed")
                .to_str()
                .ok_or("utf8")?,
        ],
        &[(ENV_PURE_ZED_CACHE_DIR, cache_dir)],
    )?;
    assert!(env_cache_run.status.success());
    assert_eq!(String::from_utf8(env_cache_run.stdout)?.trim(), "210");
    let env_shim_run = run_zedc(
        &zedc,
        tmp.path(),
        &[
            "run",
            "--backend",
            "pure-zed",
            tmp.path()
                .join("01_arith_bitwise.zed")
                .to_str()
                .ok_or("utf8")?,
        ],
        &[
            (ENV_PURE_ZED_BACKEND_BIN, s2_info.compiler_bin.as_path()),
            (ENV_PURE_ZED_RT_SHIM, rt_shim),
        ],
    )?;
    assert!(env_shim_run.status.success());
    assert_eq!(String::from_utf8(env_shim_run.stdout)?.trim(), "210");
    Ok(())
}

#[test]
fn pure_zed_arm64_elf64_and_macho64_emission_and_negative_controls_no_fallback() -> TestRes {
    let zedc = locate_or_build_zedc()?;
    let tmp = TempDirGuard::new("arm64_neg")?;

    // 1. ARM64 ELF64 (`EM_AARCH64 = 183`) & Mach-O 64 (`0xFEEDFACF`) via `zed/backend/arm64_full/`.
    let arm_elf = emit_pure_zed_arm64_object(PureZedObjectFormat::Elf64)?;
    let arm_macho = emit_pure_zed_arm64_object(PureZedObjectFormat::MachO64)?;
    assert_eq!(arm_elf.arch, PureZedArch::Aarch64);
    assert_eq!(&arm_elf.bytes[0..4], b"\x7fELF");
    assert_eq!(
        u16::from_le_bytes([arm_elf.bytes[18], arm_elf.bytes[19]]),
        183
    );
    assert!(arm_elf.text_bytes >= 512 && arm_elf.rodata_bytes >= 64);
    assert!(arm_elf.defined_symbols.iter().any(|s| s == "zed_fn0"));

    assert_eq!(
        u32::from_le_bytes(arm_macho.bytes[0..4].try_into()?),
        0xFEED_FACF
    );
    assert_eq!(
        u32::from_le_bytes(arm_macho.bytes[4..8].try_into()?),
        0x0100_000C
    );
    assert_eq!(
        inspect_elf_summary(&arm_macho.bytes)?.text_bytes,
        arm_elf.text_bytes
    );

    let (ep, mp) = (
        tmp.path().join("arm64_suite.o"),
        tmp.path().join("arm64_suite_macho.o"),
    );
    fs::write(&ep, &arm_elf.bytes)?;
    fs::write(&mp, &arm_macho.bytes)?;
    let re = Command::new("/usr/bin/readelf")
        .args(["-W", "-h", "-S", "-r"])
        .arg(&ep)
        .output()?;
    assert!(re.status.success());
    let re_txt = String::from_utf8(re.stdout)?;
    assert!(re_txt.contains("AArch64") && re_txt.contains("R_AARCH64_CALL26"));
    let od = Command::new("/usr/bin/llvm-objdump")
        .args(["-d", "-r", "--mattr=+dit,+dotprod,+crypto"])
        .arg(&ep)
        .output()?;
    assert!(od.status.success());
    let od_txt = String::from_utf8(od.stdout)?;
    assert!(od_txt.contains("<zed_fn0>:") && od_txt.contains("msr\tDIT, #0x1"));
    let odm = Command::new("/usr/bin/llvm-objdump")
        .args(["-d", "-r", "--mattr=+dit,+dotprod,+crypto"])
        .arg(&mp)
        .output()?;
    assert!(odm.status.success());
    assert!(String::from_utf8(odm.stdout)?.contains("ARM64_RELOC_BRANCH26"));

    // Also verify `emit_pure_zed_object` with `PureZedArch::Aarch64` validates frontend first!
    let ok_src = tmp.path().join("ok_arm.zed");
    fs::write(&ok_src, "main() -> int = 42;\n")?;
    let a64_via_api = emit_pure_zed_object(
        &ok_src,
        &PureZedConfig {
            arch: PureZedArch::Aarch64,
            object_format: PureZedObjectFormat::Elf64,
            ..PureZedConfig::default()
        },
    )?;
    assert_eq!(a64_via_api.bytes, arm_elf.bytes);
    eprintln!(
        "[r9_pure_zed_backend_cli] ARM64_FULL OK: ELF64={} B, Mach-O64={} B, text={} B",
        arm_elf.bytes.len(),
        arm_macho.bytes.len(),
        arm_elf.text_bytes
    );

    // 2. Fail-closed negative controls proving ZERO silent fallback to Cranelift!
    let valid_src = tmp.path().join("valid.zed");
    fs::write(&valid_src, "main() -> int = 99;\n")?;

    // (a) Broken compiler override (`/bin/false`) MUST fail closed even on valid source (NEVER fall back to Cranelift!).
    let stub_fail_cfg = PureZedConfig {
        compiler_bin_override: Some(PathBuf::from("/bin/false")),
        ..PureZedConfig::default()
    };
    assert!(matches!(
        build_pure_zed_native_aot(&valid_src, &tmp.path().join("never_exe"), &stub_fail_cfg),
        Err(PureZedBeError::PureZedEmitFailed { .. })
    ));
    assert!(!tmp.path().join("never_exe").exists());
    assert!(matches!(
        run_pure_zed_native_binary(&valid_src, &[], &stub_fail_cfg),
        Err(PureZedBeError::PureZedEmitFailed { .. })
    ));

    // Same fail-closed check through the CLI with `ZED_PURE_ZED_BACKEND_BIN=/bin/false` and `/nonexistent`!
    for bad_bin in ["/bin/false", "/nonexistent/pure_zed_stage2"] {
        let b_out = run_zedc(
            &zedc,
            tmp.path(),
            &[
                "build",
                "--backend",
                "pure-zed",
                valid_src.to_str().ok_or("utf8")?,
                "-o",
                tmp.path().join("never_cli_exe").to_str().ok_or("utf8")?,
            ],
            &[(ENV_PURE_ZED_BACKEND_BIN, Path::new(bad_bin))],
        )?;
        assert!(
            !b_out.status.success(),
            "expected fail-closed with {bad_bin}"
        );
        assert!(!tmp.path().join("never_cli_exe").exists());

        let r_out = run_zedc(
            &zedc,
            tmp.path(),
            &[
                "run",
                "--backend",
                "pure-zed",
                valid_src.to_str().ok_or("utf8")?,
            ],
            &[(ENV_PURE_ZED_BACKEND_BIN, Path::new(bad_bin))],
        )?;
        assert!(
            !r_out.status.success(),
            "expected run fail-closed with {bad_bin}"
        );
    }

    // (b) Step 1 frontend errors (type mismatch, div-by-zero, syntax error) fail closed before codegen.
    for (tag, bad_code) in [
        ("neg_type", "main() -> int = true;\n"),
        ("neg_div0", "main() -> int = 10 div 0;\n"),
        ("neg_syntax", "main( -> int = ;\n"),
    ] {
        let p = tmp.path().join(format!("{tag}.zed"));
        fs::write(&p, bad_code)?;
        let res = run_zedc(
            &zedc,
            tmp.path(),
            &[
                "build",
                "--backend",
                "pure-zed",
                p.to_str().ok_or("utf8")?,
                "-o",
                "nope",
            ],
            &[],
        )?;
        assert!(!res.status.success(), "[{tag}] should fail closed");
    }

    // (c) Incompatible targets & unsupported flag combinations fail closed with ZERO silent fallback.
    for args in [
        &[
            "build",
            "--target",
            "wasm",
            "--backend",
            "pure-zed",
            "valid.zed",
            "-o",
            "nope",
        ][..],
        &[
            "build",
            "--target",
            "gpu",
            "--backend",
            "pure-zed",
            "valid.zed",
            "-o",
            "nope",
        ],
        &[
            "build",
            "--target",
            "hdl",
            "--backend",
            "pure-zed",
            "valid.zed",
            "-o",
            "nope",
        ],
        &[
            "run",
            "--target",
            "wasm",
            "--backend",
            "pure-zed",
            "valid.zed",
        ],
        &[
            "run",
            "--target",
            "c-library",
            "--backend",
            "pure-zed",
            "valid.zed",
        ],
        &[
            "build",
            "--backend",
            "pure-zed",
            "--cpu-tiers",
            "baseline,v3",
            "valid.zed",
            "-o",
            "nope",
        ],
        &[
            "build",
            "--backend",
            "pure-zed",
            "--debug-nan-origin",
            "valid.zed",
            "-o",
            "nope",
        ],
        &["run", "--backend", "pure-zed", "--interp", "valid.zed"],
        &["build", "--emit-obj", "valid.zed", "-o", "nope.o"],
    ] {
        let out = run_zedc(&zedc, tmp.path(), args, &[])?;
        assert!(!out.status.success(), "expected fail-closed for {args:?}");
    }

    // (d) Direct public API negative controls (also ensures non-cfg(test) `zed-driver` library
    // instantiation covers all `pure_zed_be` error/signature/format guards cleanly).
    let def_cfg = PureZedConfig::default();
    assert!(check_pure_zed_entry_frontend(&tmp.path().join("absent.zed"), &def_cfg).is_err());
    let warn_src = tmp.path().join("warn_api.zed");
    fs::write(
        &warn_src,
        "f(n: int, c: bool) -> int = loop i { initial x = 0; while i < n; if c { x' = 1; } else { x' = x; }; x };\nmain() -> int = f(2, true);\n",
    )?;
    assert!(
        check_pure_zed_entry_frontend(
            &warn_src,
            &PureZedConfig {
                deny_warnings: true,
                ..PureZedConfig::default()
            }
        )
        .is_err()
    );
    for (fname, code, want_abi) in [
        ("u.zed", "main() -> () = ();\n", Some(PureZedEntryAbi::Unit)),
        (
            "op.zed",
            "main() -> (int, int) = (1, 2);\n",
            Some(PureZedEntryAbi::Opaque),
        ),
        ("pm.zed", "helper(main: int) -> int = main;\n", None),
    ] {
        let p = tmp.path().join(fname);
        fs::write(&p, code)?;
        assert_eq!(
            check_pure_zed_entry_frontend(&p, &def_cfg)?.entry_abi,
            want_abi
        );
    }
    let bad_ar = tmp.path().join("bad_ar.zed");
    fs::write(&bad_ar, "main(a: int, b: int) -> int = a + b;\n")?;
    assert!(check_pure_zed_entry_frontend(&bad_ar, &def_cfg).is_err());
    assert!(
        build_pure_zed_native_aot(&tmp.path().join("pm.zed"), &tmp.path().join("x"), &def_cfg)
            .is_err()
    );
    let arm_cfg = PureZedConfig {
        arch: PureZedArch::Aarch64,
        object_format: PureZedObjectFormat::MachO64,
        ..PureZedConfig::default()
    };
    assert_eq!(arm_cfg.arch.as_str(), "aarch64");
    assert_eq!(arm_cfg.object_format.as_str(), "macho64");
    assert!(build_pure_zed_native_aot(&valid_src, &tmp.path().join("x"), &arm_cfg).is_err());
    assert!(build_pure_zed_c_library(&valid_src, &tmp.path().join("x.a"), &arm_cfg).is_err());
    assert!(
        emit_pure_zed_object(
            &valid_src,
            &PureZedConfig {
                object_format: PureZedObjectFormat::MachO64,
                ..PureZedConfig::default()
            }
        )
        .is_err()
    );
    assert!(emit_pure_zed_object(&tmp.path().join("neg_type.zed"), &def_cfg).is_err());
    let bad_ov = PureZedConfig {
        compiler_bin_override: Some(tmp.path().join("absent_compiler")),
        ..PureZedConfig::default()
    };
    assert!(emit_pure_zed_object(&valid_src, &bad_ov).is_err());
    assert!(
        build_pure_zed_c_library(
            &tmp.path().join("neg_type.zed"),
            &tmp.path().join("x.a"),
            &def_cfg
        )
        .is_err()
    );
    assert!(build_pure_zed_c_library(&valid_src, &tmp.path().join("x.a"), &bad_ov).is_err());
    assert!(build_pure_zed_c_library(&valid_src, &tmp.path().join("x.a"), &stub_fail_cfg).is_err());
    assert!(
        build_pure_zed_native_aot(
            &tmp.path().join("op.zed"),
            &tmp.path().join("op_exe"),
            &PureZedConfig {
                strip: false,
                linker: LinkerKind::SystemDriver,
                ..PureZedConfig::default()
            }
        )
        .is_err()
    );
    let regular = tmp.path().join("reg_f");
    fs::write(&regular, b"x")?;
    assert!(build_pure_zed_native_aot(&valid_src, &regular.join("sub/exe"), &def_cfg).is_err());
    assert!(build_pure_zed_c_library(&valid_src, &regular.join("sub/a.o"), &def_cfg).is_err());
    assert!(
        build_pure_zed_native_aot(
            &valid_src,
            &tmp.path().join("unstripped_sys"),
            &PureZedConfig {
                strip: false,
                linker: LinkerKind::SystemDriver,
                ..PureZedConfig::default()
            }
        )
        .is_ok()
    );
    Ok(())
}
