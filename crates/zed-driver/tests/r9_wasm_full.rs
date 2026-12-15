#![forbid(unsafe_code)]
//! End-to-end verification of `R9-02a` Full Pure-Zed Wasm32 + WasmGC + WASI Preview 2 +
//! SIMD128 Backend & 3 Corpus Wasm Apps (`zed/backend/wasm_full/`).
//!
//! Verifies:
//! 1. Pure-Zed `DotAssign` hygiene across all 13 `.zed` modules (`<= 500` LOC, `<= 110` cols,
//!    `PortCaps = []`, 0-drift idempotent `format_source_canonical_with_mode`, 0 warnings).
//! 2. 4-way differential parity (`zed-kernel == Pre-PE JIT == Post-PE JIT == stripped AOT ELF
//!    < 1 MB`, `0` compiler symbols defined & undefined, `0` host rpaths, `live_objects() == 0`).
//! 3. Live validation & execution across host `wasmtime`, `node` (V8 WasmGC + SIMD128 + Tail-Call),
//!    and `wasm-opt --enable-simd --enable-gc --enable-reference-types --enable-tail-call --enable-bulk-memory`
//!    for LEB128 codecs, WasmGC typed heap, SIMD128 `f64x2`/`i4`/`t1_58`, WASI Preview 2 Component
//!    Model binary (`00 61 73 6d 0d 00 01 00` live host interface calls!), Browser Zed0 micro-compiler,
//!    Low-ZIR lowering demos, and all 3 Corpus Apps with 5-way bit-exact parity + mutated-Wasm
//!    negative controls.

use std::error::Error;
use std::fs;
use std::path::{Path, PathBuf};
use std::process::Command;
use std::sync::atomic::{AtomicU64, Ordering};

use zed_codegen::ffi_call::extract_elf_rpaths;
use zed_codegen::quant_simd::{LutQuantFormat, eval_lut_quant_dot_ref, pack_lut_quant_1d};
use zed_codegen::{COMPILER_SYMBOL_DENYLIST, JitConfig, JitModule, OptLevel, check_standalone_elf};
use zed_driver::{
    BuildConfig, CompileConfig, CompiledUnit, DiagFormat, MAX_STANDALONE_AOT_BYTES, OracleConfig,
    PackageConfig, SyntaxMode, build_aot, compile_source_with_mode, compile_workspace_file,
    inspect_elf64, link_workspace_to_source, load_workspace_from_file, render_diagnostics,
    verify_differential_with_mode, word_to_kernel,
};
use zed_kernel::Value;
use zed_resolve::parse_manifest;
use zed_rt::{OwnedWord, RtContext, Word};
use zed_span::FileId;
use zed_syntax::format_source_canonical_with_mode;

type TestRes = Result<(), Box<dyn Error>>;

const WASM_FULL_MODULES: [&str; 26] = [
    "zed/backend/wasm_full/consts.zed",
    "zed/backend/wasm_full/opcodes_ext.zed",
    "zed/backend/wasm_full/leb128.zed",
    "zed/backend/wasm_full/validate_mod_types.zed",
    "zed/backend/wasm_full/validate_mod.zed",
    "zed/backend/wasm_full/validate_body_ext.zed",
    "zed/backend/wasm_full/validate_body.zed",
    "zed/backend/wasm_full/validate_ct_ops.zed",
    "zed/backend/wasm_full/validate_ct.zed",
    "zed/backend/wasm_full/sections.zed",
    "zed/backend/wasm_full/wasmgc.zed",
    "zed/backend/wasm_full/simd128.zed",
    "zed/backend/wasm_full/wasip2_browser.zed",
    "zed/backend/wasm_full/wasip2.zed",
    "zed/backend/wasm_full/lower_ir.zed",
    "zed/backend/wasm_full/lower_validate.zed",
    "zed/backend/wasm_full/lower_ops.zed",
    "zed/backend/wasm_full/lower.zed",
    "zed/backend/wasm_full/lower_demos.zed",
    "zed/backend/wasm_full/corpus_fft.zed",
    "zed/backend/wasm_full/corpus_dp.zed",
    "zed/backend/wasm_full/corpus_apps.zed",
    "zed/backend/wasm_full/cr4_probes.zed",
    "zed/backend/wasm_full/r8_probes_ct.zed",
    "zed/backend/wasm_full/r8_probes.zed",
    "zed/backend/wasm_full/facade.zed",
];

struct WasmTempFile(PathBuf);

impl WasmTempFile {
    fn write(label: &str, bytes: &[u8]) -> Result<Self, Box<dyn Error>> {
        static NEXT_ID: AtomicU64 = AtomicU64::new(1);
        let seq = NEXT_ID.fetch_add(1, Ordering::Relaxed);
        let p =
            std::env::temp_dir().join(format!("zed-wf-{}-{seq}-{label}.wasm", std::process::id()));
        fs::write(&p, bytes)?;
        Ok(Self(p))
    }
    fn path(&self) -> &Path {
        &self.0
    }
}
impl Drop for WasmTempFile {
    fn drop(&mut self) {
        let _ = fs::remove_file(&self.0);
    }
}
fn repo_root() -> PathBuf {
    Path::new(env!("CARGO_MANIFEST_DIR")).join("../..")
}
fn dot_pkg_cfg() -> PackageConfig {
    PackageConfig {
        syntax_mode: SyntaxMode::DotAssign,
        ..PackageConfig::default()
    }
}

fn link_wasm_full_facade() -> Result<String, Box<dyn Error>> {
    let entry = repo_root().join("zed/backend/wasm_full/facade.zed");
    let ws = load_workspace_from_file(&entry, &dot_pkg_cfg())?;
    if ws.has_errors() {
        return Err(
            render_diagnostics(ws.diagnostics.as_slice(), &ws.sources, DiagFormat::Plain).into(),
        );
    }
    Ok(link_workspace_to_source(&ws))
}

struct JitEnv {
    unit: CompiledUnit,
    jit: JitModule,
}

impl JitEnv {
    fn compile() -> Result<Self, Box<dyn Error>> {
        let linked = link_wasm_full_facade()?;
        let full = format!("{linked}\n\nmain() -> int = wf_all_self_checks();\n");
        let unit = compile_source_with_mode(
            "wasm_full_facade_linked.zed",
            &full,
            CompileConfig::default(),
            SyntaxMode::DotAssign,
        )?;
        if unit.has_errors() {
            return Err(format!(
                "facade compile failed:\n{}",
                unit.render_diagnostics(DiagFormat::Plain)
            )
            .into());
        }
        let res = unit.residual().ok_or("missing residual ZIR")?;
        let jit = JitModule::compile(
            &res.residual_module,
            &res.residual_rc_plan,
            JitConfig {
                opt_level: OptLevel::Speed,
                enable_proof_opts: true,
                atoms: unit.atoms,
            },
        )?;
        Ok(Self { unit, jit })
    }

    fn invoke(
        &self,
        name: &str,
        mut ctx: RtContext,
        owned: Vec<OwnedWord>,
    ) -> Result<Value, Box<dyn Error>> {
        let sym = self
            .unit
            .interner
            .get(name)
            .ok_or_else(|| format!("missing `{name}`"))?;
        let refs: Vec<&OwnedWord> = owned.iter().collect();
        let out = self.jit.call_by_name_owned(sym, &mut ctx, &refs)?;
        let val = word_to_kernel(&ctx, out.as_ref(&ctx.heap)?)?;
        ctx.heap.release(out).map_err(|e| format!("{e:?}"))?;
        for a in owned {
            ctx.heap.release(a).map_err(|e| format!("{e:?}"))?;
        }
        if ctx.heap.live_objects() != 0 {
            return Err(format!("{name}: leaked live_objects={}", ctx.heap.live_objects()).into());
        }
        Ok(val)
    }

    fn call(&self, name: &str, args: &[Word]) -> Result<Value, Box<dyn Error>> {
        let owned: Vec<OwnedWord> = args
            .iter()
            .map(|&w| OwnedWord::from_scalar(w))
            .collect::<Result<_, _>>()?;
        self.invoke(name, RtContext::default(), owned)
    }
    fn call_arr(&self, name: &str, elems: &[i64]) -> Result<Value, Box<dyn Error>> {
        let mut ctx = RtContext::default();
        let arr = make_int_arr(&mut ctx, elems)?;
        self.invoke(name, ctx, vec![arr])
    }
    fn i64(&self, name: &str, args: &[Word]) -> Result<i64, Box<dyn Error>> {
        val_to_i64(&self.call(name, args)?, name)
    }
    fn emit(&self, name: &str, args: &[Word]) -> Result<Vec<u8>, Box<dyn Error>> {
        val_to_bytes(&self.call(name, args)?, name)
    }
    fn assert_atom(&self, val: &Value, atom: &str) -> TestRes {
        let sym = self
            .unit
            .interner
            .get(atom)
            .ok_or_else(|| format!("missing `{atom}`"))?;
        if val != &Value::atom(sym) {
            return Err(format!("expected #{atom}, got {val:?}").into());
        }
        Ok(())
    }
    fn expect_atom(&self, name: &str, args: &[Word], atom: &str) -> TestRes {
        self.assert_atom(&self.call(name, args)?, atom)
    }
    fn expect_atom_arr(&self, name: &str, elems: &[i64], atom: &str) -> TestRes {
        self.assert_atom(&self.call_arr(name, elems)?, atom)
    }

    fn ref_i4(&self, packed: &[u8], acts: &[i8]) -> Result<i64, Box<dyn Error>> {
        let mut ctx = RtContext::default();
        let pw = make_int_arr(&mut ctx, &to_i64s(packed))?;
        let a_i64: Vec<i64> = acts.iter().map(|&a| i64::from(a)).collect();
        let aw = make_int_arr(&mut ctx, &a_i64)?;
        let nw = OwnedWord::from_scalar(Word::int(i64::try_from(acts.len())?))?;
        val_to_i64(
            &self.invoke("wf_ref_i4", ctx, vec![pw, aw, nw])?,
            "wf_ref_i4",
        )
    }
}

fn make_int_arr(ctx: &mut RtContext, elems: &[i64]) -> Result<OwnedWord, Box<dyn Error>> {
    let owned: Vec<OwnedWord> = elems
        .iter()
        .map(|&v| OwnedWord::from_scalar(Word::int(v)))
        .collect::<Result<_, _>>()?;
    let refs: Vec<&OwnedWord> = owned.iter().collect();
    let arr = ctx.heap.alloc_array_owned(&refs)?;
    for e in owned {
        ctx.heap.release(e).map_err(|e| format!("{e:?}"))?;
    }
    Ok(arr)
}

fn val_to_i64(v: &Value, label: &str) -> Result<i64, Box<dyn Error>> {
    let Value::Int(n) = v else {
        return Err(format!("{label}: expected Int, got {v:?}").into());
    };
    n.to_i64()
        .ok_or_else(|| format!("{label}: out of i64").into())
}

fn to_i64s(bytes: &[u8]) -> Vec<i64> {
    bytes.iter().map(|&b| i64::from(b)).collect()
}

fn val_to_bytes(v: &Value, label: &str) -> Result<Vec<u8>, Box<dyn Error>> {
    let Value::Tuple(items) = v else {
        return Err(format!("{label}: expected byte array, got {v:?}").into());
    };
    items
        .iter()
        .enumerate()
        .map(|(i, item)| {
            let n = val_to_i64(item, &format!("{label}[{i}]"))?;
            u8::try_from(n).map_err(|_| format!("{label}[{i}]: bad byte {n}").into())
        })
        .collect()
}

fn val_to_i64s(v: &Value, label: &str) -> Result<Vec<i64>, Box<dyn Error>> {
    let Value::Tuple(items) = v else {
        return Err(format!("{label}: expected int array, got {v:?}").into());
    };
    items
        .iter()
        .enumerate()
        .map(|(i, item)| val_to_i64(item, &format!("{label}[{i}]")))
        .collect()
}

fn u8_js(bytes: &[u8]) -> String {
    let s: Vec<String> = bytes.iter().map(u8::to_string).collect();
    format!("new Uint8Array([{}])", s.join(","))
}
fn i8_js(vals: &[i8]) -> String {
    let s: Vec<String> = vals.iter().map(i8::to_string).collect();
    format!("new Int8Array([{}])", s.join(","))
}
fn run_node(script: &str) -> Result<String, Box<dyn Error>> {
    let out = Command::new("node").arg("-e").arg(script).output()?;
    if !out.status.success() {
        return Err(format!(
            "node({}): {}",
            out.status,
            String::from_utf8_lossy(&out.stderr)
        )
        .into());
    }
    Ok(String::from_utf8(out.stdout)?.trim().to_owned())
}
fn wasm_opt_ok(label: &str, bytes: &[u8]) -> TestRes {
    let file = WasmTempFile::write(label, bytes)?;
    let args = [
        "--enable-simd",
        "--enable-gc",
        "--enable-reference-types",
        "--enable-tail-call",
        "--enable-bulk-memory",
        "-o",
        "/dev/null",
    ];
    let out = Command::new("wasm-opt")
        .args(args)
        .arg(file.path())
        .output()?;
    if !out.status.success() {
        return Err(format!("wasm-opt {label}: {}", String::from_utf8_lossy(&out.stderr)).into());
    }
    Ok(())
}
fn wt_invoke(
    label: &str,
    bytes: &[u8],
    flags: &[&str],
    func: &str,
    args: &[&str],
) -> Result<String, Box<dyn Error>> {
    let file = WasmTempFile::write(label, bytes)?;
    let mut cmd = Command::new("wasmtime");
    cmd.arg("run");
    for f in flags {
        cmd.args(["-W", f]);
    }
    let out = cmd
        .args(["--invoke", func])
        .arg(file.path())
        .args(args)
        .output()?;
    if !out.status.success() {
        return Err(format!(
            "wasmtime {label}::{func}: {}",
            String::from_utf8_lossy(&out.stderr)
        )
        .into());
    }
    Ok(String::from_utf8(out.stdout)?.trim().to_owned())
}

fn verify_4way_and_elf(label: &str, src: &str) -> Result<String, Box<dyn Error>> {
    let rep =
        verify_differential_with_mode(label, src, &OracleConfig::default(), SyntaxMode::DotAssign)?;
    let all_eq = rep.kernel_canonical == rep.jit_pre_pe_canonical
        && rep.jit_pre_pe_canonical == rep.jit_post_pe_canonical
        && rep.jit_post_pe_canonical == rep.aot_canonical;
    if !all_eq
        || rep.max_check_executions > 1
        || rep.aot_size_bytes >= MAX_STANDALONE_AOT_BYTES
        || rep.kernel_canonical.starts_with("err:")
    {
        return Err(format!(
            "{label}: 4-way mismatch k={} pre={} post={} aot={} chk={} elf={}B",
            rep.kernel_canonical,
            rep.jit_pre_pe_canonical,
            rep.jit_post_pe_canonical,
            rep.aot_canonical,
            rep.max_check_executions,
            rep.aot_size_bytes
        )
        .into());
    }
    let unit =
        compile_source_with_mode(label, src, CompileConfig::default(), SyntaxMode::DotAssign)?;
    let tmp = std::env::temp_dir().join(format!("zed-r9-wf-aot-{}-{label}", std::process::id()));
    let mut cfg = BuildConfig::new(&tmp);
    (
        cfg.opt_level,
        cfg.enable_proof_opts,
        cfg.strip,
        cfg.emit_dwarf,
    ) = (OptLevel::Speed, true, true, false);
    let _ = build_aot(&unit, &cfg)?;
    let elf = fs::read(&tmp)?;
    let _ = fs::remove_file(&tmp);
    check_standalone_elf(
        &elf,
        COMPILER_SYMBOL_DENYLIST,
        Some(MAX_STANDALONE_AOT_BYTES),
    )?;
    assert!(extract_elf_rpaths(&elf)?.is_empty(), "{label}: rpaths");
    let info = inspect_elf64(&elf)?;
    let syms = info
        .defined
        .iter()
        .map(|s| s.name.as_str())
        .chain(info.undefined.iter().map(String::as_str));
    for sym in syms {
        assert!(
            !COMPILER_SYMBOL_DENYLIST.iter().any(|b| sym.contains(b)),
            "{label}: bad sym `{sym}`"
        );
    }
    eprintln!(
        "r9_wasm_full[{label}]: 4-way PASS canonical={} elf={}B syms=0 rpaths=0",
        rep.aot_canonical,
        elf.len()
    );
    Ok(rep.aot_canonical)
}

#[test]
fn wasm_full_hygiene_canon_fmt_manifest_and_deny_warnings() -> TestRes {
    let manifest_src = fs::read_to_string(repo_root().join("zed/backend/wasm_full/zed.manifest"))?;
    let manifest = parse_manifest(FileId(0), &manifest_src).map_err(|e| format!("{e:?}"))?;
    assert!(manifest.grants.is_empty(), "PortCaps = [] required");
    for (idx, rel) in WASM_FULL_MODULES.iter().enumerate() {
        let full_path = repo_root().join(rel);
        let src = fs::read_to_string(&full_path)?;
        assert!(src.lines().count() <= 500, "{rel} > 500 LOC");
        for (lno, line) in src.lines().enumerate() {
            assert!(line.chars().count() <= 110, "{rel}:{} > 110 cols", lno + 1);
        }
        let id1 = FileId(u32::try_from(idx)?);
        let fmt1 = format_source_canonical_with_mode(id1, &src, SyntaxMode::DotAssign)?;
        assert!(!fmt1.changed, "{rel} not canonical DotAssign");
        let id2 = FileId(u32::try_from(idx + 100)?);
        let fmt2 = format_source_canonical_with_mode(id2, &fmt1.formatted, SyntaxMode::DotAssign)?;
        assert!(
            !fmt2.changed && fmt2.formatted == fmt1.formatted,
            "{rel} non-idempotent"
        );
        let cw = compile_workspace_file(&full_path, dot_pkg_cfg())?;
        assert!(
            !cw.has_errors() && cw.diagnostics.warning_count() == 0,
            "{rel}:\n{}",
            cw.render_diagnostics(DiagFormat::Plain)
        );
    }
    Ok(())
}

#[test]
fn wasm_full_4way_differential_parity_and_stripped_elf_audit() -> TestRes {
    let linked = link_wasm_full_facade()?;
    let cone_gc_simd_wasi = format!(
        "{linked}\n\nmain() -> int {{\n  \
         s4 = wf_emit_simd_i4(false, false) else #cryptosafeViolation -> [];\n  \
         w2 = wf_emit_wasip2_component(7, false) else (#permissionDenied | #cryptosafeViolation) -> [];\n  \
         wf_emit_wasmgc_demo().len + wf_emit_simd_f64x2().len + s4.len + w2.len\n}}\n"
    );
    let cone_lower = format!(
        "{linked}\n\nmain() -> int = wf_emit_tail_call().len + wf_emit_br_table().len \
         + wf_emit_cryptosafe_select().len + wf_emit_f64().len;\n"
    );
    let cone_corpus = format!(
        "{linked}\n\nmain() -> int = wf_emit_corpus_fft().len + wf_emit_corpus_shortest_path().len \
         + wf_emit_corpus_knapsack_gc().len + wf_emit_corpus_json().len + wf_emit_corpus_i4().len;\n"
    );
    let cone_val = format!(
        "{linked}\n\nmain() -> int = match wf_validate_core(wf_emit_cr4_poly_demo()) \
         {{ (#wasmBadHeader | #wasmBadSection | #wasmBadOrder | #wasmTruncated | #wasmFuncCodeMismatch) -> 0, n -> n }} \
         + match wf_validate_core(wf_emit_cr4_call_indirect_demo()) \
         {{ (#wasmBadHeader | #wasmBadSection | #wasmBadOrder | #wasmTruncated | #wasmFuncCodeMismatch) -> 0, n -> n }};\n"
    );
    for (lbl, src) in [
        ("wasm_full_gc_simd_wasi", cone_gc_simd_wasi),
        ("wasm_full_lower_ct", cone_lower),
        ("wasm_full_corpus", cone_corpus),
        ("wasm_full_validate_bin", cone_val),
    ] {
        let c = verify_4way_and_elf(lbl, &src)?;
        assert!(c.starts_with("int:"), "{lbl}: expected int output, got {c}");
    }
    Ok(())
}

fn check_leb_roundtrip(env: &JitEnv, enc_fn: &str, dec_fn: &str, vals: &[i64]) -> TestRes {
    for &v in vals {
        let enc = env.emit(enc_fn, &[Word::int(v)])?;
        let dec = val_to_i64s(&env.call_arr(dec_fn, &to_i64s(&enc))?, dec_fn)?;
        assert_eq!(dec, vec![v, i64::try_from(enc.len())?]);
    }
    Ok(())
}

fn verify_leb128_roundtrips(env: &JitEnv) -> TestRes {
    let u32_vals = [0, 1, 127, 128, 624_485, i64::from(u32::MAX)];
    let u64_vals = [0, 127, 128, 1_000_000_000_000, i64::MAX];
    let s32_vals = [
        0,
        -1,
        -64,
        -65,
        -123_456,
        i64::from(i32::MIN),
        i64::from(i32::MAX),
    ];
    let s64_vals = [0, -64, -65, -123_456, i64::MIN, i64::MAX];
    for (e, d, vs) in [
        ("wf_encode_uleb32", "wf_decode_uleb32", &u32_vals[..]),
        ("wf_encode_uleb64", "wf_decode_uleb64", &u64_vals[..]),
        ("wf_encode_sleb32", "wf_decode_sleb32", &s32_vals[..]),
        ("wf_encode_sleb64", "wf_decode_sleb64", &s64_vals[..]),
    ] {
        check_leb_roundtrip(env, e, d, vs)?;
    }
    env.expect_atom("wf_encode_uleb32", &[Word::int(-1)], "lebBoundsError")?;
    env.expect_atom_arr("wf_decode_uleb32", &[128], "lebDecodeError")?;
    let over_s64 = [128, 128, 128, 128, 128, 128, 128, 128, 128, 2];
    env.expect_atom_arr("wf_decode_sleb64", &over_s64, "lebDecodeError")
}

fn verify_wasmgc_simd_and_wasip2_live(env: &JitEnv) -> TestRes {
    let gc_bytes = env.emit("wf_emit_wasmgc_demo", &[])?;
    wasm_opt_ok("wasmgc_demo", &gc_bytes)?;
    for n in [0_i64, 4, 10] {
        assert_eq!(
            wt_invoke("gc_demo", &gc_bytes, &["gc=y"], "gc_run", &[&n.to_string()])?,
            (4 * n + 26).to_string()
        );
    }
    let f64x2_bytes = env.emit("wf_emit_simd_f64x2", &[])?;
    wasm_opt_ok("simd_f64x2", &f64x2_bytes)?;
    assert_eq!(
        wt_invoke(
            "f64x2",
            &f64x2_bytes,
            &["simd=y"],
            "f64x2_eval",
            &["5", "10", "4", "6"]
        )?,
        "7"
    );
    let (no_cs, yes_cs) = (
        [Word::bool(false), Word::bool(false)],
        [Word::bool(true), Word::bool(true)],
    );
    let (i4_bytes, t158_bytes) = (
        env.emit("wf_emit_simd_i4", &no_cs)?,
        env.emit("wf_emit_simd_t158", &no_cs)?,
    );
    wasm_opt_ok("simd_i4", &i4_bytes)?;
    wasm_opt_ok("simd_t158", &t158_bytes)?;
    env.expect_atom("wf_emit_simd_i4", &yes_cs, "cryptosafeViolation")?;
    env.expect_atom("wf_emit_simd_t158", &yes_cs, "cryptosafeViolation")?;
    let cm_hdr = [0x00, 0x61, 0x73, 0x6d, 0x0d, 0x00, 0x01, 0x00];
    let comp_bytes = env.emit(
        "wf_emit_wasip2_component",
        &[Word::int(7), Word::bool(false)],
    )?;
    assert_eq!(&comp_bytes[..8], &cm_hdr);
    assert_eq!(
        wt_invoke(
            "wasip2_comp",
            &comp_bytes,
            &["component-model=y"],
            "probe()",
            &[]
        )?,
        "42"
    );
    env.expect_atom(
        "wf_emit_wasip2_component",
        &[Word::int(3), Word::bool(false)],
        "permissionDenied",
    )?;
    env.expect_atom(
        "wf_emit_wasip2_component",
        &[Word::int(7), Word::bool(true)],
        "cryptosafeViolation",
    )?;
    env.expect_atom(
        "wf_check_wasip2_grant",
        &[Word::int(3), Word::int(7), Word::bool(false)],
        "targetBlocker",
    )?;

    // 5. Generic core->Component wrapper (`wf_wrap_core_component`) executed live in Wasmtime!
    let core_bench = env.emit("wf_bench_lower_zir", &[Word::int(8)])?;
    let wrapped_comp = val_to_bytes(
        &env.call_arr("wf_wrap_core_component", &to_i64s(&core_bench))?,
        "wrapped_comp",
    )?;
    assert_eq!(&wrapped_comp[..8], &cm_hdr);
    assert_eq!(
        wt_invoke("core_bench", &core_bench, &[], "bench", &[])?,
        wt_invoke(
            "wrapped_comp",
            &wrapped_comp,
            &["component-model=y"],
            "bench()",
            &[]
        )?
    );

    // 6. Browser Zed0 micro-compiler bundle (`eval_expr_wasm`) + V8 Node validation of ALL modules!
    let z0_bytes = env.emit("wf_emit_browser_zed0", &[])?;
    wasm_opt_ok("browser_zed0", &z0_bytes)?;

    // Build deterministic i4 & t1_58 cases and validate+run ALL in Node V8!
    let i4_w: [i8; 37] = [
        -8, 7, -3, 4, 0, -1, 6, -5, 2, 7, -8, 3, 1, -2, 5, -4, -7, 6, -5, 4, -3, 2, -1, 0, 1, 2, 3,
        4, 5, 6, 7, -8, -4, 3, -2, 1, 7,
    ];
    let i4_a: Vec<i8> = (0..37)
        .map(|i| (((i * 29 + 7) % 255) as i16 - 128) as i8)
        .collect();
    let i4_pack = pack_lut_quant_1d(LutQuantFormat::I4, &i4_w)?;
    let i4_want_rs = eval_lut_quant_dot_ref(LutQuantFormat::I4, &i4_pack, &i4_a)?;
    assert_eq!(env.ref_i4(&i4_pack, &i4_a)?, i4_want_rs);

    let t158_len = 71_usize;
    let mut t158_pack = vec![0_u8; t158_len.div_ceil(4)];
    let mut t158_acts = Vec::with_capacity(t158_len);
    let mut t158_want = 0_i64;
    for i in 0..t158_len {
        let code: u8 = ((i * 5 + 1) % 3) as u8;
        let w: i64 = match code {
            1 => 1,
            2 => -1,
            _ => 0,
        };
        let a: i8 = (((i * 37 + 13) % 255) as i16 - 128) as i8;
        t158_pack[i / 4] |= code << ((i % 4) * 2);
        t158_acts.push(a);
        t158_want += w * i64::from(a);
    }

    let js = format!(
        r#"
const assert = require('node:assert/strict');
const gc = new WebAssembly.Instance(new WebAssembly.Module({gc})).exports;
assert.equal(gc.gc_run(0n), 26n);
assert.equal(gc.gc_run(4n), 42n);
assert.equal(gc.gc_run(10n), 66n);

const f64m = new WebAssembly.Instance(new WebAssembly.Module({f64})).exports;
assert.equal(f64m.f64x2_eval(5, 10, 4, 6), 7);
assert.equal(f64m.f64x2_eval(13, 10, 12, 6), 9);

const i4 = new WebAssembly.Instance(new WebAssembly.Module({i4m})).exports;
new Uint8Array(i4.memory.buffer, 64, {i4_pl}).set({i4_p});
new Int8Array(i4.memory.buffer, 4096, {i4_al}).set({i4_a});
assert.equal(i4.i4_dot(64, 4096, {i4_al}), {i4_want_rs}n);

const t158 = new WebAssembly.Instance(new WebAssembly.Module({t158m})).exports;
new Uint8Array(t158.memory.buffer, 64, {t_pl}).set({t_p});
new Int8Array(t158.memory.buffer, 4096, {t_al}).set({t_a});
assert.equal(t158.t158_dot(64, 4096, {t_al}), {t158_want}n);

const z0 = new WebAssembly.Instance(new WebAssembly.Module({z0m})).exports;
const enc = new TextEncoder();
const runZ0 = (s) => {{
  const b = enc.encode(s);
  const p = z0.zed_alloc(b.length);
  assert.ok(p >= 1024);
  new Uint8Array(z0.memory.buffer, p, b.length).set(b);
  const v = z0.eval_expr_wasm(p, b.length);
  const e = z0.zed_last_err();
  assert.equal(z0.zed_free(p), 0);
  return {{ v, e }};
}};
assert.deepEqual(runZ0('(10 + 4) * 3'), {{ v: 42n, e: 0 }});
assert.deepEqual(runZ0('100 - 8 * (4 + 3) - 2 // comment\n'), {{ v: 42n, e: 0 }});
assert.deepEqual(runZ0('-(-42)'), {{ v: 42n, e: 0 }});
assert.deepEqual(runZ0('10 / 0'), {{ v: 0n, e: 2 }});
assert.deepEqual(runZ0('(10 + 2'), {{ v: 0n, e: 1 }});
console.log('V8_CORE_GC_SIMD_Z0_PASS');
"#,
        gc = u8_js(&gc_bytes),
        f64 = u8_js(&f64x2_bytes),
        i4m = u8_js(&i4_bytes),
        i4_pl = i4_pack.len(),
        i4_p = u8_js(&i4_pack),
        i4_al = i4_a.len(),
        i4_a = i8_js(&i4_a),
        t158m = u8_js(&t158_bytes),
        t_pl = t158_pack.len(),
        t_p = u8_js(&t158_pack),
        t_al = t158_acts.len(),
        t_a = i8_js(&t158_acts),
        z0m = u8_js(&z0_bytes),
    );
    assert_eq!(run_node(&js)?, "V8_CORE_GC_SIMD_Z0_PASS");
    Ok(())
}

fn verify_lower_demos_live(env: &JitEnv) -> TestRes {
    let tc = env.emit("wf_emit_tail_call", &[])?;
    let lin = env.emit("wf_emit_dual_struct_arr", &[Word::bool(false)])?;
    let gc = env.emit("wf_emit_dual_struct_arr", &[Word::bool(true)])?;
    let sw = env.emit("wf_emit_br_table", &[])?;
    let ct = env.emit("wf_emit_cryptosafe_select", &[])?;
    let fp = env.emit("wf_emit_f64", &[])?;

    for (lbl, bytes) in [
        ("lower_tc", &tc),
        ("lower_lin", &lin),
        ("lower_gc", &gc),
        ("lower_sw", &sw),
        ("lower_ct", &ct),
        ("lower_fp", &fp),
    ] {
        wasm_opt_ok(lbl, bytes)?;
    }

    for (l, b, fl, f, a, want) in [
        (
            "tc",
            &tc,
            &["tail-call=y"][..],
            "sum_entry",
            &["100000"][..],
            "5000050000",
        ),
        ("sw", &sw, &[], "switch_dense", &["2"], "30"),
        ("sw", &sw, &[], "switch_dense", &["9"], "99"),
        ("ct", &ct, &[], "ct_pick", &["1", "42", "99"], "42"),
        ("ct", &ct, &[], "ct_pick", &["0", "42", "99"], "99"),
        ("fp", &fp, &[], "hypot_trunc", &["3.0", "4.0"], "5"),
    ] {
        assert_eq!(wt_invoke(l, b, fl, f, a)?, want);
    }
    for n in [0_i64, 1, 7, 25] {
        let want = (2 * n + 5 + n * (3 * n - 1) / 2).to_string();
        let ns = n.to_string();
        assert_eq!(wt_invoke("lin", &lin, &[], "pair_arr_sum", &[&ns])?, want);
        assert_eq!(
            wt_invoke("gc", &gc, &["gc=y"], "pair_arr_sum", &[&ns])?,
            want
        );
    }

    // Live V8 Node parity for ALL 6 lowered demo modules (including canonical NaN bit pattern)!
    let js = format!(
        r#"
const assert = require('node:assert/strict');
const tc = new WebAssembly.Instance(new WebAssembly.Module({tc})).exports;
assert.equal(tc.sum_entry(100000n), 5000050000n);
const lin = new WebAssembly.Instance(new WebAssembly.Module({lin})).exports;
const gc = new WebAssembly.Instance(new WebAssembly.Module({gc})).exports;
for (const n of [0n, 1n, 7n, 25n]) {{
  assert.equal(lin.pair_arr_sum(n), gc.pair_arr_sum(n));
}}
const sw = new WebAssembly.Instance(new WebAssembly.Module({sw})).exports;
assert.deepEqual([0, 1, 2, 3, 4, -1].map(k => sw.switch_dense(k)), [10n, 20n, 30n, 40n, 99n, 99n]);
const ct = new WebAssembly.Instance(new WebAssembly.Module({ct})).exports;
assert.equal(ct.ct_pick(1, 42n, 99n), 42n);
assert.equal(ct.ct_pick(0, 42n, 99n), 99n);
const fp = new WebAssembly.Instance(new WebAssembly.Module({fp})).exports;
assert.equal(fp.hypot_trunc(3.0, 4.0), 5n);
const buf = new ArrayBuffer(8);
const f = new Float64Array(buf);
const u = new BigUint64Array(buf);
u[0] = 0xfff8000000001234n;
f[0] = fp.canon_nan(f[0]);
assert.equal(u[0], 0x7ff8000000000000n);
console.log('V8_LOWER_DEMOS_PASS');
"#,
        tc = u8_js(&tc),
        lin = u8_js(&lin),
        gc = u8_js(&gc),
        sw = u8_js(&sw),
        ct = u8_js(&ct),
        fp = u8_js(&fp),
    );
    assert_eq!(run_node(&js)?, "V8_LOWER_DEMOS_PASS");
    Ok(())
}

#[test]
fn wasm_full_core_wasmgc_simd128_wasip2_and_lower_live_execution() -> TestRes {
    let env = JitEnv::compile()?;
    verify_leb128_roundtrips(&env)?;
    verify_wasmgc_simd_and_wasip2_live(&env)?;
    verify_lower_demos_live(&env)
}

#[test]
fn wasm_full_3_corpus_apps_5way_parity_and_mutated_negative_controls() -> TestRes {
    let env = JitEnv::compile()?;

    let adv_mask = env.i64("wf_adversarial_hardening_mask", &[])?;
    eprintln!("[wasm_adv] mask={adv_mask:#x} (want 0xfff)");
    // === CORPUS APP 1: Iterative Cooley-Tukey Radix-2 NTT + f64 Spectral Norm ===
    let fft_wasm = env.emit("wf_emit_corpus_fft", &[])?;
    wasm_opt_ok("corpus_fft", &fft_wasm)?;
    let mut fft_js = String::new();
    for seed in [-10_i64, -1, 0, 1, 7, 42, 1337] {
        let o = env.i64("wf_ref_fft", &[Word::int(seed)])?;
        assert_eq!(
            wt_invoke("fft", &fft_wasm, &[], "ntt8_spectral", &[&seed.to_string()])?,
            o.to_string()
        );
        fft_js.push_str(&format!(
            "assert.equal(fft.ntt8_spectral({seed}n), {o}n);\n"
        ));
    }

    // === CORPUS APP 2: Bellman-Ford Shortest-Path (.rodata) + WasmGC 0/1 Knapsack DP ===
    let sp_wasm = env.emit("wf_emit_corpus_shortest_path", &[])?;
    let ks_wasm = env.emit("wf_emit_corpus_knapsack_gc", &[])?;
    wasm_opt_ok("corpus_sp", &sp_wasm)?;
    wasm_opt_ok("corpus_ks_gc", &ks_wasm)?;
    let mut dp_js = String::new();
    for (src, extra_w) in [(0_i64, 0_i64), (0, -7), (2, 5), (5, 0)] {
        let o = env.i64(
            "wf_ref_shortest_path",
            &[Word::int(src), Word::int(extra_w)],
        )?;
        let (ss, es) = (src.to_string(), extra_w.to_string());
        assert_eq!(
            wt_invoke("sp", &sp_wasm, &[], "shortest_path_dp", &[&ss, &es])?,
            o.to_string()
        );
        dp_js.push_str(&format!(
            "assert.equal(sp.shortest_path_dp({src}, {extra_w}n), {o}n);\n"
        ));
    }
    for cap in [0_i64, 5, 10, 15, 22, 30] {
        let o = env.i64("wf_ref_knapsack", &[Word::int(cap)])?;
        let cs = cap.to_string();
        assert_eq!(
            wt_invoke("ks", &ks_wasm, &["gc=y"], "knapsack_gc", &[&cs])?,
            o.to_string()
        );
        dp_js.push_str(&format!("assert.equal(ks.knapsack_gc({cap}), {o}n);\n"));
    }

    // === CORPUS APP 3: Dense br_table JSON/UTF-8 Escape Scanner + Quantized i4 SIMD128 ===
    let json_wasm = env.emit("wf_emit_corpus_json", &[])?;
    let i4_wasm = env.emit("wf_emit_corpus_i4", &[])?;
    wasm_opt_ok("corpus_json", &json_wasm)?;
    wasm_opt_ok("corpus_i4", &i4_wasm)?;
    let i4_corpus_pack = [232_u8, 61];
    let i4_corpus_acts = [-128_i8, 127, 10, -25];
    let i4_corpus_oracle = env.ref_i4(&i4_corpus_pack, &i4_corpus_acts)?;
    let json_cases: Vec<Vec<u8>> = vec![
        b"hello world".to_vec(),
        b"a\"b\\c\nd\te\x01\x1f".to_vec(),
        "café € 😀 \"ok\"".as_bytes().to_vec(),
        vec![0xC0, 0xAF],             // invalid overlong 2-byte UTF-8 -> -1
        vec![0xED, 0xA0, 0x80],       // invalid UTF-16 surrogate -> -1
        vec![0xF4, 0x90, 0x80, 0x80], // invalid > U+10FFFF -> -1
        vec![0xE2, 0x82],             // truncated 3-byte UTF-8 -> -1
    ];
    let mut json_js = String::new();
    for (idx, sample) in json_cases.iter().enumerate() {
        let o = val_to_i64(&env.call_arr("wf_ref_json", &to_i64s(sample))?, "o_json")?;
        if idx >= 3 {
            assert_eq!(o, -1, "invalid UTF-8 case {idx} must return -1");
        }
        json_js.push_str(&format!(
            "{{ const b = {b}; new Uint8Array(jsn.memory.buffer, 128, b.length).set(b); assert.equal(jsn.json_escape_len(128, b.length), {o}n); }}\n",
            b = u8_js(sample)
        ));
    }

    // Execute ALL 3 Corpus Apps in Node V8 asserting 5-way bit-exact parity!
    let js = format!(
        r#"
const assert = require('node:assert/strict');
const fft = new WebAssembly.Instance(new WebAssembly.Module({fft})).exports;
{fft_js}
const sp = new WebAssembly.Instance(new WebAssembly.Module({sp})).exports;
const ks = new WebAssembly.Instance(new WebAssembly.Module({ks})).exports;
{dp_js}
const jsn = new WebAssembly.Instance(new WebAssembly.Module({jsn})).exports;
{json_js}
const ci4 = new WebAssembly.Instance(new WebAssembly.Module({ci4})).exports;
new Uint8Array(ci4.memory.buffer, 64, 2).set({ci4_p});
new Int8Array(ci4.memory.buffer, 4096, 4).set({ci4_a});
assert.equal(ci4.i4_dot(64, 4096, 4), {i4_corpus_oracle}n);
console.log('V8_ALL_3_CORPUS_APPS_5WAY_PASS');
"#,
        fft = u8_js(&fft_wasm),
        sp = u8_js(&sp_wasm),
        ks = u8_js(&ks_wasm),
        jsn = u8_js(&json_wasm),
        ci4 = u8_js(&i4_wasm),
        ci4_p = u8_js(&i4_corpus_pack),
        ci4_a = i8_js(&i4_corpus_acts),
    );
    assert_eq!(run_node(&js)?, "V8_ALL_3_CORPUS_APPS_5WAY_PASS");

    // 4-way differential parity check on the pure-Zed corpus reference oracles themselves!
    let linked = link_wasm_full_facade()?;
    let corpus_entry = format!(
        "{linked}\n\nmain() -> int = wf_ref_fft(7) + wf_ref_shortest_path(0, 0) + wf_ref_knapsack(15) + wf_ref_json([97, 34, 10, 1, 195, 169]);\n"
    );
    let canon = verify_4way_and_elf("corpus_3_apps_oracle", &corpus_entry)?;
    assert!(canon.starts_with("int:"));

    // === MUTATED-WASM NEGATIVE CONTROLS ===
    // 1. Truncated & bad-magic binaries MUST fail pure-Zed validator, wasm-opt, wasmtime, AND V8!
    let trunc = &fft_wasm[..fft_wasm.len() - 1];
    env.expect_atom_arr("wf_validate_core", &to_i64s(trunc), "wasmTruncated")?;
    assert!(wasm_opt_ok("neg_trunc", trunc).is_err());
    assert!(wt_invoke("neg_trunc", trunc, &[], "ntt8_spectral", &["7"]).is_err());
    let mut bad_magic = fft_wasm.clone();
    bad_magic[0] = 0xFF;
    env.expect_atom_arr("wf_validate_core", &to_i64s(&bad_magic), "wasmBadHeader")?;
    assert_eq!(
        run_node(&format!(
            "console.log(String(WebAssembly.validate({t}) || WebAssembly.validate({m})))",
            t = u8_js(trunc),
            m = u8_js(&bad_magic)
        ))?,
        "false"
    );

    // 2. Corrupted WASI Preview 2 component binary rejected by pure-Zed validator AND Wasmtime!
    let mut bad_comp = env.emit(
        "wf_emit_wasip2_component",
        &[Word::int(7), Word::bool(false)],
    )?;
    bad_comp[4] = 0x01; // core version instead of component version 0x0D
    env.expect_atom_arr("wf_validate_component", &to_i64s(&bad_comp), "cmBadHeader")?;
    assert!(
        wt_invoke(
            "neg_comp",
            &bad_comp,
            &["component-model=y"],
            "probe()",
            &[]
        )
        .is_err()
    );

    // 3. Valid-binary semantic mutation caught by 5-way differential parity!
    let mut mut_gc = env.emit("wf_emit_wasmgc_demo", &[])?;
    let pos = mut_gc
        .windows(2)
        .position(|w| w == [0x42, 15])
        .ok_or("missing i64.const 15")?;
    mut_gc[pos + 1] = 16;
    wasm_opt_ok("neg_sem_mut_gc", &mut_gc)?;
    let wt_mut = wt_invoke("neg_sem_mut_gc", &mut_gc, &["gc=y"], "gc_run", &["4"])?;
    let v8_mut = run_node(&format!(
        "console.log(String(new WebAssembly.Instance(new WebAssembly.Module({})).exports.gc_run(4n)))",
        u8_js(&mut_gc)
    ))?;
    assert_eq!(wt_mut, "43");
    assert_eq!(v8_mut, "43");
    assert_ne!(
        wt_mut, "42",
        "5-way parity MUST catch valid-binary semantic mutation"
    );
    // 4. Adversarial Wasm CR1-CR4 + R8 bitmasks + live poly/call_indirect/bulk_ct/invalid-12 checks!
    assert_eq!(adv_mask, 4095, "wasm adv mask failed: {adv_mask:#x}");
    assert_eq!(env.i64("wf_cr4_sweep_mask", &[])?, 0x3F_FFFF);
    assert_eq!(env.i64("wf_r8_sweep_mask", &[])?, 0x3FF_FFFF);
    let (poly_m, ci_m, blk_m) = (
        env.emit("wf_emit_cr4_poly_demo", &[])?,
        env.emit("wf_emit_cr4_call_indirect_demo", &[])?,
        env.emit("wf_emit_r8_bulk_mem_ct_demo", &[])?,
    );
    for (lbl, bytes) in [
        ("cr4_poly", &poly_m),
        ("cr4_ci", &ci_m),
        ("r8_bulk", &blk_m),
    ] {
        wasm_opt_ok(lbl, bytes)?;
    }
    for (lbl, bytes, func, args, exp) in [
        ("cr4_poly", &poly_m, "poly_eval", &["0"][..], "77"),
        ("cr4_poly", &poly_m, "poly_eval", &["5"][..], "15"),
        ("cr4_ci", &ci_m, "dispatch", &["1", "7"][..], "21"),
        ("r8_bulk", &blk_m, "bulk_ct", &["90"][..], "90"),
    ] {
        assert_eq!(wt_invoke(lbl, bytes, &[], func, args)?, exp);
    }
    let mut inv_js = String::new();
    for id in 0_i64..12 {
        let bad = env.emit("wf_emit_r8_invalid_wasm", &[Word::int(id)])?;
        assert!(
            wasm_opt_ok(&format!("r8_inv_{id}"), &bad).is_err(),
            "wasm-opt accepted inv {id}"
        );
        assert!(wt_invoke(&format!("r8_inv_{id}"), &bad, &["gc=y"], "_", &[]).is_err());
        inv_js.push_str(&format!(
            "a.equal(WebAssembly.validate({}),false);",
            u8_js(&bad)
        ));
    }
    assert_eq!(
        run_node(&format!(
            "const a=require('node:assert/strict');\
             const p=new WebAssembly.Instance(new WebAssembly.Module({})).exports;\
             const c=new WebAssembly.Instance(new WebAssembly.Module({})).exports;\
             const b=new WebAssembly.Instance(new WebAssembly.Module({})).exports;\
             a.equal(p.poly_eval(0),77n);a.equal(p.poly_eval(5),15n);\
             a.equal(c.dispatch(0,7n),17n);a.equal(c.dispatch(1,7n),21n);\
             a.equal(b.bulk_ct(90),90);{inv_js}console.log('V8_R8_OK');",
            u8_js(&poly_m),
            u8_js(&ci_m),
            u8_js(&blk_m)
        ))?,
        "V8_R8_OK"
    );
    let s64_edge = [
        63,
        64,
        -64,
        -65,
        -(1_i64 << 62),
        (1_i64 << 62) - 1,
        i64::MIN,
        i64::MAX,
    ];
    check_leb_roundtrip(&env, "wf_encode_sleb64", "wf_decode_sleb64", &s64_edge)?;
    let bad_s64 = [128, 128, 128, 128, 128, 128, 128, 128, 128, 0x7E];
    let bad_u64 = [128, 128, 128, 128, 128, 128, 128, 128, 128, 1];
    env.expect_atom_arr("wf_decode_sleb64", &bad_s64, "lebDecodeError")?;
    env.expect_atom_arr("wf_decode_uleb64", &bad_u64, "lebDecodeError")?;
    Ok(())
}
