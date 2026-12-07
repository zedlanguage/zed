#![forbid(unsafe_code)]
//! End-to-end verification of the pure-Zed `libzed::codec` compression and
//! container archive suite: all 15 zero-compiler-dep (`PortCaps = []`) modules
//! in `libzed/src/codec/` plus `libzed/tests/{codec_archive_test,codec_archive_bench}.zed`.
//!
//! Verifies:
//! 1. All 17 new `.zed` files are `<= 500` LOC, parse cleanly, format
//!    idempotently, have zero compiler/tooling/backend/capability-I/O imports,
//!    hold `PortCaps = []` in `libzed/zed.manifest`, and pass hygiene.
//! 2. All 15 modules compile standalone AND integrated (`test_all_codec_archives_integrated`
//!    == `511`, all scaling drivers `> 0`) in native Cranelift JIT with `0`
//!    warnings and `live_objects() == 0`.
//! 3. Bidirectional differential oracle against real host binaries
//!    (`/usr/bin/{gzip,gunzip,bzip2,bunzip2,xz,unxz,tar,zip,unzip}`) in both
//!    directions (`host -> libzed` and `libzed -> host`), including multi-member
//!    streams, GNU longnames, PAX headers, ZIP data descriptors, and `.tar.{gz,bz2,xz}`.
//! 4. RAR4 & RAR5 extraction plus fail-closed anti-path-traversal, anti-zip-bomb,
//!    checksum tamper, encrypted archive, and unsupported-method rejection (`0` false accepts).
//! 5. Full 4-way differential parity (`zed-kernel == Pre-PE JIT == Post-PE JIT ==
//!    stripped AOT ELF < 1 MB`, `0` compiler symbols defined & undefined, `0` debug
//!    bytes, `0` host rpaths, `max_check_executions <= 1`).

#[path = "r9_libzed_compression/fixtures.rs"]
mod fixtures;
#[path = "r9_libzed_compression/hardening.rs"]
mod hardening;

use std::error::Error;
use std::fs;
use std::path::{Path, PathBuf};
use std::process::Command;
use std::sync::atomic::{AtomicU64, Ordering};

use fixtures::{
    FOUR_WAY_CASES, audit_stripped_elf_bytes, build_rar4_archive, build_rar5_encrypted_archive,
    build_rar5_with_comp_info, discover_libzed_root, find_hygiene_violation, run_cmd_pipe,
};
use zed_codegen::{JitConfig, JitModule, OptLevel};
use zed_driver::{
    BuildConfig, CompileConfig, CompiledUnit, MAX_STANDALONE_AOT_BYTES, OracleConfig,
    PackageConfig, RunConfig, build_aot, compile_source, link_workspace_to_source,
    load_workspace_from_file, run_jit, verify_differential, word_to_kernel,
};
use zed_intern::Interner;
use zed_kernel::Value;
use zed_rt::{DEFAULT_STACK_LIMIT, OwnedWord, RtContext, Word};
use zed_span::FileId;
use zed_syntax::{format_module, parse_module};

type TestRes = Result<(), Box<dyn Error>>;

const CODEC_MODULES: [&str; 15] = [
    "crc",
    "deflate_huff",
    "deflate",
    "gzip",
    "bzip2_dec",
    "bzip2",
    "lzma2",
    "xz",
    "archive_base",
    "tar",
    "zip",
    "rar_lzss",
    "rar",
    "compress",
    "archive",
];

const CODEC_TESTS: [&str; 2] = ["codec_archive_test", "codec_archive_bench"];

static SEQ_ID: AtomicU64 = AtomicU64::new(0);

fn next_tmp_path(tag: &str) -> PathBuf {
    let seq = SEQ_ID.fetch_add(1, Ordering::Relaxed);
    std::env::temp_dir().join(format!("zed-r9-codec-{tag}-{}-{seq}", std::process::id()))
}

fn link_entry_with_suffix(entry: &Path, suffix: &str) -> Result<String, Box<dyn Error>> {
    let ws = load_workspace_from_file(entry, &PackageConfig::default())?;
    assert!(
        !ws.has_errors(),
        "workspace load errors for {}: {:?}",
        entry.display(),
        ws.diagnostics
    );
    let mut linked = link_workspace_to_source(&ws);
    if !linked.ends_with('\n') {
        linked.push('\n');
    }
    linked.push_str(suffix);
    Ok(linked)
}

pub(crate) struct JitHost {
    unit: CompiledUnit,
    jit: JitModule,
}

impl JitHost {
    fn compile(tag: &str, linked_source: &str) -> Result<Self, Box<dyn Error>> {
        let unit = compile_source(
            &format!("{tag}.zed"),
            linked_source,
            CompileConfig::default(),
        )?;
        assert!(
            !unit.has_errors() && unit.diagnostics.is_empty(),
            "{tag} compile diagnostics:\n{}",
            unit.render_diagnostics(zed_driver::DiagFormat::Plain)
        );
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

    fn call_int(
        &self,
        name: &str,
        args: &[&OwnedWord],
        rt: &mut RtContext,
    ) -> Result<i64, Box<dyn Error>> {
        let sym = self
            .unit
            .interner
            .get(name)
            .ok_or_else(|| format!("missing `{name}`"))?;
        let out = self.jit.call_by_name_owned(sym, rt, args)?;
        let val = word_to_kernel(rt, out.as_ref(&rt.heap)?)?;
        rt.heap.release(out).map_err(|e| format!("{e:?}"))?;
        match &val {
            Value::Int(n) => n
                .to_i64()
                .ok_or_else(|| format!("{name}: int out of range").into()),
            other => Err(format!("{name}: expected Int, got {other:?}").into()),
        }
    }

    fn call_bytes(
        &self,
        name: &str,
        args: &[&OwnedWord],
        rt: &mut RtContext,
    ) -> Result<Vec<u8>, Box<dyn Error>> {
        let sym = self
            .unit
            .interner
            .get(name)
            .ok_or_else(|| format!("missing `{name}`"))?;
        let out = self.jit.call_by_name_owned(sym, rt, args)?;
        let val = word_to_kernel(rt, out.as_ref(&rt.heap)?)?;
        rt.heap.release(out).map_err(|e| format!("{e:?}"))?;
        match &val {
            Value::Tuple(items) => {
                let mut res = Vec::with_capacity(items.len());
                for item in items {
                    match item {
                        Value::Int(n) => {
                            let v = n.to_i64().ok_or("byte int out of range")?;
                            if !(0..=255).contains(&v) {
                                return Err(format!("{name}: sentinel or non-byte `{v}`").into());
                            }
                            res.push(u8::try_from(v)?);
                        }
                        other => {
                            return Err(format!("{name}: expected byte int, got {other:?}").into());
                        }
                    }
                }
                Ok(res)
            }
            other => Err(format!("{name}: expected byte array, got {other:?}").into()),
        }
    }
}

pub(crate) fn alloc_byte_array(
    rt: &mut RtContext,
    bytes: &[u8],
) -> Result<OwnedWord, Box<dyn Error>> {
    let mut elems = Vec::with_capacity(bytes.len());
    for &b in bytes {
        elems.push(OwnedWord::from_scalar(Word::int(i64::from(b)))?);
    }
    let refs: Vec<&OwnedWord> = elems.iter().collect();
    let arr = rt
        .heap
        .alloc_array_owned(&refs)
        .map_err(|e| format!("{e:?}"))?;
    for w in elems {
        rt.heap.release(w).map_err(|e| format!("{e:?}"))?;
    }
    Ok(arr)
}

fn verify_4way_and_elf(
    tag: &str,
    linked_source: &str,
    expected: &str,
) -> Result<u64, Box<dyn Error>> {
    let rep = verify_differential(tag, linked_source, &OracleConfig::default())?;
    assert_eq!(
        rep.kernel_canonical, rep.jit_pre_pe_canonical,
        "{tag}: kernel != pre-PE"
    );
    assert_eq!(
        rep.jit_pre_pe_canonical, rep.jit_post_pe_canonical,
        "{tag}: pre-PE != post-PE"
    );
    assert_eq!(
        rep.jit_post_pe_canonical, rep.aot_canonical,
        "{tag}: post-PE != AOT"
    );
    assert_eq!(rep.aot_canonical, expected, "{tag}: canonical mismatch");
    assert!(
        rep.max_check_executions <= 1,
        "{tag}: duplicate checker {}",
        rep.max_check_executions
    );
    assert!(
        rep.aot_size_bytes < MAX_STANDALONE_AOT_BYTES,
        "{tag}: ELF >= {MAX_STANDALONE_AOT_BYTES} B"
    );

    let unit = compile_source(
        &format!("{tag}.zed"),
        linked_source,
        CompileConfig::default(),
    )?;
    assert!(
        !unit.has_errors() && unit.diagnostics.is_empty(),
        "{tag} diagnostics:\n{}",
        unit.render_diagnostics(zed_driver::DiagFormat::Plain)
    );
    let out_path = next_tmp_path(&format!("elf-{tag}"));
    let mut cfg = BuildConfig::new(out_path.clone());
    cfg.opt_level = OptLevel::Speed;
    cfg.enable_proof_opts = true;
    cfg.strip = true;
    cfg.emit_dwarf = false;
    let built = build_aot(&unit, &cfg)?;
    let bytes = fs::read(&out_path)?;
    let _ = fs::remove_file(&out_path);
    audit_stripped_elf_bytes(tag, &bytes, built.binary.size_bytes)?;
    Ok(built.binary.size_bytes)
}

#[test]
fn r9_codec_modules_loc_format_zero_compiler_deps_pure_caps_and_hygiene() -> TestRes {
    let libzed = discover_libzed_root()?;
    let mut paths = Vec::new();
    for m in CODEC_MODULES {
        paths.push((format!("src/codec/{m}.zed"), true));
    }
    for t in CODEC_TESTS {
        paths.push((format!("tests/{t}.zed"), false));
    }
    for (rel, is_src) in &paths {
        let text = fs::read_to_string(libzed.join(rel))?;
        let loc = text.lines().count();
        assert!(loc <= 500, "{rel} exceeds 500 LOC budget ({loc})");
        if let Some(hit) = find_hygiene_violation(&text) {
            return Err(format!("{rel}: hygiene violation `{hit}`").into());
        }
        for line in text.lines() {
            let trimmed = line.trim();
            if trimmed.starts_with("import ") {
                assert!(
                    !trimmed.contains("compiler")
                        && !trimmed.contains("tooling")
                        && !trimmed.contains("backend"),
                    "{rel}: forbidden compiler/tooling/backend import `{trimmed}`"
                );
                if *is_src {
                    assert!(
                        !trimmed.contains("src.sys.fs")
                            && !trimmed.contains("src.sys.proc")
                            && !trimmed.contains("src.text.log")
                            && !trimmed.contains("src.fs")
                            && !trimmed.contains("src.proc")
                            && !trimmed.contains("src.log"),
                        "{rel}: pure codec module must not import capability I/O `{trimmed}`"
                    );
                }
            }
        }
        let mut i1 = Interner::new();
        let parsed = parse_module(FileId(0), &text, &mut i1);
        assert!(parsed.errors.is_empty(), "{rel} parse: {:?}", parsed.errors);
        let fmt1 = format_module(&parsed.arena, &i1, &parsed.top_decls);
        let mut i2 = Interner::new();
        let parsed2 = parse_module(FileId(1), &fmt1, &mut i2);
        assert!(
            parsed2.errors.is_empty(),
            "{rel} fmt parse: {:?}",
            parsed2.errors
        );
        assert_eq!(fmt1, format_module(&parsed2.arena, &i2, &parsed2.top_decls));
    }

    let ws = load_workspace_from_file(
        &libzed.join("tests/codec_archive_test.zed"),
        &PackageConfig::default(),
    )?;
    assert!(!ws.has_errors(), "workspace errors: {:?}", ws.diagnostics);
    let manifest = ws.manifest.as_ref().ok_or("missing zed.manifest")?;
    for m in CODEC_MODULES {
        let caps = manifest.granted_for_unit(&["src".to_owned(), "codec".to_owned(), m.to_owned()]);
        assert!(
            caps.is_empty(),
            "src.codec.{m} must have PortCaps = [], found {caps:?}"
        );
    }
    for m in CODEC_MODULES {
        let linked = link_entry_with_suffix(
            &libzed.join(format!("src/codec/{m}.zed")),
            "main() -> int = 1;\n",
        )?;
        let unit = compile_source(
            &format!("standalone_{m}.zed"),
            &linked,
            CompileConfig::default(),
        )?;
        assert!(
            !unit.has_errors() && unit.diagnostics.is_empty(),
            "src/codec/{m}.zed standalone diagnostics:\n{}",
            unit.render_diagnostics(zed_driver::DiagFormat::Plain)
        );
    }
    Ok(())
}

#[test]
fn r9_codec_all_integrated_jit_and_bench_smoke() -> TestRes {
    let libzed = discover_libzed_root()?;
    let linked_test = link_entry_with_suffix(
        &libzed.join("tests/codec_archive_test.zed"),
        "main() -> int = test_all_codec_archives_integrated();\n",
    )?;
    let host_t = JitHost::compile("all_codec_jit", &linked_test)?;
    let mut rt = RtContext::new(DEFAULT_STACK_LIMIT);
    let mask = host_t.call_int("main", &[], &mut rt)?;
    assert_eq!(rt.heap.live_objects(), 0, "all_codec_jit leaked objects");
    assert_eq!(
        mask, 511,
        "expected all 9 codec suites passing (mask 511), got {mask}"
    );

    let bench_smoke = concat!(
        "main() -> int = {\n",
        "    local p = bench_payload_build_fixture(128);\n",
        "    local es = bench_entries_build_fixture(8);\n",
        "    local a = bench_gzip_roundtrip_linear(p);\n",
        "    local b = bench_bzip2_xz_roundtrip_linear(p);\n",
        "    local c = bench_containers_roundtrip_linear(es);\n",
        "    local zi = bench_zip_build_fixture(16);\n",
        "    local gz = bench_gz_build_fixture(128);\n",
        "    local pp = bench_entry_path_fixture(7);\n",
        "    local d = bench_detect_and_zip_lookup_o1(zi, gz, pp);\n",
        "    local e = bench_codec_linear_scan_neg(gz);\n",
        "    if a > 0 && b > 0 && c > 0 && d > 0 && e > 0 { 1 } else { 0 }\n",
        "};\n",
    );
    let linked_b =
        link_entry_with_suffix(&libzed.join("tests/codec_archive_bench.zed"), bench_smoke)?;
    let host_b = JitHost::compile("codec_bench_smoke", &linked_b)?;
    let ok = host_b.call_int("main", &[], &mut rt)?;
    assert_eq!(
        rt.heap.live_objects(),
        0,
        "codec_bench_smoke leaked objects"
    );
    assert_eq!(ok, 1, "one or more codec benchmark drivers returned <= 0");
    Ok(())
}

fn build_oracle_host(libzed: &Path) -> Result<JitHost, Box<dyn Error>> {
    let linked = link_entry_with_suffix(
        &libzed.join("tests/codec_archive_test.zed"),
        "main() -> int = 1;\n",
    )?;
    JitHost::compile("codec_oracle_bridge", &linked)
}

pub(crate) fn call_b2b(
    host: &JitHost,
    rt: &mut RtContext,
    name: &str,
    input: &[u8],
) -> Result<Vec<u8>, Box<dyn Error>> {
    let w = alloc_byte_array(rt, input)?;
    let res = host.call_bytes(name, &[&w], rt);
    rt.heap.release(w).map_err(|e| format!("{e:?}"))?;
    assert_eq!(rt.heap.live_objects(), 0, "{name} leaked objects");
    res
}

pub(crate) fn call_find(
    host: &JitHost,
    rt: &mut RtContext,
    raw: &[u8],
    path: &[u8],
) -> Result<Vec<u8>, Box<dyn Error>> {
    let wr = alloc_byte_array(rt, raw)?;
    let wp = alloc_byte_array(rt, path)?;
    let res = host.call_bytes("jit_arch_find", &[&wr, &wp], rt);
    rt.heap.release(wr).map_err(|e| format!("{e:?}"))?;
    rt.heap.release(wp).map_err(|e| format!("{e:?}"))?;
    assert_eq!(rt.heap.live_objects(), 0, "jit_arch_find leaked objects");
    res
}

pub(crate) fn call_pack2(
    host: &JitHost,
    rt: &mut RtContext,
    name: &str,
    path: &[u8],
    data: &[u8],
) -> Result<Vec<u8>, Box<dyn Error>> {
    let wp = alloc_byte_array(rt, path)?;
    let wd = alloc_byte_array(rt, data)?;
    let res = host.call_bytes(name, &[&wp, &wd], rt);
    rt.heap.release(wp).map_err(|e| format!("{e:?}"))?;
    rt.heap.release(wd).map_err(|e| format!("{e:?}"))?;
    assert_eq!(rt.heap.live_objects(), 0, "{name} leaked objects");
    res
}

fn verify_stream_codecs_with_host(host: &JitHost, rt: &mut RtContext) -> TestRes {
    let mut payload = Vec::new();
    for i in 0..900usize {
        payload.push(if i % 19 < 12 {
            b'A' + (i % 7) as u8
        } else {
            (i * 37 % 251) as u8
        });
    }
    let part_b = b"second-member-stream-0123456789\x00\xff\x7f".to_vec();
    let mut concat_plain = payload.clone();
    concat_plain.extend_from_slice(&part_b);

    // 1. GZIP bidirectional (single, empty, multi-member concat, FNAME header).
    let gz_host = run_cmd_pipe("/usr/bin/gzip", &["-c"], &payload)?;
    assert_eq!(call_b2b(host, rt, "jit_gz_dec", &gz_host)?, payload);
    let gz_empty = run_cmd_pipe("/usr/bin/gzip", &["-c"], &[])?;
    assert!(call_b2b(host, rt, "jit_gz_dec", &gz_empty)?.is_empty());
    let mut gz_multi = gz_host.clone();
    gz_multi.extend_from_slice(&run_cmd_pipe("/usr/bin/gzip", &["-c"], &part_b)?);
    assert_eq!(call_b2b(host, rt, "jit_gz_dec", &gz_multi)?, concat_plain);
    let gz_zed = call_b2b(host, rt, "jit_gz_enc", &payload)?;
    assert_eq!(run_cmd_pipe("/usr/bin/gunzip", &["-c"], &gz_zed)?, payload);
    let gz_zed_empty = call_b2b(host, rt, "jit_gz_enc", &[])?;
    assert!(run_cmd_pipe("/usr/bin/gunzip", &["-c"], &gz_zed_empty)?.is_empty());

    // 2. BZIP2 bidirectional (-1, -9, empty, uniform single-byte, multi-stream, 2.5 KB multi-chunk).
    for level in ["-1", "-9"] {
        let bz_host = run_cmd_pipe("/usr/bin/bzip2", &[level, "-c"], &payload)?;
        assert_eq!(call_b2b(host, rt, "jit_bz2_dec", &bz_host)?, payload);
    }
    let mut bz_multi = run_cmd_pipe("/usr/bin/bzip2", &["-1", "-c"], &payload)?;
    bz_multi.extend_from_slice(&run_cmd_pipe("/usr/bin/bzip2", &["-9", "-c"], &part_b)?);
    assert_eq!(call_b2b(host, rt, "jit_bz2_dec", &bz_multi)?, concat_plain);
    let big_bz: Vec<u8> = (0..2500usize).map(|i| b'a' + (i % 13) as u8).collect();
    for sample in [Vec::new(), b"aaaaa".to_vec(), payload.clone(), big_bz] {
        let bz_zed = call_b2b(host, rt, "jit_bz2_enc", &sample)?;
        assert_eq!(run_cmd_pipe("/usr/bin/bunzip2", &["-c"], &bz_zed)?, sample);
    }

    // 3. XZ / LZMA2 bidirectional (-1, -6 real LZMA1 range-coded chunks, empty, multi-stream).
    for level in ["-1", "-6"] {
        let xz_host = run_cmd_pipe("/usr/bin/xz", &[level, "-c"], &payload)?;
        assert_eq!(call_b2b(host, rt, "jit_xz_dec", &xz_host)?, payload);
    }
    let mut xz_multi = run_cmd_pipe("/usr/bin/xz", &["-1", "-c"], &payload)?;
    xz_multi.extend_from_slice(&run_cmd_pipe("/usr/bin/xz", &["-6", "-c"], &part_b)?);
    assert_eq!(call_b2b(host, rt, "jit_xz_dec", &xz_multi)?, concat_plain);
    for sample in [Vec::new(), payload.clone()] {
        let xz_zed = call_b2b(host, rt, "jit_xz_enc", &sample)?;
        assert_eq!(run_cmd_pipe("/usr/bin/unxz", &["-c"], &xz_zed)?, sample);
    }
    Ok(())
}

fn verify_containers_with_host(host: &JitHost, rt: &mut RtContext) -> TestRes {
    let dir = next_tmp_path("oracle-dir");
    fs::create_dir_all(&dir)?;
    let long_name = format!("deep/{}.txt", "a".repeat(108));
    let long_path = dir.join(&long_name);
    if let Some(parent) = long_path.parent() {
        fs::create_dir_all(parent)?;
    }
    let body =
        b"pure-zed-container-interop-payload-0123456789-repeated-repeated-repeated!".to_vec();
    fs::write(dir.join("hello.txt"), &body)?;
    fs::write(&long_path, b"longname-content")?;

    // Host tar -> Pure-Zed (ustar, GNU longname, PAX, .tar.gz, .tar.bz2, .tar.xz).
    for flag in ["-cf", "-czf", "-cjf", "-cJf"] {
        let tar_bytes = run_cmd_pipe(
            "/usr/bin/tar",
            &[
                flag,
                "-",
                "-C",
                dir.to_str().ok_or("utf8 dir")?,
                "hello.txt",
                &long_name,
            ],
            &[],
        )?;
        assert_eq!(call_find(host, rt, &tar_bytes, b"hello.txt")?, body);
        assert_eq!(
            call_find(host, rt, &tar_bytes, long_name.as_bytes())?,
            b"longname-content"
        );
    }
    let pax_tar = run_cmd_pipe(
        "/usr/bin/tar",
        &[
            "--format=posix",
            "-cf",
            "-",
            "-C",
            dir.to_str().ok_or("utf8 dir")?,
            "hello.txt",
        ],
        &[],
    )?;
    assert_eq!(call_find(host, rt, &pax_tar, b"hello.txt")?, body);

    // Pure-Zed tar + tar.{gz,bz2,xz} -> Host tar.
    let z_tar = call_pack2(host, rt, "jit_tar_pack_one", long_name.as_bytes(), &body)?;
    assert_eq!(
        run_cmd_pipe("/usr/bin/tar", &["-xOf", "-", &long_name], &z_tar)?,
        body
    );
    for (comp_id, flag) in [(1i64, "-xOzf"), (2i64, "-xOjf"), (3i64, "-xOJf")] {
        let wk = OwnedWord::from_scalar(Word::int(comp_id))?;
        let wp = alloc_byte_array(rt, b"sub/item.txt")?;
        let wd = alloc_byte_array(rt, &body)?;
        let raw = host.call_bytes("jit_tar_wrap_pack", &[&wk, &wp, &wd], rt)?;
        for w in [wk, wp, wd] {
            rt.heap.release(w).map_err(|e| format!("{e:?}"))?;
        }
        assert_eq!(rt.heap.live_objects(), 0);
        assert_eq!(
            run_cmd_pipe("/usr/bin/tar", &[flag, "-", "sub/item.txt"], &raw)?,
            body
        );
    }
    verify_zip_with_host(host, rt, &dir, &body)?;
    let _ = fs::remove_dir_all(&dir);
    Ok(())
}

fn verify_zip_with_host(host: &JitHost, rt: &mut RtContext, dir: &Path, body: &[u8]) -> TestRes {
    // Host zip (-0 stored, -9 deflate, streaming bit-3 data descriptor) -> Pure-Zed.
    for lvl in ["-0", "-9"] {
        let zf = next_tmp_path(&format!("host-zip{lvl}")).with_extension("zip");
        let st = Command::new("/usr/bin/zip")
            .current_dir(dir)
            .args(["-q", lvl, zf.to_str().ok_or("utf8 zip")?, "hello.txt"])
            .status()?;
        assert!(st.success(), "host zip {lvl} failed");
        let zbytes = fs::read(&zf)?;
        let _ = fs::remove_file(&zf);
        assert_eq!(call_find(host, rt, &zbytes, b"hello.txt")?, body);
    }
    let z_stream = Command::new("/usr/bin/zip")
        .current_dir(dir)
        .args(["-q", "-", "hello.txt"])
        .output()?;
    assert!(z_stream.status.success(), "host streaming zip failed");
    assert_eq!(call_find(host, rt, &z_stream.stdout, b"hello.txt")?, body);

    // Pure-Zed zip (stored + deflate) -> Host unzip.
    for def_flag in [0i64, 1i64] {
        let wp = alloc_byte_array(rt, b"dir/note.txt")?;
        let wd = alloc_byte_array(rt, body)?;
        let wf = OwnedWord::from_scalar(Word::int(def_flag))?;
        let raw = host.call_bytes("jit_zip_pack_one", &[&wp, &wd, &wf], rt)?;
        for w in [wp, wd, wf] {
            rt.heap.release(w).map_err(|e| format!("{e:?}"))?;
        }
        assert_eq!(rt.heap.live_objects(), 0);
        let zf = next_tmp_path("zed-zip").with_extension("zip");
        fs::write(&zf, &raw)?;
        let extracted = run_cmd_pipe(
            "/usr/bin/unzip",
            &["-p", zf.to_str().ok_or("utf8")?, "dir/note.txt"],
            &[],
        )?;
        let _ = fs::remove_file(&zf);
        assert_eq!(extracted, body);
    }
    Ok(())
}

#[test]
fn r9_codec_bidirectional_host_tool_differential_oracle() -> TestRes {
    let libzed = discover_libzed_root()?;
    let host = build_oracle_host(&libzed)?;
    let mut rt = RtContext::new(DEFAULT_STACK_LIMIT);
    verify_stream_codecs_with_host(&host, &mut rt)?;
    verify_containers_with_host(&host, &mut rt)?;
    Ok(())
}

#[test]
fn r9_codec_rar4_rar5_and_fail_closed_security_suite() -> TestRes {
    let libzed = discover_libzed_root()?;
    let host = build_oracle_host(&libzed)?;
    let mut rt = RtContext::new(DEFAULT_STACK_LIMIT);

    // 1. Authentic RAR4 stored extraction + ARCH_RAR4 (3) magic detection.
    let r4_ok = build_rar4_archive(b"docs/rar4.txt", b"authentic-rar4-bytes", 0x8000, 0x30);
    let wr4 = alloc_byte_array(&mut rt, &r4_ok)?;
    let det = host.call_int("jit_detect_arch", &[&wr4], &mut rt)?;
    rt.heap.release(wr4).map_err(|e| format!("{e:?}"))?;
    assert_eq!(det, 3, "expected ARCH_RAR4 (3), got {det}");
    assert_eq!(
        call_find(&host, &mut rt, &r4_ok, b"docs/rar4.txt")?,
        b"authentic-rar4-bytes"
    );

    // 2. Fail-closed RAR4 & RAR5 negative cases (0 false accepts).
    let mut r4_tamper = r4_ok.clone();
    let t_idx = r4_tamper.len() - 10;
    r4_tamper[t_idx] ^= 0xFF;
    let cases: Vec<(Vec<u8>, i64, &str)> = vec![
        (
            build_rar4_archive(b"enc.txt", b"abc", 0x8004, 0x30),
            -5,
            "rar4 encrypted",
        ),
        (
            build_rar4_archive(b"m33.txt", b"abc", 0x8000, 0x33),
            -4,
            "rar4 method 0x33",
        ),
        (
            build_rar4_archive(b"../etc/passwd", b"abc", 0x8000, 0x30),
            -14,
            "rar4 traversal",
        ),
        (
            build_rar4_archive(b"/etc/passwd", b"abc", 0x8000, 0x30),
            -14,
            "rar4 abs path",
        ),
        (r4_tamper, -13, "rar4 tamper"),
        (build_rar5_encrypted_archive(), -5, "rar5 encrypted"),
        (
            build_rar5_with_comp_info(6 << 7),
            -4,
            "rar5 reserved method 6",
        ),
        (build_rar5_with_comp_info(64), -4, "rar5 solid archive"),
    ];
    for (raw, want, label) in cases {
        let w = alloc_byte_array(&mut rt, &raw)?;
        let code = host.call_int("jit_arch_err", &[&w], &mut rt)?;
        rt.heap.release(w).map_err(|e| format!("{e:?}"))?;
        assert_eq!(code, want, "{label}: expected {want}, got {code}");
    }

    // 3. Fail-closed encrypted ZIP & host-compressed zip-bombs.
    verify_zip_enc_and_bombs(&host, &mut rt)?;
    assert_eq!(rt.heap.live_objects(), 0, "security suite leaked objects");
    Ok(())
}

fn verify_zip_enc_and_bombs(host: &JitHost, rt: &mut RtContext) -> TestRes {
    let wzp = alloc_byte_array(rt, b"a.txt")?;
    let wzd = alloc_byte_array(rt, b"hi")?;
    let wzf = OwnedWord::from_scalar(Word::int(0))?;
    let mut z_enc = host.call_bytes("jit_zip_pack_one", &[&wzp, &wzd, &wzf], rt)?;
    for w in [wzp, wzd, wzf] {
        rt.heap.release(w).map_err(|e| format!("{e:?}"))?;
    }
    let cdir_pos = z_enc
        .windows(4)
        .position(|w| w == b"PK\x01\x02")
        .ok_or("missing CD")?;
    z_enc[cdir_pos + 8] |= 1;
    let wze = alloc_byte_array(rt, &z_enc)?;
    assert_eq!(
        host.call_int("jit_arch_err", &[&wze], rt)?,
        -5,
        "zip encrypted"
    );
    rt.heap.release(wze).map_err(|e| format!("{e:?}"))?;

    let bomb_plain = vec![b'Z'; 4096];
    let w_mo = OwnedWord::from_scalar(Word::int(512))?;
    let w_mr = OwnedWord::from_scalar(Word::int(5))?;
    let w_big = OwnedWord::from_scalar(Word::int(65536))?;
    for (prog, args, fn_name) in [
        ("/usr/bin/gzip", &["-9", "-c"][..], "jit_gz_dec_lim"),
        ("/usr/bin/bzip2", &["-9", "-c"][..], "jit_bz2_dec_lim"),
        ("/usr/bin/xz", &["-6", "-c"][..], "jit_xz_dec_lim"),
    ] {
        let compressed = run_cmd_pipe(prog, args, &bomb_plain)?;
        let wc = alloc_byte_array(rt, &compressed)?;
        assert_eq!(
            host.call_int(fn_name, &[&wc, &w_mo, &w_big], rt)?,
            -4,
            "{fn_name} max_out"
        );
        assert_eq!(
            host.call_int(fn_name, &[&wc, &w_big, &w_mr], rt)?,
            -4,
            "{fn_name} max_ratio"
        );
        rt.heap.release(wc).map_err(|e| format!("{e:?}"))?;
    }
    for w in [w_mo, w_mr, w_big] {
        rt.heap.release(w).map_err(|e| format!("{e:?}"))?;
    }
    Ok(())
}

fn verify_kernel_and_jit_parity(tag: &str, linked_source: &str, expected: &str) -> TestRes {
    let mut unit = compile_source(
        &format!("{tag}.zed"),
        linked_source,
        CompileConfig::default(),
    )?;
    assert!(
        !unit.has_errors() && unit.diagnostics.is_empty(),
        "{tag} compile diagnostics:\n{}",
        unit.render_diagnostics(zed_driver::DiagFormat::Plain)
    );
    let main_sym = unit.interner.get("main").ok_or("missing main")?;
    let elab = unit
        .staged
        .elaborated
        .as_ref()
        .ok_or("missing elaborated kernel")?;
    let k_val = elab.kernel.eval_call(main_sym, &[], &mut unit.interner)?;
    let k_canon = match &k_val {
        Value::Int(n) => format!("int:{n}"),
        other => return Err(format!("{tag}: unexpected kernel value {other:?}").into()),
    };
    let pre_cfg = RunConfig {
        use_residual: false,
        opt_level: OptLevel::Speed,
        enable_proof_opts: true,
        ..RunConfig::default()
    };
    let post_cfg = RunConfig {
        use_residual: true,
        ..pre_cfg.clone()
    };
    let pre_out = run_jit(&unit, &pre_cfg, None)?;
    let post_out = run_jit(&unit, &post_cfg, None)?;
    assert_eq!(k_canon, pre_out.canonical, "{tag}: kernel != pre-PE JIT");
    assert_eq!(
        pre_out.canonical, post_out.canonical,
        "{tag}: pre-PE JIT != post-PE JIT"
    );
    assert_eq!(
        post_out.canonical, expected,
        "{tag}: unexpected canonical result"
    );
    Ok(())
}

#[test]
fn r9_codec_4way_differential_parity_and_stripped_elf_audit() -> TestRes {
    let libzed = discover_libzed_root()?;
    let mut summary = Vec::new();
    for (tag, rel, main_src, want) in FOUR_WAY_CASES {
        let linked = link_entry_with_suffix(&libzed.join(rel), main_src)?;
        let sz = verify_4way_and_elf(tag, &linked, want)?;
        summary.push(format!("{tag}={sz} B"));
    }
    let pipe_src = link_entry_with_suffix(
        &libzed.join("src/codec/compress.zed"),
        r#"main() -> int = {
    local msg = [90, 69, 68, 45, 80, 73, 80, 69];
    local p = comp_then(COMP_GZIP(), COMP_XZ());
    match comp_pipeline_encode(p, msg) {
        #unsupportedCompression -> -1,
        enc -> match comp_pipeline_decode(p, enc, 4096, 100) {
            #unsupportedCompression -> -2, #badGzip -> -3, #badBzip2 -> -4, #badXz -> -5,
            #badDeflate -> -6, #corruptChecksum -> -7, #limitExceeded -> -8,
            out -> 800 + detect_compression(enc) * 10 + out.len
        }
    }
};
"#,
    )?;
    verify_kernel_and_jit_parity("compress_facade_3way", &pipe_src, "int:818")?;
    let arch_src = link_entry_with_suffix(
        &libzed.join("tests/codec_archive_test.zed"),
        "main() -> int = if test_codec_archive_facade() { 901 } else { 0 };\n",
    )?;
    verify_kernel_and_jit_parity("archive_facade_3way", &arch_src, "int:901")?;
    println!(
        "[r9_libzed_compression] 8/8 4-way stripped ELFs (0 compiler syms, 0 rpaths, < {MAX_STANDALONE_AOT_BYTES} B) + 2/2 facade 3-way: {}",
        summary.join(", ")
    );
    Ok(())
}

#[test]
fn r9_codec_hardening_regressions() -> TestRes {
    let libzed = discover_libzed_root()?;
    let host = build_oracle_host(&libzed)?;
    let mut rt = RtContext::new(DEFAULT_STACK_LIMIT);
    hardening::run_all_hardening_regressions(&host, &mut rt)?;
    assert_eq!(
        rt.heap.live_objects(),
        0,
        "hardening regressions leaked objects"
    );
    Ok(())
}
