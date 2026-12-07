//! Regression tests for `PB19` Worker C (`P1-3`, `P1-5`, `P1-7`):
//! - `P1-3`: Windows drive-letter normalization after `.` / empty segment stripping across Rust,
//!   Zed `arc_normalize_path`, TAR, ZIP, and RAR5
//! - `P1-5`: last-entry-wins and colliding-name correctness for Rust & Zed `ArchiveIndex`
//! - `P1-7`: full `0..len` truncation sweep for TAR, ZIP, gzip, and RAR5 comparing Zed vs Rust error class

#![forbid(unsafe_code)]

use std::error::Error;
use std::fs;
use std::path::Path;

use zed_codegen::{JitConfig, JitModule, OptLevel};
use zed_driver::{CompileConfig, CompiledUnit, DiagFormat, compile_source};
use zed_intern::SymId;
use zed_rt::codec_archive::{
    ArchiveEntry, ArchiveError, ArchiveIndex, ArchiveLimits, RarMethod, ZipMethod, crc32_ieee,
    gzip_decode, gzip_encode, normalize_archive_path, rar_decode, rar5_encode, tar_decode_raw,
    tar_encode, zip_decode, zip_encode,
};
use zed_rt::{DEFAULT_STACK_LIMIT, OwnedWord, RtContext};

type TestRes = Result<(), Box<dyn Error>>;

const ARCHIVE_ZED_MODULES: &[&str] = &[
    "zed/bootstrap_full/rt/codec_archive.zed",
    "zed/bootstrap_full/rt/codec_archive/crc_deflate.zed",
    "zed/bootstrap_full/rt/codec_archive/gzip_dec.zed",
    "zed/bootstrap_full/rt/codec_archive/deflate_enc.zed",
    "zed/bootstrap_full/rt/codec_archive/bzip2.zed",
    "zed/bootstrap_full/rt/codec_archive/bzip2_enc.zed",
    "zed/bootstrap_full/rt/codec_archive/lzma2.zed",
    "zed/bootstrap_full/rt/codec_archive/xz.zed",
    "zed/bootstrap_full/rt/codec_archive/tar.zed",
    "zed/bootstrap_full/rt/codec_archive/zip.zed",
    "zed/bootstrap_full/rt/codec_archive/rar.zed",
    "zed/bootstrap_full/rt/codec_archive/zip_deflate.zed",
    "zed/bootstrap_full/rt/codec_archive/zip_enc_deflate.zed",
    "zed/bootstrap_full/rt/codec_archive/wrap.zed",
];

struct CompiledJit {
    unit: CompiledUnit,
    jit: JitModule,
}

impl CompiledJit {
    fn compile(name: &str, src: &str) -> Result<Self, Box<dyn Error>> {
        let unit = compile_source(name, src, CompileConfig::default())?;
        assert!(
            !unit.has_errors(),
            "compile errors in `{name}`:\n{}",
            unit.render_diagnostics(DiagFormat::Plain)
        );
        let elab = unit.elaborated().ok_or("missing elaborated module")?;
        let jit = JitModule::compile(
            &elab.module,
            &elab.rc_plan,
            JitConfig {
                atoms: unit.atoms,
                opt_level: OptLevel::Speed,
                ..JitConfig::default()
            },
        )?;
        Ok(Self { unit, jit })
    }

    fn sym(&self, name: &str) -> Result<SymId, Box<dyn Error>> {
        self.unit
            .interner
            .get(name)
            .ok_or_else(|| format!("missing Zed symbol `{name}`").into())
    }
}

fn load_merged(rels: &[&str], trailer: &str) -> Result<String, Box<dyn Error>> {
    let root = Path::new(env!("CARGO_MANIFEST_DIR")).join("../..");
    let mut out = String::new();
    for rel in rels {
        out.push_str(&fs::read_to_string(root.join(rel))?);
        out.push('\n');
    }
    out.push_str(trailer);
    out.push('\n');
    Ok(out)
}

fn fresh_ctx() -> RtContext {
    RtContext::new(DEFAULT_STACK_LIMIT)
}

fn bytes_to_pvec(ctx: &mut RtContext, data: &[u8]) -> Result<OwnedWord, Box<dyn Error>> {
    let words: Vec<OwnedWord> = data.iter().map(|&b| OwnedWord::int(i64::from(b))).collect();
    let refs: Vec<&OwnedWord> = words.iter().collect();
    Ok(ctx.heap.alloc_pvec_owned(&refs)?)
}

fn vec_bytes_to_pvec(ctx: &mut RtContext, items: &[&[u8]]) -> Result<OwnedWord, Box<dyn Error>> {
    let mut owned = Vec::with_capacity(items.len());
    for item in items {
        owned.push(bytes_to_pvec(ctx, item)?);
    }
    let refs: Vec<&OwnedWord> = owned.iter().collect();
    let res = ctx.heap.alloc_pvec_owned(&refs)?;
    for w in owned {
        ctx.heap.release(w)?;
    }
    Ok(res)
}

fn pvec_to_ints(ctx: &RtContext, word: &OwnedWord) -> Result<Vec<i64>, Box<dyn Error>> {
    let items = ctx.heap.inspect_pvec_items(word.as_ref(&ctx.heap)?)?;
    let mut out = Vec::with_capacity(items.len());
    for item in items {
        out.push(item.as_int().ok_or("expected int in Vec(int)")?);
    }
    Ok(out)
}

fn call_err_bytes_tuple(
    jit: &CompiledJit,
    fn_name: &str,
    ctx: &mut RtContext,
    args: &[&OwnedWord],
) -> Result<(i64, Vec<u8>), Box<dyn Error>> {
    let sym = jit.sym(fn_name)?;
    let out = jit.jit.call_by_name_owned(sym, ctx, args)?;
    let tup = ctx.heap.inspect_tuple_items(out.as_ref(&ctx.heap)?)?;
    let err = tup[0].as_int().ok_or("missing err")?;
    let items = ctx.heap.inspect_pvec_items(tup[1])?;
    let mut bytes = Vec::with_capacity(items.len());
    for it in items {
        bytes.push(u8::try_from(it.as_int().ok_or("byte int")?)?);
    }
    ctx.heap.release(out)?;
    Ok((err, bytes))
}

fn call_err_cnt_bytes_triple(
    jit: &CompiledJit,
    fn_name: &str,
    ctx: &mut RtContext,
    args: &[&OwnedWord],
) -> Result<(i64, i64, Vec<u8>), Box<dyn Error>> {
    let sym = jit.sym(fn_name)?;
    let out = jit.jit.call_by_name_owned(sym, ctx, args)?;
    let tup = ctx.heap.inspect_tuple_items(out.as_ref(&ctx.heap)?)?;
    let err = tup[0].as_int().ok_or("missing err")?;
    let cnt = tup[1].as_int().ok_or("missing cnt")?;
    let items = ctx.heap.inspect_pvec_items(tup[2])?;
    let mut bytes = Vec::with_capacity(items.len());
    for it in items {
        bytes.push(u8::try_from(it.as_int().ok_or("byte int")?)?);
    }
    ctx.heap.release(out)?;
    Ok((err, cnt, bytes))
}

const B19_ARC_DRIVER: &str = r#"
b19_norm(raw: Vec(int)) -> (int, Vec(int)) = {
    local r = arc_normalize_path(raw);
    (r.err, r.path)
};

b19_tar_dec(blob: Vec(int)) -> (int, int, Vec(int)) = {
    local empty: Vec(int) = [];
    local r = arc_tar_decode_raw(blob, 1048576, 64, 100);
    local dflt = ArcTarEntry(path: empty, kind: 0, data_start: 0, data_len: 0, data: empty);
    local out = if r.entries.len > 0 { (r.entries[0] else #outOfBounds -> dflt).data } else { empty };
    (r.err, r.entries.len, out)
};

b19_zip_dec(blob: Vec(int)) -> (int, int, Vec(int)) = {
    local empty: Vec(int) = [];
    local r = arc_zip_decode(blob, 1048576, 64, 100);
    local dflt = ArcZipEntry(path: empty, kind: 0, data: empty);
    local out = if r.entries.len > 0 { (r.entries[0] else #outOfBounds -> dflt).data } else { empty };
    (r.err, r.entries.len, out)
};

b19_rar_dec(blob: Vec(int)) -> (int, int, Vec(int)) = {
    local empty: Vec(int) = [];
    local r = arc_rar_decode(blob, 1048576, 64, 100);
    local dflt = ArcRarEntry(path: empty, kind: 0, data: empty);
    local out = if r.entries.len > 0 { (r.entries[0] else #outOfBounds -> dflt).data } else { empty };
    (r.err, r.entries.len, out)
};

b19_gzip_dec(blob: Vec(int)) -> (int, Vec(int)) = {
    local r = arc_cd_gzip_decode(blob, 1048576, 100);
    (r.err, r.out)
};

b19_index_last_wins(paths: Vec(Vec(int)), q: Vec(int), q_miss: Vec(int)) -> Vec(int) = {
    local idx = arc_index_build(paths);
    [arc_index_lookup_o1(idx, q), arc_index_lookup_o1(idx, q_miss)]
};

main() -> int = 0;
"#;

fn build_tar_single(name: &[u8], body: &[u8]) -> Vec<u8> {
    let mut hdr = [0u8; 512];
    hdr[..name.len()].copy_from_slice(name);
    hdr[124..136].copy_from_slice(format!("{:011o}\0", body.len()).as_bytes());
    hdr[156] = b'0';
    hdr[257..262].copy_from_slice(b"ustar");
    hdr[148..156].fill(b' ');
    let sum: u32 = hdr.iter().map(|&b| u32::from(b)).sum();
    hdr[148..156].copy_from_slice(format!("{sum:06o}\0 ").as_bytes());
    let mut out = Vec::with_capacity(1536);
    out.extend_from_slice(&hdr);
    out.extend_from_slice(body);
    while !out.len().is_multiple_of(512) {
        out.push(0);
    }
    out.resize(out.len() + 1024, 0);
    out
}

fn patch_rar5_name_and_crc(
    mut raw: Vec<u8>,
    old_name: &[u8],
    new_name: &[u8],
) -> Result<Vec<u8>, Box<dyn std::error::Error>> {
    assert_eq!(old_name.len(), new_name.len());
    let pos = raw
        .windows(old_name.len())
        .position(|w| w == old_name)
        .ok_or("missing RAR5 name")?;
    raw[pos..pos + new_name.len()].copy_from_slice(new_name);
    // Walk RAR5 blocks from offset 8 and refresh every block header CRC32.
    let mut off = 8usize;
    while off + 5 <= raw.len() {
        let cs = off + 4;
        let (hsz, mut cur) = (usize::from(raw[cs] & 0x7f), cs + 1);
        assert_eq!(raw[cs] & 0x80, 0, "expected 1-byte header size vint");
        let hend = cur + hsz;
        let crc = crc32_ieee(&raw[cs..hend]);
        raw[off..off + 4].copy_from_slice(&crc.to_le_bytes());
        let htype = raw[cur];
        cur += 1;
        let hflags = raw[cur];
        cur += 1;
        if (hflags & 1) != 0 {
            while (raw[cur] & 0x80) != 0 {
                cur += 1;
            }
            cur += 1;
        }
        let mut data_sz = 0usize;
        if (hflags & 2) != 0 {
            let mut sh = 0u32;
            loop {
                let b = raw[cur];
                cur += 1;
                data_sz |= usize::from(b & 0x7f) << sh;
                if (b & 0x80) == 0 {
                    break;
                }
                sh += 7;
            }
        }
        off = hend + data_sz;
        if htype == 5 {
            break;
        }
    }
    Ok(raw)
}

fn verify_containers_and_index(jit: &CompiledJit, ctx: &mut zed_rt::RtContext) -> TestRes {
    let lim = ArchiveLimits::default();
    let tar_bad = build_tar_single(b"./C:/x", b"hi");
    assert!(matches!(
        tar_decode_raw(&tar_bad, &lim),
        Err(ArchiveError::UnsafeArchivePath { .. })
    ));
    let wt = bytes_to_pvec(ctx, &tar_bad)?;
    assert_eq!(
        call_err_cnt_bytes_triple(jit, "b19_tar_dec", ctx, &[&wt])?.0,
        7
    );
    ctx.heap.release(wt)?;

    let mut zip_bad = zip_encode(
        &[ArchiveEntry::file("abc/xy", b"hi".to_vec())],
        ZipMethod::Stored,
    )?;
    for _ in 0..2 {
        let p = zip_bad
            .windows(6)
            .position(|w| w == b"abc/xy")
            .ok_or("missing ZIP placeholder")?;
        zip_bad[p..p + 6].copy_from_slice(b"./C:/x");
    }
    assert!(matches!(
        zip_decode(&zip_bad, &lim),
        Err(ArchiveError::UnsafeArchivePath { .. })
    ));
    let wz = bytes_to_pvec(ctx, &zip_bad)?;
    assert_eq!(
        call_err_cnt_bytes_triple(jit, "b19_zip_dec", ctx, &[&wz])?.0,
        7
    );
    ctx.heap.release(wz)?;

    let rar_ok = rar5_encode(
        &[ArchiveEntry::file("abc/xy", b"hi".to_vec())],
        RarMethod::Stored,
    )?;
    let rar_bad = patch_rar5_name_and_crc(rar_ok, b"abc/xy", b"./C:/x")?;
    assert!(matches!(
        rar_decode(&rar_bad, &lim),
        Err(ArchiveError::UnsafeArchivePath { .. })
    ));
    let wr = bytes_to_pvec(ctx, &rar_bad)?;
    assert_eq!(
        call_err_cnt_bytes_triple(jit, "b19_rar_dec", ctx, &[&wr])?.0,
        7
    );
    ctx.heap.release(wr)?;

    let r_idx = ArchiveIndex::from_entries(vec![
        ArchiveEntry::file("dup.txt", b"v1".to_vec()),
        ArchiveEntry::file("other.txt", b"v2".to_vec()),
        ArchiveEntry::file("dup.txt", b"v3".to_vec()),
    ]);
    assert_eq!(r_idx.fetch("dup.txt")?.data, b"v3");
    let paths_w = vec_bytes_to_pvec(ctx, &[b"dup.txt", b"other.txt", b"dup.txt"])?;
    let q_hit = bytes_to_pvec(ctx, b"dup.txt")?;
    let q_miss = bytes_to_pvec(ctx, b"nope.txt")?;
    let idx_out = jit.jit.call_by_name_owned(
        jit.sym("b19_index_last_wins")?,
        ctx,
        &[&paths_w, &q_hit, &q_miss],
    )?;
    assert_eq!(pvec_to_ints(ctx, &idx_out)?, vec![3, 0]);
    ctx.heap.release(idx_out)?;
    ctx.heap.release(q_miss)?;
    ctx.heap.release(q_hit)?;
    ctx.heap.release(paths_w)?;
    Ok(())
}

#[test]
fn path_normalizers_reject_dot_prefixed_windows_drive_letters() -> TestRes {
    let src = load_merged(ARCHIVE_ZED_MODULES, B19_ARC_DRIVER)?;
    let jit = CompiledJit::compile("r9_b19_arc_paths", &src)?;
    let mut ctx = fresh_ctx();

    for bad in ["./C:/x", ".//C:x", "././c:"] {
        assert!(matches!(
            normalize_archive_path(bad),
            Err(ArchiveError::UnsafeArchivePath { .. })
        ));
        let w = bytes_to_pvec(&mut ctx, bad.as_bytes())?;
        assert_ne!(
            call_err_bytes_tuple(&jit, "b19_norm", &mut ctx, &[&w])?.0,
            0
        );
        ctx.heap.release(w)?;
    }
    assert_eq!(normalize_archive_path("a/C:x")?, "a/C:x");
    let w_ok = bytes_to_pvec(&mut ctx, b"a/C:x")?;
    assert_eq!(
        call_err_bytes_tuple(&jit, "b19_norm", &mut ctx, &[&w_ok])?,
        (0, b"a/C:x".to_vec())
    );
    ctx.heap.release(w_ok)?;
    verify_containers_and_index(&jit, &mut ctx)?;
    assert_eq!(ctx.heap.live_objects(), 0);
    Ok(())
}

fn rust_err_class(err: &ArchiveError) -> u8 {
    match err {
        ArchiveError::Truncated { .. } => 1,
        ArchiveError::CorruptChecksum { .. } => 2,
        ArchiveError::CorruptData { .. } | ArchiveError::UnsupportedMethod { .. } => 3,
        _ => 4,
    }
}

fn zed_arc_err_class(code: i64) -> u8 {
    match code {
        2 => 1,         // truncated
        3 => 2,         // checksum
        1 | 8 | 9 => 3, // corrupt / encrypted / unsupported
        _ => 4,
    }
}

fn zed_gz_err_class(code: i64) -> u8 {
    match code {
        2 => 1,
        3 => 2,
        1 | 6 => 3,
        _ => 4,
    }
}

fn sweep_tar_truncations(
    jit: &CompiledJit,
    ctx: &mut zed_rt::RtContext,
    body: &[u8],
    lim: &ArchiveLimits,
) -> TestRes {
    let tar_raw = tar_encode(&[ArchiveEntry::file("a.txt", body.to_vec())])?;
    for cut in 0..tar_raw.len() {
        let r_res = tar_decode_raw(&tar_raw[..cut], lim);
        let w = bytes_to_pvec(ctx, &tar_raw[..cut])?;
        let (ze, cnt, zbytes) = call_err_cnt_bytes_triple(jit, "b19_tar_dec", ctx, &[&w])?;
        ctx.heap.release(w)?;
        match r_res {
            Ok(ents) => {
                assert_eq!(
                    ze, 0,
                    "tar cut={cut} valid prefix rejected by Zed with {ze}"
                );
                assert_eq!(cnt as usize, ents.len());
                let exp = ents.first().map(|e| e.data.as_slice()).unwrap_or(&[]);
                assert_eq!(zbytes.as_slice(), exp);
            }
            Err(r_err) => {
                assert_ne!(ze, 0, "tar cut={cut} invalid prefix accepted by Zed");
                assert_eq!(
                    zed_arc_err_class(ze),
                    rust_err_class(&r_err),
                    "tar cut={cut} class mismatch: zed={ze} rust={r_err:?}"
                );
            }
        }
    }
    Ok(())
}

fn sweep_rar5_truncations(
    jit: &CompiledJit,
    ctx: &mut RtContext,
    body: &[u8],
    lim: &ArchiveLimits,
) -> TestRes {
    let rar_raw = rar5_encode(
        &[ArchiveEntry::file("a.txt", body.to_vec())],
        RarMethod::Stored,
    )?;
    let w_full = bytes_to_pvec(ctx, &rar_raw)?;
    let (ze_full, cnt_full, zbytes_full) =
        call_err_cnt_bytes_triple(jit, "b19_rar_dec", ctx, &[&w_full])?;
    ctx.heap.release(w_full)?;
    assert_eq!(ze_full, 0);
    assert_eq!(cnt_full, 1);
    assert_eq!(zbytes_full, body);
    for cut in 0..rar_raw.len() {
        let r_res = rar_decode(&rar_raw[..cut], lim);
        let w = bytes_to_pvec(ctx, &rar_raw[..cut])?;
        let (ze, _, _) = call_err_cnt_bytes_triple(jit, "b19_rar_dec", ctx, &[&w])?;
        ctx.heap.release(w)?;
        match r_res {
            Ok(_) => {
                // Zed RAR5 requires an explicit end-of-archive header (`htype == 5`) and
                // fails closed with `truncated` (2) on any prefix cut before it.
                assert_eq!(
                    ze, 2,
                    "rar5 cut={cut} missing end-of-archive header must fail closed with truncated(2)"
                );
            }
            Err(r_err) => {
                assert_ne!(ze, 0, "rar5 cut={cut} invalid prefix accepted by Zed");
                assert_eq!(
                    zed_arc_err_class(ze),
                    rust_err_class(&r_err),
                    "rar5 cut={cut}"
                );
            }
        }
    }
    Ok(())
}

#[test]
fn truncation_sweep_matches_rust_error_class_across_tar_zip_gzip_rar5() -> TestRes {
    let src = load_merged(ARCHIVE_ZED_MODULES, B19_ARC_DRIVER)?;
    let jit = CompiledJit::compile("r9_b19_arc_trunc", &src)?;
    let mut ctx = fresh_ctx();
    let lim = ArchiveLimits::default();
    let body = b"zed-truncation-sweep-payload-0123456789".to_vec();

    let gz_raw = gzip_encode(&body);
    for cut in 0..gz_raw.len() {
        let r_err = gzip_decode(&gz_raw[..cut], &lim)
            .err()
            .ok_or("expected rust gzip truncation error")?;
        let w = bytes_to_pvec(&mut ctx, &gz_raw[..cut])?;
        let (ze, _) = call_err_bytes_tuple(&jit, "b19_gzip_dec", &mut ctx, &[&w])?;
        ctx.heap.release(w)?;
        assert_ne!(ze, 0);
        assert_eq!(
            zed_gz_err_class(ze),
            rust_err_class(&r_err),
            "gzip cut={cut}"
        );
    }

    let zip_raw = zip_encode(
        &[ArchiveEntry::file("a.txt", body.clone())],
        ZipMethod::Stored,
    )?;
    for cut in 0..zip_raw.len() {
        let r_err = zip_decode(&zip_raw[..cut], &lim)
            .err()
            .ok_or("expected rust zip truncation error")?;
        let w = bytes_to_pvec(&mut ctx, &zip_raw[..cut])?;
        let (ze, _, _) = call_err_cnt_bytes_triple(&jit, "b19_zip_dec", &mut ctx, &[&w])?;
        ctx.heap.release(w)?;
        assert_ne!(ze, 0);
        assert_eq!(
            zed_arc_err_class(ze),
            rust_err_class(&r_err),
            "zip cut={cut}"
        );
    }

    sweep_rar5_truncations(&jit, &mut ctx, &body, &lim)?;
    sweep_tar_truncations(&jit, &mut ctx, &body, &lim)?;
    let _ = OwnedWord::int(0);
    assert_eq!(ctx.heap.live_objects(), 0);
    Ok(())
}
