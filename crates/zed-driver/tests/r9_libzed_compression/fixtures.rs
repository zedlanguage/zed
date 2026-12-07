#![forbid(unsafe_code)]
//! Shared fixtures, hygiene checks, RAR binary builders, ELF audits, and
//! 4-way differential test vectors for `r9_libzed_compression`.

use std::error::Error;
use std::io::Write;
use std::path::{Path, PathBuf};
use std::process::{Command, Stdio};

use zed_codegen::COMPILER_SYMBOL_DENYLIST;
use zed_codegen::ffi_call::extract_elf_rpaths;
use zed_driver::{MAX_STANDALONE_AOT_BYTES, inspect_elf64, is_elf_magic};

pub(crate) fn discover_libzed_root() -> Result<PathBuf, Box<dyn Error>> {
    if let Some(raw) = std::env::var_os("ZED_LIBZED_DIR") {
        let candidate = PathBuf::from(raw);
        if candidate.join("zed.manifest").is_file() {
            return Ok(candidate);
        }
        return Err(format!(
            "ZED_LIBZED_DIR `{}` does not contain `zed.manifest`",
            candidate.display()
        )
        .into());
    }
    let manifest_dir = Path::new(env!("CARGO_MANIFEST_DIR"));
    for rel in ["../../../libzed", "../../libzed"] {
        let candidate = manifest_dir.join(rel);
        if candidate.join("zed.manifest").is_file() {
            return Ok(candidate);
        }
    }
    Err("libzed root not found: set ZED_LIBZED_DIR or place `libzed/` beside workspace".into())
}

pub(crate) fn find_hygiene_violation(text: &str) -> Option<String> {
    let lower = text.to_ascii_lowercase();
    let sub_pairs: &[(&str, &str)] = &[
        ("/", "home/"),
        ("/", "users/"),
        ("zed-", "impl"),
        ("zed-dev-", "dag"),
        ("single source ", "of truth"),
        ("russian ", "doll"),
    ];
    for &(a, b) in sub_pairs {
        let pat = format!("{a}{b}");
        if lower.contains(&pat) {
            return Some(pat);
        }
    }
    let word_pairs: &[(&str, &str)] = &[
        ("go", "lden"),
        ("se", "am"),
        ("se", "ams"),
        ("ga", "te"),
        ("ga", "tes"),
        ("ga", "ted"),
        ("ga", "ting"),
        ("leve", "rage"),
        ("leve", "raged"),
        ("leve", "raging"),
        ("guard", "rail"),
        ("guard", "rails"),
        ("fall", "back"),
        ("open", "ai"),
        ("anth", "ropic"),
        ("clau", "de"),
        ("gemi", "ni"),
        ("cod", "ex"),
        ("op", "us"),
        ("son", "net"),
        ("fa", "ble"),
        ("car", "bon"),
        ("as", "tra"),
        ("g", "pt"),
    ];
    let banned: Vec<String> = word_pairs.iter().map(|(a, b)| format!("{a}{b}")).collect();
    for tok in lower.split(|c: char| !c.is_ascii_alphanumeric()) {
        for word in &banned {
            if tok == word {
                return Some(word.clone());
            }
        }
    }
    None
}

pub(crate) fn run_cmd_pipe(
    program: &str,
    args: &[&str],
    stdin_bytes: &[u8],
) -> Result<Vec<u8>, Box<dyn Error>> {
    let mut child = Command::new(program)
        .args(args)
        .stdin(Stdio::piped())
        .stdout(Stdio::piped())
        .stderr(Stdio::piped())
        .spawn()?;
    if let Some(mut stdin) = child.stdin.take() {
        stdin.write_all(stdin_bytes)?;
    }
    let out = child.wait_with_output()?;
    if !out.status.success() {
        return Err(format!(
            "`{program} {}` failed ({}): {}",
            args.join(" "),
            out.status,
            String::from_utf8_lossy(&out.stderr)
        )
        .into());
    }
    Ok(out.stdout)
}

pub(crate) fn audit_stripped_elf_bytes(
    tag: &str,
    bytes: &[u8],
    size_bytes: u64,
) -> Result<(), Box<dyn Error>> {
    assert!(is_elf_magic(bytes), "{tag}: invalid ELF magic");
    assert!(
        size_bytes < MAX_STANDALONE_AOT_BYTES,
        "{tag}: built ELF {size_bytes} B >= {MAX_STANDALONE_AOT_BYTES} B"
    );
    assert!(
        extract_elf_rpaths(bytes)?.is_empty(),
        "{tag}: stripped ELF leaked host rpath"
    );
    let elf = inspect_elf64(bytes)?;
    assert_eq!(
        elf.debug_bytes, 0,
        "{tag}: stripped ELF kept debug sections"
    );
    for sym in elf
        .defined
        .iter()
        .map(|s| s.name.as_str())
        .chain(elf.undefined.iter().map(String::as_str))
    {
        let low = sym.to_ascii_lowercase();
        for &banned in COMPILER_SYMBOL_DENYLIST {
            assert!(
                !low.contains(banned),
                "{tag}: stripped ELF leaked compiler symbol `{sym}` (`{banned}`)"
            );
        }
    }
    Ok(())
}

pub(crate) fn crc32_ieee_host(data: &[u8]) -> u32 {
    let mut crc = 0xFFFF_FFFFu32;
    for &b in data {
        crc ^= u32::from(b);
        for _ in 0..8 {
            crc = if (crc & 1) != 0 {
                (crc >> 1) ^ 0xEDB8_8320
            } else {
                crc >> 1
            };
        }
    }
    !crc
}

pub(crate) fn build_rar4_archive(path: &[u8], payload: &[u8], flags: u16, method: u8) -> Vec<u8> {
    let mut out = vec![0x52, 0x61, 0x72, 0x21, 0x1A, 0x07, 0x00];
    let main_body = [0x73u8, 0x00, 0x00, 0x0D, 0x00, 0, 0, 0, 0, 0, 0];
    let mcrc = (crc32_ieee_host(&main_body) & 0xFFFF) as u16;
    out.extend_from_slice(&mcrc.to_le_bytes());
    out.extend_from_slice(&main_body);

    let mut fbody = Vec::new();
    let hdr_size = u16::try_from(32 + path.len()).unwrap_or(0);
    fbody.push(0x74);
    fbody.extend_from_slice(&flags.to_le_bytes());
    fbody.extend_from_slice(&hdr_size.to_le_bytes());
    let psz = u32::try_from(payload.len()).unwrap_or(0);
    fbody.extend_from_slice(&psz.to_le_bytes());
    fbody.extend_from_slice(&psz.to_le_bytes());
    fbody.push(2);
    fbody.extend_from_slice(&crc32_ieee_host(payload).to_le_bytes());
    fbody.extend_from_slice(&0u32.to_le_bytes());
    fbody.push(29);
    fbody.push(method);
    fbody.extend_from_slice(&u16::try_from(path.len()).unwrap_or(0).to_le_bytes());
    fbody.extend_from_slice(&0u32.to_le_bytes());
    fbody.extend_from_slice(path);
    let fcrc = (crc32_ieee_host(&fbody) & 0xFFFF) as u16;
    out.extend_from_slice(&fcrc.to_le_bytes());
    out.extend_from_slice(&fbody);
    out.extend_from_slice(payload);

    let end_body = [0x7Bu8, 0x00, 0x40, 0x07, 0x00];
    let ecrc = (crc32_ieee_host(&end_body) & 0xFFFF) as u16;
    out.extend_from_slice(&ecrc.to_le_bytes());
    out.extend_from_slice(&end_body);
    out
}

pub(crate) fn push_vint(buf: &mut Vec<u8>, mut v: u64) {
    loop {
        if v < 128 {
            buf.push(v as u8);
            break;
        }
        buf.push(((v & 127) | 128) as u8);
        v >>= 7;
    }
}

pub(crate) fn build_rar5_block(hdr_type: u64, hflags: u64, rest: &[u8]) -> Vec<u8> {
    let mut body = Vec::new();
    push_vint(&mut body, hdr_type);
    push_vint(&mut body, hflags);
    body.extend_from_slice(rest);
    let mut sz = Vec::new();
    push_vint(&mut sz, body.len() as u64);
    let mut framed = Vec::new();
    framed.extend_from_slice(&sz);
    framed.extend_from_slice(&body);
    let crc = crc32_ieee_host(&framed);
    let mut out = crc.to_le_bytes().to_vec();
    out.extend_from_slice(&framed);
    out
}

pub(crate) fn build_rar5_encrypted_archive() -> Vec<u8> {
    let mut out = vec![0x52, 0x61, 0x72, 0x21, 0x1A, 0x07, 0x01, 0x00];
    out.extend_from_slice(&build_rar5_block(4, 0, &[0]));
    out
}

pub(crate) fn build_rar5_with_comp_info(comp_info: u64) -> Vec<u8> {
    let mut out = vec![0x52, 0x61, 0x72, 0x21, 0x1A, 0x07, 0x01, 0x00];
    out.extend_from_slice(&build_rar5_block(1, 0, &[0]));
    let mut frest = Vec::new();
    push_vint(&mut frest, 1);
    push_vint(&mut frest, 0);
    push_vint(&mut frest, 1);
    push_vint(&mut frest, 0);
    push_vint(&mut frest, comp_info);
    push_vint(&mut frest, 1);
    push_vint(&mut frest, 1);
    frest.push(b'x');
    out.extend_from_slice(&build_rar5_block(2, 2, &frest));
    out.push(0);
    out
}

pub(crate) const FOUR_WAY_CASES: [(&str, &str, &str, &str); 8] = [
    (
        "crc_checksums",
        "src/codec/crc.zed",
        r#"main() -> int = {
    local d19 = [49, 50, 51, 52, 53, 54, 55, 56, 57];
    local c32 = crc32_ieee(d19);
    local cmsb = crc32_msb(d19);
    local c64 = crc64_ecma(d19);
    local ad = adler32([87, 105, 107, 105, 112, 101, 100, 105, 97]);
    if c32 == 3421780262 && cmsb == 4236843288 && c64.hi == 2573060539 && c64.lo == 3742972410 && ad == 300286872 { 101 } else { 0 }
};
"#,
        "int:101",
    ),
    (
        "gzip_deflate",
        "src/codec/gzip.zed",
        r#"main() -> int = {
    local msg = [65, 66, 67, 65, 66, 67, 65, 66, 67, 68];
    match gz_decode(gz_encode(msg)) {
        #badGzip -> -1, #corruptChecksum -> -2, #limitExceeded -> -3,
        out -> 100 + out.len + (out[0] else #outOfBounds -> 0) + (out[9] else #outOfBounds -> 0)
    }
};
"#,
        "int:243",
    ),
    (
        "bzip2",
        "src/codec/bzip2.zed",
        r#"main() -> int = {
    local msg = [98, 97, 110, 97, 110, 97, 98, 97, 110, 97, 110, 97];
    match bz2_decode(bz2_encode(msg)) {
        #badBzip2 -> -1, #corruptChecksum -> -2, #limitExceeded -> -3,
        out -> 200 + out.len + (out[0] else #outOfBounds -> 0)
    }
};
"#,
        "int:310",
    ),
    (
        "xz_lzma2",
        "src/codec/xz.zed",
        r#"main() -> int = {
    local msg = [120, 122, 45, 112, 97, 114, 105, 116, 121];
    match xz_decode(xz_encode(msg)) {
        #badXz -> -1, #corruptChecksum -> -2, #limitExceeded -> -3,
        out -> 300 + out.len + (out[0] else #outOfBounds -> 0)
    }
};
"#,
        "int:429",
    ),
    (
        "tar",
        "src/codec/tar.zed",
        r#"main() -> int =
    match tar_pack_single([102, 46, 116, 120, 116], [1, 2, 3, 4]) {
        #unsafeArchivePath -> -1,
        raw -> match tar_unpack_default(raw) {
            #badTar -> -2, #corruptChecksum -> -3, #unsafeArchivePath -> -4, #limitExceeded -> -5,
            es -> 400 + es.len
        }
    };
"#,
        "int:401",
    ),
    (
        "zip",
        "src/codec/zip.zed",
        r#"main() -> int =
    match zip_pack_single([122, 46, 116, 120, 116], [65, 65, 65, 65, 66], true) {
        #unsafeArchivePath -> -1, #limitExceeded -> -8,
        raw -> match zip_unpack_default(raw) {
            #badZip -> -2, #encryptedArchive -> -3, #unsupportedMethod -> -4,
            #unsafeArchivePath -> -5, #corruptChecksum -> -6, #limitExceeded -> -7,
            es -> 500 + es.len
        }
    };
"#,
        "int:501",
    ),
    (
        "rar5_lzss",
        "src/codec/rar.zed",
        r#"main() -> int =
    match rar5_pack_single_lzss([114, 46, 116, 120, 116], [65, 66, 67, 68, 65, 66, 67, 68]) {
        #unsafeArchivePath -> -1, #limitExceeded -> -8,
        raw -> match rar_unpack_default(raw) {
            #badRar -> -2, #encryptedArchive -> -3, #unsupportedRarMethod -> -4,
            #unsafeArchivePath -> -5, #corruptChecksum -> -6, #limitExceeded -> -7,
            es -> 600 + es.len
        }
    };
"#,
        "int:601",
    ),
    (
        "archive_base_guards",
        "src/codec/archive_base.zed",
        r#"main() -> int = {
    local ok1 = if archive_validate_path([100, 105, 114, 47, 97, 46, 116, 120, 116]) { 1 } else { 0 };
    local rej1 = if !archive_validate_path([46, 46, 47, 101, 116, 99]) { 2 } else { 0 };
    local rej2 = if !archive_validate_path([47, 101, 116, 99]) { 4 } else { 0 };
    local rej3 = if !archive_validate_path([97, 0, 98]) { 8 } else { 0 };
    local rat = if !archive_ratio_ok(10, 5000, 100) && archive_ratio_ok(100, 500, 100) { 16 } else { 0 };
    local h = if archive_hash_path([97, 46, 116, 120, 116]) > 0 { 32 } else { 0 };
    700 + ok1 + rej1 + rej2 + rej3 + rat + h
};
"#,
        "int:763",
    ),
];
