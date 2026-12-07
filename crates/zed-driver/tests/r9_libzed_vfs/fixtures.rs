#![forbid(unsafe_code)]
//! Shared fixtures, archive builders, hygiene checks, ELF audits, and 4-way
//! differential test vectors for `r9_libzed_vfs`.

use std::error::Error;
use std::path::{Path, PathBuf};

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

pub(crate) struct ZipBuildEntry<'a> {
    pub name: &'a [u8],
    pub data: &'a [u8],
    pub uncomp_len: Option<u32>,
    pub flags: u16,
    pub method: u16,
    pub crc_override: Option<u32>,
}

pub(crate) fn build_zip_archive(entries: &[ZipBuildEntry<'_>]) -> Vec<u8> {
    let mut out = Vec::new();
    let mut cd = Vec::new();
    for e in entries {
        let lfh_off = u32::try_from(out.len()).unwrap_or(0);
        let crc = e.crc_override.unwrap_or_else(|| crc32_ieee_host(e.data));
        let nlen = u16::try_from(e.name.len()).unwrap_or(0);
        let clen = u32::try_from(e.data.len()).unwrap_or(0);
        let ulen = e.uncomp_len.unwrap_or(clen);
        out.extend_from_slice(&0x0403_4B50u32.to_le_bytes());
        out.extend_from_slice(&20u16.to_le_bytes());
        out.extend_from_slice(&e.flags.to_le_bytes());
        out.extend_from_slice(&e.method.to_le_bytes());
        out.extend_from_slice(&0u32.to_le_bytes());
        out.extend_from_slice(&crc.to_le_bytes());
        out.extend_from_slice(&clen.to_le_bytes());
        out.extend_from_slice(&ulen.to_le_bytes());
        out.extend_from_slice(&nlen.to_le_bytes());
        out.extend_from_slice(&0u16.to_le_bytes());
        out.extend_from_slice(e.name);
        out.extend_from_slice(e.data);

        cd.extend_from_slice(&0x0201_4B50u32.to_le_bytes());
        cd.extend_from_slice(&20u16.to_le_bytes());
        cd.extend_from_slice(&20u16.to_le_bytes());
        cd.extend_from_slice(&e.flags.to_le_bytes());
        cd.extend_from_slice(&e.method.to_le_bytes());
        cd.extend_from_slice(&0u32.to_le_bytes());
        cd.extend_from_slice(&crc.to_le_bytes());
        cd.extend_from_slice(&clen.to_le_bytes());
        cd.extend_from_slice(&ulen.to_le_bytes());
        cd.extend_from_slice(&nlen.to_le_bytes());
        cd.extend_from_slice(&0u16.to_le_bytes());
        cd.extend_from_slice(&0u16.to_le_bytes());
        cd.extend_from_slice(&0u16.to_le_bytes());
        cd.extend_from_slice(&0u16.to_le_bytes());
        cd.extend_from_slice(&0u32.to_le_bytes());
        cd.extend_from_slice(&lfh_off.to_le_bytes());
        cd.extend_from_slice(e.name);
    }
    let cd_off = u32::try_from(out.len()).unwrap_or(0);
    let cd_sz = u32::try_from(cd.len()).unwrap_or(0);
    let cnt = u16::try_from(entries.len()).unwrap_or(0);
    out.extend_from_slice(&cd);
    out.extend_from_slice(&0x0605_4B50u32.to_le_bytes());
    out.extend_from_slice(&0u16.to_le_bytes());
    out.extend_from_slice(&0u16.to_le_bytes());
    out.extend_from_slice(&cnt.to_le_bytes());
    out.extend_from_slice(&cnt.to_le_bytes());
    out.extend_from_slice(&cd_sz.to_le_bytes());
    out.extend_from_slice(&cd_off.to_le_bytes());
    out.extend_from_slice(&0u16.to_le_bytes());
    out
}

pub(crate) fn build_tar_archive(entries: &[(&[u8], &[u8])]) -> Vec<u8> {
    let mut out = Vec::new();
    for &(name, data) in entries {
        let mut hdr = [0u8; 512];
        let ncopy = name.len().min(100);
        hdr[..ncopy].copy_from_slice(&name[..ncopy]);
        hdr[100..108].copy_from_slice(b"0000644\0");
        hdr[108..116].copy_from_slice(b"0000000\0");
        hdr[116..124].copy_from_slice(b"0000000\0");
        let sz_oct = format!("{:011o}\0", data.len());
        hdr[124..136].copy_from_slice(sz_oct.as_bytes());
        hdr[136..148].copy_from_slice(b"00000000000\0");
        hdr[148..156].copy_from_slice(b"        ");
        hdr[156] = if name.ends_with(b"/") { b'5' } else { b'0' };
        hdr[257..263].copy_from_slice(b"ustar\0");
        hdr[263..265].copy_from_slice(b"00");
        let csum: u32 = hdr.iter().map(|&b| u32::from(b)).sum();
        let cs_oct = format!("{csum:06o}\0 ");
        hdr[148..156].copy_from_slice(cs_oct.as_bytes());
        out.extend_from_slice(&hdr);
        out.extend_from_slice(data);
        let pad = (512 - (data.len() % 512)) % 512;
        out.resize(out.len() + pad, 0);
    }
    out.resize(out.len() + 1024, 0);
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

pub(crate) fn build_stored_rar5_archive(name: &[u8], payload: &[u8]) -> Vec<u8> {
    let mut out = vec![0x52, 0x61, 0x72, 0x21, 0x1A, 0x07, 0x01, 0x00];
    out.extend_from_slice(&build_rar5_block(1, 0, &[0]));
    let mut frest = Vec::new();
    push_vint(&mut frest, payload.len() as u64);
    push_vint(&mut frest, 0x04);
    push_vint(&mut frest, payload.len() as u64);
    push_vint(&mut frest, 0);
    frest.extend_from_slice(&crc32_ieee_host(payload).to_le_bytes());
    push_vint(&mut frest, 0);
    push_vint(&mut frest, 0);
    push_vint(&mut frest, name.len() as u64);
    frest.extend_from_slice(name);
    out.extend_from_slice(&build_rar5_block(2, 0x02, &frest));
    out.extend_from_slice(payload);
    out.extend_from_slice(&build_rar5_block(5, 0, &[0]));
    out
}

/// 4-way differential parity (`zed-kernel == Pre-PE JIT == Post-PE JIT ==
/// stripped AOT ELF < 1 MB`) test vectors across the pure-Zed VFS modules.
pub(crate) const FOUR_WAY_CASES: &[(&str, &str, &str, &str)] = &[
    (
        "vfs_slice_paths",
        "src/vfs/slice.zed",
        r#"
main() -> int = {
    local root = vfs_slice_from_bytes([10, 20, 30, 40, 50, 60]);
    local sub = vfs_slice_subslice(root, 1, 4) else #outOfBounds -> root;
    local b = vfs_slice_subslice_read_u8_o1(sub, 1, 3, 1);
    local bad = vfs_normalize_entry_path([46, 46, 47, 120]) else #unsafeArchivePath -> [99];
    local ch = vfs_split_chain([97, 46, 122, 105, 112, 33, 47, 98, 46, 116, 120, 116]) else #unsafeArchivePath -> [];
    if b == 40 && bad.len == 1 && ch.len == 2 { 101 } else { 0 }
};
"#,
        "int:101",
    ),
    (
        "vfs_policy_allowance",
        "src/vfs/policy.zed",
        r#"
main() -> int = {
    local pol = vfs_cache_policy_default();
    local p0 = vfs_decide_materialization(pol, true, 100, VFS_HINT_SINGLE_SEQ(), 1)
        else #missingTempDirCap -> -1 else #limitExceeded -> -2;
    local p1 = vfs_decide_materialization(pol, false, 100, VFS_HINT_SINGLE_SEQ(), 1)
        else #missingTempDirCap -> -1 else #limitExceeded -> -2;
    local al = vfs_allowance_new(vfs_budget_default());
    local ok_sm = vfs_allowance_check_ratio(al, 2048, 1) else #limitExceeded -> false;
    local rej_lg = vfs_allowance_check_ratio(al, 8192, 1) else #limitExceeded -> false;
    if p0 == VFS_PLAN_ZERO_COPY() && p1 == VFS_PLAN_STREAM_DIRECT() && ok_sm && !rej_lg { 102 } else { 0 }
};
"#,
        "int:102",
    ),
    (
        "vfs_lru_cache",
        "src/vfs/cache.zed",
        r#"
main() -> int = {
    local r1 = vfs_cache_insert_bytes(vfs_cache_new(8, 16), vfs_cache_tracker_new(), 1, [97], [1, 2, 3, 4]);
    local r2 = vfs_cache_insert_bytes(r1[0], r1[1], 1, [98], [5, 6, 7, 8]);
    local g1 = vfs_cache_get(r2[0], r2[1], 1, [97]);
    local r3 = vfs_cache_insert_bytes(g1[0], g1[1], 1, [99], [9, 10, 11, 12]);
    local gb = vfs_cache_get(r3[0], r3[1], 1, [98]);
    local ga = vfs_cache_get(gb[0], gb[1], 1, [97]);
    if !gb[3] && ga[3] && ga[1].cache_evictions == 1 { 103 } else { 0 }
};
"#,
        "int:103",
    ),
    (
        "vfs_zip_view",
        "src/vfs/zip_view.zed",
        r#"
main() -> int = {
    local z = [
        80, 75, 3, 4, 20, 0, 0, 0, 0, 0, 0, 0, 0, 0, 129, 250, 97, 232, 2, 0, 0, 0, 2, 0, 0, 0, 1, 0, 0, 0, 97, 72, 105,
        80, 75, 1, 2, 20, 0, 20, 0, 0, 0, 0, 0, 0, 0, 0, 0, 129, 250, 97, 232, 2, 0, 0, 0, 2, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 97,
        80, 75, 5, 6, 0, 0, 0, 0, 1, 0, 1, 0, 47, 0, 0, 0, 33, 0, 0, 0, 0, 0
    ];
    match vfs_mount_zip_bytes(z, 64) {
        #badZip -> 0,
        #encryptedArchive -> 0,
        #unsupportedMethod -> 0,
        #unsafeArchivePath -> 0,
        #corruptChecksum -> 0,
        #limitExceeded -> 0,
        m -> if vfs_mount_lookup(m, [97]) == 0 { 104 } else { 0 },
    }
};
"#,
        "int:104",
    ),
    (
        "vfs_tar_view",
        "src/vfs/tar_view.zed",
        r#"
main() -> int = {
    local emp: [int] = [];
    local z = loop {
        initial i = 0; initial a = emp;
        while i < 1536;
        local b = if i == 0 { 97 } else if i == 134 { 50 } else if i >= 124 && i < 135 { 48 }
            else if i == 156 { 48 } else if i >= 148 && i < 156 { 32 } else if i == 512 { 65 } else if i == 513 { 66 } else { 0 };
        a' = a.push(b); i' = i + 1;
    }.a;
    local csum = loop { initial j = 0; initial acc = 0; while j < 512; acc' = acc + (z[j] else #outOfBounds -> 0); j' = j + 1; }.acc;
    local z2 = loop {
        initial k = 0; initial out = emp;
        while k < 1536;
        local b = if k == 148 { 48 + ((csum div 32768) mod 8) }
            else if k == 149 { 48 + ((csum div 4096) mod 8) }
            else if k == 150 { 48 + ((csum div 512) mod 8) }
            else if k == 151 { 48 + ((csum div 64) mod 8) }
            else if k == 152 { 48 + ((csum div 8) mod 8) }
            else if k == 153 { 48 + (csum mod 8) }
            else if k == 154 { 0 } else if k == 155 { 32 }
            else { z[k] else #outOfBounds -> 0 };
        out' = out.push(b); k' = k + 1;
    }.out;
    match vfs_mount_tar_bytes(z2, 64) {
        #badTar -> 0,
        #corruptChecksum -> 0,
        #unsafeArchivePath -> 0,
        #limitExceeded -> 0,
        m -> if m.entries.len == 1 { 105 } else { 0 },
    }
};
"#,
        "int:105",
    ),
    (
        "vfs_rar_view",
        "src/vfs/rar_view.zed",
        r#"
main() -> int = {
    local bad = match vfs_mount_rar5_bytes([82, 97, 114, 33], 64) {
        #badRar -> true, #encryptedArchive -> false, #unsupportedRarMethod -> false,
        #unsafeArchivePath -> false, #corruptChecksum -> false, #limitExceeded -> false,
        _ -> false,
    };
    local ok_r = [
        82, 97, 114, 33, 26, 7, 1, 0,
        197, 26, 51, 50, 3, 1, 0, 0,
        25, 178, 58, 53, 3, 5, 0, 0
    ];
    let_ok(bad, ok_r)
};
local let_ok(bad: bool, ok_r: [int]) -> int =
    if !bad { 0 } else {
        match vfs_mount_rar5_bytes(ok_r, 64) {
            #badRar -> 0, #encryptedArchive -> 0, #unsupportedRarMethod -> 0,
            #unsafeArchivePath -> 0, #corruptChecksum -> 0, #limitExceeded -> 0,
            m -> if m.entries.len == 0 { 108 } else { 0 },
        }
    };
"#,
        "int:108",
    ),
    (
        "vfs_resource_policy",
        "src/vfs/resource.zed",
        r#"
main() -> int = {
    local a0 = res_acquire(res_pool_new(true), res_spec_spill_file(1, 256));
    local a1 = res_acquire_with_deps(a0[0], res_spec_default(2), [a0[1]]) else #invalidResource -> (a0[0], -1);
    local p1 = res_release(a1[0], a0[1]);
    local ne = res_notify_error(p1, a1[1], 7);
    local p2 = res_release(ne[0], a1[1]);
    local h_ok = match res_hedge_checked(res_policy_idempotent(), 10, 0, 100, 80, true, true, 1, 20, true, 2) {
        #invalidLimit -> false,
        #nonIdempotentRetry -> false,
        #timeout -> false,
        #hedgeFailed -> false,
        out -> out.value == 2 && out.elapsed_ns == 30,
    };
    if !ne[1] && res_is_conserved(p2) && h_ok { 106 } else { 0 }
};
"#,
        "int:106",
    ),
];

pub(crate) const FACADE_3WAY_SUFFIX: &str = r#"
main() -> int =
    if test_vfs_zero_copy_nested() && test_vfs_compressed_and_spill() { 107 } else { 0 };
"#;

pub(crate) fn build_nested_parity_archives(payload: &[u8]) -> (Vec<u8>, Vec<u8>) {
    let inner_zip = build_zip_archive(&[ZipBuildEntry {
        name: b"deep/leaf.txt",
        data: payload,
        uncomp_len: None,
        flags: 0,
        method: 0,
        crc_override: None,
    }]);
    let outer_zip = build_zip_archive(&[
        ZipBuildEntry {
            name: b"inner.zip",
            data: &inner_zip,
            uncomp_len: None,
            flags: 0,
            method: 0,
            crc_override: None,
        },
        ZipBuildEntry {
            name: b"readme.txt",
            data: b"outer",
            uncomp_len: None,
            flags: 0,
            method: 0,
            crc_override: None,
        },
    ]);
    let inner_tar = build_tar_archive(&[(b"notes/msg.txt", payload)]);
    let tar_in_zip = build_zip_archive(&[ZipBuildEntry {
        name: b"bundle.tar",
        data: &inner_tar,
        uncomp_len: None,
        flags: 0,
        method: 0,
        crc_override: None,
    }]);
    (outer_zip, tar_in_zip)
}
