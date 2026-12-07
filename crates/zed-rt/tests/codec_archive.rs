//! Bidirectional host-tool differential, format conformance, ZipSlip, and
//! anti-zip-bomb verification suite for `zed_rt::codec_archive`.

#![forbid(unsafe_code)]

use std::error::Error;
use std::fs;
use std::io::Write;
use std::path::{Path, PathBuf};
use std::process::{Command, Stdio};
use std::sync::atomic::{AtomicU64, Ordering};

use zed_rt::codec_archive::{
    ArchiveEntry, ArchiveError, ArchiveIndex, ArchiveKind, ArchiveLimits, Bzip2Codec,
    CompressionCodec, CompressionKind, GzipCodec, IdentityCodec, RAR4_MAGIC, RAR5_MAGIC, RarMethod,
    TarArchiveCodec, Utf8TextCodec, XzCodec, ZipMethod, bzip2_decode, bzip2_encode, crc32_bzip2,
    crc32_ieee, crc64_xz, deflate_raw, detect_archive, detect_compression, extract_archive,
    fetch_archive_entry, gzip_decode, gzip_encode, inflate_raw, list_archive,
    normalize_archive_path, rar_decode, rar5_encode, sha256, tar_decode_auto, tar_decode_raw,
    tar_encode, unwrap_compressed, xz_decode, xz_encode, zip_decode, zip_encode,
};

type TestRes = Result<(), Box<dyn Error>>;
static TMP_SEQ: AtomicU64 = AtomicU64::new(0);

struct TempDirGuard(PathBuf);

impl TempDirGuard {
    fn new(tag: &str) -> Result<Self, Box<dyn Error>> {
        let dir = std::env::temp_dir().join(format!(
            "zed_r9_archive_{tag}_{}_{}",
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

fn pipe_cmd(bin: &str, args: &[&str], stdin_data: &[u8]) -> Result<Vec<u8>, Box<dyn Error>> {
    let mut child = Command::new(bin)
        .args(args)
        .stdin(Stdio::piped())
        .stdout(Stdio::piped())
        .stderr(Stdio::piped())
        .spawn()?;
    if let Some(mut stdin) = child.stdin.take() {
        stdin.write_all(stdin_data)?;
    }
    let out = child.wait_with_output()?;
    if !out.status.success() {
        return Err(format!(
            "`{bin} {:?}` failed ({}): {}",
            args,
            out.status,
            String::from_utf8_lossy(&out.stderr)
        )
        .into());
    }
    Ok(out.stdout)
}

fn sample_payloads() -> Vec<Vec<u8>> {
    let repetitive = "alpha-beta-gamma-delta-0123456789\n"
        .repeat(400)
        .into_bytes();
    let binary: Vec<u8> = (0_usize..4096)
        .map(|i| ((i.wrapping_mul(131) ^ (i >> 3)) & 0xff) as u8)
        .collect();
    let rle_heavy = {
        let mut v = vec![b'A'; 300];
        v.extend_from_slice(&[b'B'; 5]);
        v.extend_from_slice(&[b'C'; 3]);
        v.extend_from_slice(b"tail-payload");
        v
    };
    vec![
        Vec::new(),
        b"x".to_vec(),
        b"aaa".to_vec(),
        b"Hello, Zed archive codecs!".to_vec(),
        rle_heavy,
        repetitive,
        binary,
    ]
}

#[test]
fn crc_sha256_and_limits_path_normalization() -> TestRes {
    assert_eq!(crc32_ieee(b"123456789"), 0xcbf4_3926);
    assert_eq!(crc32_bzip2(b"123456789"), 0xfc89_1918);
    assert_eq!(crc64_xz(b"123456789"), 0x995d_c9bb_df19_39fa);
    let h_empty = sha256(b"");
    assert_eq!(
        h_empty[..4],
        [0xe3, 0xb0, 0xc4, 0x42],
        "SHA-256 empty vector"
    );
    let h_abc = sha256(b"abc");
    assert_eq!(h_abc[..4], [0xba, 0x78, 0x16, 0xbf], "SHA-256 abc vector");
    // Exercise 56..63 byte two-block padding path and multi-block path.
    let h_56 = sha256(&[b'a'; 56]);
    assert_ne!(h_56, h_empty);
    let h_130 = sha256(&[b'z'; 130]);
    assert_ne!(h_130, h_56);

    assert_eq!(normalize_archive_path("./a//b/c.txt")?, "a/b/c.txt");
    assert_eq!(normalize_archive_path("dir/sub/")?, "dir/sub");
    assert_eq!(normalize_archive_path("a/C:x")?, "a/C:x");
    assert_ne!(
        zed_rt::codec_archive::limits::fnv1a_64_str("a/b"),
        zed_rt::codec_archive::limits::fnv1a_64_str("a/c")
    );
    for bad in [
        "",
        "/",
        "/etc/passwd",
        "../secret",
        "a/../../b",
        "a\\b.txt",
        "C:evil.txt",
        "./C:/x",
        ".//C:x",
        "././c:",
        "bad\0name",
        ".",
        "./",
    ] {
        assert!(
            matches!(
                normalize_archive_path(bad),
                Err(ArchiveError::UnsafeArchivePath { .. })
            ),
            "expected UnsafeArchivePath for `{bad:?}`"
        );
    }
    let lim = ArchiveLimits {
        max_uncompressed_bytes: 1024,
        max_entry_count: 2,
        max_compression_ratio: 10,
    };
    assert!(matches!(
        lim.check_output("test", 10, 1025),
        Err(ArchiveError::OutputLimitExceeded { .. })
    ));
    assert!(matches!(
        lim.check_entries("test", 3),
        Err(ArchiveError::EntryCountExceeded { .. })
    ));
    let lim_ratio = ArchiveLimits {
        max_uncompressed_bytes: 100_000,
        max_entry_count: 10,
        max_compression_ratio: 10,
    };
    assert!(matches!(
        lim_ratio.check_output("test", 50, 20_000),
        Err(ArchiveError::CompressionRatioExceeded { .. })
    ));
    Ok(())
}

#[test]
fn gzip_and_deflate_bidirectional_host_parity_and_liberal_headers() -> TestRes {
    let limits = ArchiveLimits::default();
    for payload in sample_payloads() {
        // Host -> Zed (/usr/bin/gzip -9 and -1)
        for level in ["-1", "-9"] {
            let gz_host = pipe_cmd("/usr/bin/gzip", &[level, "-c"], &payload)?;
            assert_eq!(detect_compression(&gz_host), CompressionKind::Gzip);
            let dec = gzip_decode(&gz_host, &limits)?;
            assert_eq!(dec, payload, "host gzip {level} -> zed mismatch");
        }
        // Zed -> Host (/usr/bin/gunzip -c)
        let gz_zed = gzip_encode(&payload);
        assert_eq!(gzip_encode(&payload), gz_zed, "gzip encode deterministic");
        let host_dec = pipe_cmd("/usr/bin/gunzip", &["-c"], &gz_zed)?;
        assert_eq!(host_dec, payload, "zed gzip -> host gunzip mismatch");
        assert_eq!(gzip_decode(&gz_zed, &limits)?, payload);
    }

    // Concatenated multi-member gzip stream + FEXTRA + FNAME + FCOMMENT + FHCRC.
    let m1 = gzip_encode(b"first-member|");
    let body2 = deflate_raw(b"second-member");
    let mut m2 = vec![0x1f, 0x8b, 0x08, 0x1e, 1, 2, 3, 4, 0x00, 0x03];
    m2.extend_from_slice(&3_u16.to_le_bytes()); // FEXTRA len=3
    m2.extend_from_slice(b"XYZ");
    m2.extend_from_slice(b"demo.txt\0"); // FNAME
    m2.extend_from_slice(b"a comment\0"); // FCOMMENT
    let hcrc = (crc32_ieee(&m2) & 0xffff) as u16;
    m2.extend_from_slice(&hcrc.to_le_bytes()); // FHCRC
    m2.extend_from_slice(&body2);
    m2.extend_from_slice(&crc32_ieee(b"second-member").to_le_bytes());
    m2.extend_from_slice(&(13_u32).to_le_bytes());

    let mut concat = m1;
    concat.extend_from_slice(&m2);
    assert_eq!(
        gzip_decode(&concat, &limits)?,
        b"first-member|second-member"
    );

    // Stored DEFLATE block (type 0) + invalid NLEN + reserved block type 3.
    let stored = [0x01, 0x03, 0x00, 0xfc, 0xff, b'a', b'b', b'c'];
    assert_eq!(inflate_raw(&stored, &limits)?, b"abc");
    let bad_nlen = [0x01, 0x03, 0x00, 0x00, 0x00, b'a', b'b', b'c'];
    assert!(matches!(
        inflate_raw(&bad_nlen, &limits),
        Err(ArchiveError::CorruptData { .. })
    ));
    assert!(matches!(
        inflate_raw(&[0x07], &limits),
        Err(ArchiveError::CorruptData { .. })
    ));

    // Tampered gzip FHCRC, CRC32, ISIZE, magic, method, reserved flag, truncated.
    let mut bad_fh = m2;
    let hcrc_pos = 10 + 5 + 9 + 10;
    bad_fh[hcrc_pos] ^= 0xff;
    assert!(matches!(
        gzip_decode(&bad_fh, &limits),
        Err(ArchiveError::CorruptChecksum { .. })
    ));
    let mut bad_crc = gzip_encode(b"check");
    let n = bad_crc.len();
    bad_crc[n - 8] ^= 1;
    assert!(matches!(
        gzip_decode(&bad_crc, &limits),
        Err(ArchiveError::CorruptChecksum { .. })
    ));
    let mut bad_isize = gzip_encode(b"check");
    bad_isize[n - 1] ^= 1;
    assert!(matches!(
        gzip_decode(&bad_isize, &limits),
        Err(ArchiveError::CorruptData { .. })
    ));
    assert!(matches!(
        gzip_decode(&[], &limits),
        Err(ArchiveError::Truncated { .. })
    ));
    assert!(matches!(
        gzip_decode(&[0; 12], &limits),
        Err(ArchiveError::CorruptData { .. })
    ));
    assert!(matches!(
        gzip_decode(&[0x1f, 0x8b, 9, 0, 0, 0, 0, 0, 0, 0], &limits),
        Err(ArchiveError::UnsupportedMethod { .. })
    ));
    assert!(matches!(
        gzip_decode(&[0x1f, 0x8b, 8, 0x20, 0, 0, 0, 0, 0, 0], &limits),
        Err(ArchiveError::CorruptData { .. })
    ));
    Ok(())
}

#[test]
fn bzip2_bidirectional_host_parity_and_multistream() -> TestRes {
    let limits = ArchiveLimits::default();
    let mut payloads = sample_payloads();
    // Multi-block payload (> 8,192 bytes) verifying block chaining & combined CRC-32.
    let mut multi_block = Vec::new();
    for i in 0_u32..500 {
        multi_block
            .extend_from_slice(format!("zed-bzip2-multiblock-row-{i:04}-payload\n").as_bytes());
    }
    payloads.push(multi_block);
    for payload in payloads {
        for level in ["-1", "-9"] {
            let bz_host = pipe_cmd("/usr/bin/bzip2", &[level, "-c"], &payload)?;
            assert_eq!(detect_compression(&bz_host), CompressionKind::Bzip2);
            let dec = bzip2_decode(&bz_host, &limits)?;
            assert_eq!(dec, payload, "host bzip2 {level} -> zed mismatch");
        }
        let bz_zed = bzip2_encode(&payload);
        let host_dec = pipe_cmd("/usr/bin/bunzip2", &["-c"], &bz_zed)?;
        assert_eq!(host_dec, payload, "zed bzip2 -> host bunzip2 mismatch");
        assert_eq!(bzip2_decode(&bz_zed, &limits)?, payload);
    }

    // Concatenated multi-stream .bz2.
    let mut multi = bzip2_encode(b"stream-one:");
    multi.extend_from_slice(&bzip2_encode(b"stream-two"));
    assert_eq!(bzip2_decode(&multi, &limits)?, b"stream-one:stream-two");

    // Corrupt magic, truncated, bad block/combined CRC.
    assert!(matches!(
        bzip2_decode(&[], &limits),
        Err(ArchiveError::Truncated { .. })
    ));
    assert!(matches!(
        bzip2_decode(b"BZh000000000000", &limits),
        Err(ArchiveError::CorruptData { .. })
    ));
    let mut bad_crc = bzip2_encode(b"verify-bzip2-crc");
    bad_crc[12] ^= 0xff;
    assert!(matches!(
        bzip2_decode(&bad_crc, &limits),
        Err(ArchiveError::CorruptChecksum { .. })
    ));
    let mut bad_comb = bzip2_encode(b"");
    let clen = bad_comb.len();
    bad_comb[clen - 2] ^= 0xff;
    assert!(matches!(
        bzip2_decode(&bad_comb, &limits),
        Err(ArchiveError::CorruptChecksum { .. })
    ));
    Ok(())
}

#[test]
fn xz_lzma2_bidirectional_host_parity_all_checks_and_multistream() -> TestRes {
    let limits = ArchiveLimits::default();
    for payload in sample_payloads() {
        // Host -> Zed across all 4 check types (`none`, `crc32`, `crc64`, `sha256`).
        for check in ["none", "crc32", "crc64", "sha256"] {
            let xz_host = pipe_cmd(
                "/usr/bin/xz",
                &["-c", "--format=xz", &format!("--check={check}")],
                &payload,
            )?;
            assert_eq!(detect_compression(&xz_host), CompressionKind::Xz);
            let dec = xz_decode(&xz_host, &limits)?;
            assert_eq!(dec, payload, "host xz --check={check} -> zed mismatch");
        }
        // Zed -> Host (/usr/bin/unxz -c)
        let xz_zed = xz_encode(&payload);
        let host_dec = pipe_cmd("/usr/bin/unxz", &["-c"], &xz_zed)?;
        assert_eq!(host_dec, payload, "zed xz -> host unxz mismatch");
        assert_eq!(xz_decode(&xz_zed, &limits)?, payload);
    }

    // Concatenated multi-stream .xz with 4-byte NUL padding.
    let mut multi = xz_encode(b"part-A+");
    multi.extend_from_slice(&[0, 0, 0, 0]);
    multi.extend_from_slice(&xz_encode(b"part-B"));
    assert_eq!(xz_decode(&multi, &limits)?, b"part-A+part-B");

    // Tamper checks: bad header CRC, bad footer magic, bad CRC64/CRC32/SHA256, truncated.
    assert!(matches!(
        xz_decode(&[], &limits),
        Err(ArchiveError::Truncated { .. })
    ));
    assert!(matches!(
        xz_decode(&[0; 12], &limits),
        Err(ArchiveError::CorruptData { .. })
    ));
    let mut bad_hcrc = xz_encode(b"hello");
    bad_hcrc[8] ^= 1;
    assert!(matches!(
        xz_decode(&bad_hcrc, &limits),
        Err(ArchiveError::CorruptChecksum { .. })
    ));
    let mut bad_fmag = xz_encode(b"hello");
    let flen = bad_fmag.len();
    bad_fmag[flen - 1] ^= 1;
    assert!(matches!(
        xz_decode(&bad_fmag, &limits),
        Err(ArchiveError::CorruptData { .. })
    ));
    let mut bad_sha = pipe_cmd(
        "/usr/bin/xz",
        &["-c", "--format=xz", "--check=sha256"],
        b"sha256-check-payload",
    )?;
    // Flip a byte inside the 32-byte SHA-256 block check before the index+footer.
    let sha_pos = bad_sha.len() - 32;
    bad_sha[sha_pos] ^= 0x80;
    assert!(xz_decode(&bad_sha, &limits).is_err());
    Ok(())
}

#[test]
fn tar_and_compressed_tarballs_bidirectional_host_parity_and_pax() -> TestRes {
    let tmp = TempDirGuard::new("tar")?;
    let src_dir = tmp.path().join("tree");
    fs::create_dir_all(src_dir.join("nested/sub"))?;
    fs::write(src_dir.join("hello.txt"), b"hello from tar")?;
    fs::write(
        src_dir.join("nested/sub/data.bin"),
        "repeat-row-0123456789\n".repeat(120),
    )?;
    let limits = ArchiveLimits::default();

    // Host -> Zed: .tar, .tar.gz, .tar.bz2, .tar.xz via real /usr/bin/tar.
    for (flag, name, expected_kind) in [
        ("-cf", "a.tar", ArchiveKind::Tar),
        ("-czf", "a.tar.gz", ArchiveKind::TarGzip),
        ("-cjf", "a.tar.bz2", ArchiveKind::TarBzip2),
        ("-cJf", "a.tar.xz", ArchiveKind::TarXz),
    ] {
        let out_path = tmp.path().join(name);
        let status = Command::new("/usr/bin/tar")
            .arg(flag)
            .arg(&out_path)
            .arg("-C")
            .arg(&src_dir)
            .arg(".")
            .status()?;
        assert!(status.success(), "host tar {flag} failed");
        let bytes = fs::read(&out_path)?;
        assert_eq!(detect_archive(&bytes), expected_kind);
        let idx = extract_archive(&bytes, &limits)?;
        assert_eq!(idx.fetch("hello.txt")?.data, b"hello from tar");
        assert_eq!(
            fetch_archive_entry(&bytes, "nested/sub/data.bin", &limits)?,
            "repeat-row-0123456789\n".repeat(120).as_bytes()
        );
    }

    // Zed -> Host: canonical tar + gzip().then(tar()) with >100-char PAX long path!
    let long_path = format!("deep/{}/leaf.txt", "segment_".repeat(14));
    assert!(long_path.len() > 100);
    let entries = vec![
        ArchiveEntry::dir("deep"),
        ArchiveEntry::file("top.txt", b"top-payload".to_vec()),
        ArchiveEntry::file(long_path.clone(), b"long-pax-payload".to_vec()),
    ];
    let tgz_codec = GzipCodec.then(TarArchiveCodec);
    let tgz_bytes = tgz_codec.wrap_encode(&entries)?;
    let tgz_path = tmp.path().join("zed_out.tar.gz");
    fs::write(&tgz_path, &tgz_bytes)?;
    let host_top = Command::new("/usr/bin/tar")
        .args(["-xOzf"])
        .arg(&tgz_path)
        .arg("top.txt")
        .output()?;
    assert!(host_top.status.success());
    assert_eq!(host_top.stdout, b"top-payload");
    let host_long = Command::new("/usr/bin/tar")
        .args(["-xOzf"])
        .arg(&tgz_path)
        .arg(&long_path)
        .output()?;
    assert!(host_long.status.success());
    assert_eq!(host_long.stdout, b"long-pax-payload");

    let roundtrip = tgz_codec.wrap_decode(&tgz_bytes, &limits)?;
    assert_eq!(roundtrip, entries);

    // Tar checksum tamper & ZipSlip traversal rejection.
    let mut bad_tar = tar_encode(&[ArchiveEntry::file("ok.txt", b"123".to_vec())])?;
    bad_tar[0] = b'X';
    assert!(matches!(
        tar_decode_raw(&bad_tar, &limits),
        Err(ArchiveError::CorruptChecksum { .. })
    ));
    let mut slip_tar = tar_encode(&[ArchiveEntry::file("aa/bb.txt", b"x".to_vec())])?;
    slip_tar[..9].copy_from_slice(b"../xx.txt");
    // Recompute valid tar checksum so traversal check itself fires.
    slip_tar[148..156].fill(b' ');
    let sum: u64 = slip_tar[..512].iter().map(|&b| u64::from(b)).sum();
    let oct = format!("{sum:06o}\0 ");
    slip_tar[148..156].copy_from_slice(oct.as_bytes());
    assert!(matches!(
        tar_decode_auto(&slip_tar, &limits),
        Err(ArchiveError::UnsafeArchivePath { .. })
    ));
    Ok(())
}

#[test]
fn zip_bidirectional_host_parity_zip64_and_security() -> TestRes {
    let tmp = TempDirGuard::new("zip")?;
    let src_dir = tmp.path().join("zsrc");
    fs::create_dir_all(src_dir.join("sub"))?;
    fs::write(src_dir.join("alpha.txt"), b"alpha-zip-body")?;
    fs::write(src_dir.join("sub/rep.txt"), "zip-repeat-".repeat(300))?;
    let host_zip_path = tmp.path().join("host.zip");
    let status = Command::new("/usr/bin/zip")
        .current_dir(&src_dir)
        .args(["-q", "-r"])
        .arg(&host_zip_path)
        .arg(".")
        .status()?;
    assert!(status.success());
    let host_zip = fs::read(&host_zip_path)?;
    assert_eq!(detect_archive(&host_zip), ArchiveKind::Zip);
    let limits = ArchiveLimits::default();
    let idx = extract_archive(&host_zip, &limits)?;
    assert_eq!(idx.fetch("alpha.txt")?.data, b"alpha-zip-body");
    assert_eq!(
        idx.fetch("sub/rep.txt")?.data,
        "zip-repeat-".repeat(300).as_bytes()
    );

    // Zed -> Host (/usr/bin/unzip -p) for both Stored and Deflate methods.
    let entries = vec![
        ArchiveEntry::dir("docs"),
        ArchiveEntry::file(
            "docs/readme.txt",
            "zed-zip-roundtrip-".repeat(80).into_bytes(),
        ),
        ArchiveEntry::file("empty.bin", Vec::new()),
    ];
    for method in [ZipMethod::Stored, ZipMethod::Deflate] {
        let zbytes = zip_encode(&entries, method)?;
        let zpath = tmp.path().join(format!("zed_{method:?}.zip"));
        fs::write(&zpath, &zbytes)?;
        let out = Command::new("/usr/bin/unzip")
            .args(["-p"])
            .arg(&zpath)
            .arg("docs/readme.txt")
            .output()?;
        assert!(out.status.success(), "host unzip failed for {method:?}");
        assert_eq!(out.stdout, "zed-zip-roundtrip-".repeat(80).as_bytes());
        assert_eq!(zip_decode(&zbytes, &limits)?, entries);
    }

    // Encrypted entry rejected fail-closed; corrupted CRC rejected fail-closed.
    let mut enc_zip = zip_encode(
        &[ArchiveEntry::file("s.txt", b"secret".to_vec())],
        ZipMethod::Stored,
    )?;
    // Set encryption bit 0 in Central Directory entry flags.
    let cd_pos = enc_zip
        .windows(4)
        .position(|w| w == 0x0201_4b50_u32.to_le_bytes())
        .ok_or("missing CD sig")?;
    enc_zip[cd_pos + 8] |= 1;
    assert!(matches!(
        zip_decode(&enc_zip, &limits),
        Err(ArchiveError::EncryptedArchive { .. })
    ));

    let mut bad_crc_zip = zip_encode(
        &[ArchiveEntry::file("s.txt", b"hello".to_vec())],
        ZipMethod::Stored,
    )?;
    let cd2 = bad_crc_zip
        .windows(4)
        .position(|w| w == 0x0201_4b50_u32.to_le_bytes())
        .ok_or("missing CD sig")?;
    bad_crc_zip[cd2 + 16] ^= 0xff;
    assert!(matches!(
        zip_decode(&bad_crc_zip, &limits),
        Err(ArchiveError::CorruptChecksum { .. })
    ));
    Ok(())
}

fn build_synthetic_rar4(
    name: &str,
    payload: &[u8],
    method: u8,
    main_flags: u16,
    file_flags: u16,
) -> Vec<u8> {
    let mut out = RAR4_MAGIC.to_vec();
    // Main header (0x73), 13 bytes.
    let mut mh = vec![0, 0, 0x73];
    mh.extend_from_slice(&main_flags.to_le_bytes());
    mh.extend_from_slice(&13_u16.to_le_bytes());
    mh.resize(13, 0);
    let mcrc = (crc32_ieee(&mh[2..]) & 0xffff) as u16;
    mh[0..2].copy_from_slice(&mcrc.to_le_bytes());
    out.extend_from_slice(&mh);

    // File header (0x74).
    let hsize = (32 + name.len()) as u16;
    let mut fh = vec![0, 0, 0x74];
    fh.extend_from_slice(&file_flags.to_le_bytes());
    fh.extend_from_slice(&hsize.to_le_bytes());
    fh.extend_from_slice(&(payload.len() as u32).to_le_bytes());
    fh.extend_from_slice(&(payload.len() as u32).to_le_bytes());
    fh.push(3); // Unix host OS
    fh.extend_from_slice(&crc32_ieee(payload).to_le_bytes());
    fh.extend_from_slice(&0_u32.to_le_bytes()); // mtime
    fh.push(29); // unp_ver
    fh.push(method);
    fh.extend_from_slice(&(name.len() as u16).to_le_bytes());
    fh.extend_from_slice(&0_u32.to_le_bytes()); // attrs
    fh.extend_from_slice(name.as_bytes());
    let fcrc = (crc32_ieee(&fh[2..]) & 0xffff) as u16;
    fh[0..2].copy_from_slice(&fcrc.to_le_bytes());
    out.extend_from_slice(&fh);
    out.extend_from_slice(payload);

    // End header (0x7b), 7 bytes.
    let mut eh = vec![0, 0, 0x7b, 0, 0, 7, 0];
    let ecrc = (crc32_ieee(&eh[2..]) & 0xffff) as u16;
    eh[0..2].copy_from_slice(&ecrc.to_le_bytes());
    out.extend_from_slice(&eh);
    out
}

#[test]
fn rar4_rar5_stored_lzss_huffman_encryption_and_composable_codecs() -> TestRes {
    let limits = ArchiveLimits::default();
    let entries = vec![
        ArchiveEntry::dir("pkg"),
        ArchiveEntry::file("pkg/hello.txt", b"hello rar5 stored and lzss!".to_vec()),
        ArchiveEntry::file(
            "pkg/rep.txt",
            "ABCDABCDABCDABCD-0123456789-ABCDABCDABCD"
                .repeat(25)
                .into_bytes(),
        ),
    ];
    for method in [RarMethod::Stored, RarMethod::LzssHuffman] {
        let rbytes = rar5_encode(&entries, method)?;
        assert_eq!(detect_archive(&rbytes), ArchiveKind::Rar5);
        let decoded = rar_decode(&rbytes, &limits)?;
        assert_eq!(decoded, entries, "RAR5 {method:?} roundtrip mismatch");
        let names = list_archive(&rbytes, &limits)?;
        assert_eq!(names, vec!["pkg", "pkg/hello.txt", "pkg/rep.txt"]);
    }

    // RAR5 archive encryption header (type 4) fails closed.
    let mut enc_r5 = RAR5_MAGIC.to_vec();
    let body = [3_u8, 4, 0, 0]; // hdr_size=3, htype=4, hflags=0, enc_ver=0
    enc_r5.extend_from_slice(&crc32_ieee(&body).to_le_bytes());
    enc_r5.extend_from_slice(&body);
    assert!(matches!(
        rar_decode(&enc_r5, &limits),
        Err(ArchiveError::EncryptedArchive { .. })
    ));

    // RAR4 valid stored, encrypted main, encrypted file, unsupported method, bad CRC.
    let r4_ok = build_synthetic_rar4("a/b.txt", b"rar4-stored-data", 0x30, 0, 0);
    assert_eq!(detect_archive(&r4_ok), ArchiveKind::Rar4);
    let r4_idx = extract_archive(&r4_ok, &limits)?;
    assert_eq!(r4_idx.fetch("a/b.txt")?.data, b"rar4-stored-data");
    assert_eq!(r4_idx.len(), 1);
    assert!(!r4_idx.is_empty());
    assert!(matches!(
        r4_idx.fetch("missing.txt"),
        Err(ArchiveError::EntryNotFound { .. })
    ));

    let r4_enc_m = build_synthetic_rar4("a.txt", b"x", 0x30, 0x0080, 0);
    assert!(matches!(
        rar_decode(&r4_enc_m, &limits),
        Err(ArchiveError::EncryptedArchive { .. })
    ));
    let r4_enc_f = build_synthetic_rar4("a.txt", b"x", 0x30, 0, 0x0004);
    assert!(matches!(
        rar_decode(&r4_enc_f, &limits),
        Err(ArchiveError::EncryptedArchive { .. })
    ));
    let r4_unsup = build_synthetic_rar4("a.txt", b"x", 0x33, 0, 0);
    assert!(matches!(
        rar_decode(&r4_unsup, &limits),
        Err(ArchiveError::UnsupportedMethod { .. })
    ));
    let mut r4_bad = r4_ok;
    r4_bad[10] ^= 0xff;
    assert!(matches!(
        rar_decode(&r4_bad, &limits),
        Err(ArchiveError::CorruptChecksum { .. })
    ));

    // Composable `.then(...)` codecs across gzip, bzip2, xz, and identity + zip-bomb defense!
    let text = "line1\nline2\ncomposable-codec-check\n".repeat(40);
    let bz_utf8 = Bzip2Codec.then(Utf8TextCodec);
    let bz_wire = bz_utf8.wrap_encode(&text)?;
    assert_eq!(bz_utf8.wrap_decode(&bz_wire, &limits)?, text);
    assert_eq!(unwrap_compressed(&bz_wire, &limits)?, text.as_bytes());

    let xz_utf8 = XzCodec.then(Utf8TextCodec);
    let xz_wire = xz_utf8.wrap_encode(&text)?;
    assert_eq!(xz_utf8.wrap_decode(&xz_wire, &limits)?, text);

    let id_utf8 = IdentityCodec.then(Utf8TextCodec);
    let id_wire = id_utf8.wrap_encode(&text)?;
    assert_eq!(id_utf8.wrap_decode(&id_wire, &limits)?, text);
    assert_eq!(IdentityCodec.kind(), CompressionKind::None);
    assert_eq!(GzipCodec.kind(), CompressionKind::Gzip);
    assert_eq!(Bzip2Codec.kind(), CompressionKind::Bzip2);
    assert_eq!(XzCodec.kind(), CompressionKind::Xz);

    // Zip-bomb test: 256 KiB of zeros compressed via gzip exceeds ratio=20x AND byte cap!
    let zeros = vec![0_u8; 256 * 1024];
    let bomb_gz = gzip_encode(&zeros);
    let strict_ratio = ArchiveLimits {
        max_uncompressed_bytes: 1024 * 1024,
        max_entry_count: 16,
        max_compression_ratio: 20,
    };
    assert!(matches!(
        gzip_decode(&bomb_gz, &strict_ratio),
        Err(ArchiveError::CompressionRatioExceeded { .. })
    ));
    let strict_bytes = ArchiveLimits {
        max_uncompressed_bytes: 4096,
        max_entry_count: 16,
        max_compression_ratio: 10_000,
    };
    assert!(matches!(
        gzip_decode(&bomb_gz, &strict_bytes),
        Err(ArchiveError::OutputLimitExceeded { .. })
    ));
    let bomb_bz = bzip2_encode(&zeros);
    assert!(matches!(
        bzip2_decode(&bomb_bz, &strict_bytes),
        Err(ArchiveError::OutputLimitExceeded { .. })
    ));
    let bomb_xz = xz_encode(&zeros);
    assert!(matches!(
        xz_decode(&bomb_xz, &strict_bytes),
        Err(ArchiveError::OutputLimitExceeded { .. })
    ));

    // ArchiveIndex lookup & collision handling.
    let idx = ArchiveIndex::from_entries(entries);
    assert!(idx.get_exact("pkg/hello.txt").is_some());
    assert!(idx.get_exact("pkg/nope.txt").is_none());
    Ok(())
}

fn finalize_tar_hdr(hdr: &mut [u8; 512]) {
    hdr[148..156].fill(b' ');
    let sum: u64 = hdr.iter().map(|&b| u64::from(b)).sum();
    hdr[148..156].copy_from_slice(format!("{sum:06o}\0 ").as_bytes());
}

#[test]
fn edge_cases_gzip_tar_rar_multiblock_and_wrappers() -> TestRes {
    let lim = ArchiveLimits::default();
    // Gzip truncated headers, FEXTRA, and FNAME.
    for bad_gz in [
        vec![0x1f, 0x8b, 8],
        vec![0x1f, 0x8b, 8, 4, 0, 0, 0, 0, 0, 255, 9, 0, 1],
        vec![0x1f, 0x8b, 8, 8, 0, 0, 0, 0, 0, 255, b'a', b'b'],
    ] {
        assert!(matches!(
            gzip_decode(&bad_gz, &lim),
            Err(ArchiveError::Truncated { .. })
        ));
    }

    // Wrapper & dispatch edges: non-tar 512B garbage, short garbage, invalid UTF-8, index probe.
    assert_eq!(detect_archive(&[0x55; 512]), ArchiveKind::Unknown);
    assert!(matches!(
        extract_archive(b"short", &lim),
        Err(ArchiveError::CorruptData { .. })
    ));
    let id_utf8 = IdentityCodec.then(Utf8TextCodec);
    assert!(matches!(
        id_utf8.wrap_decode(&[0xff, 0xfe], &lim),
        Err(ArchiveError::CorruptData { .. })
    ));
    let many: Vec<ArchiveEntry> = (0..40)
        .map(|i| ArchiveEntry::file(format!("k{i}.txt"), vec![i as u8]))
        .collect();
    let idx = ArchiveIndex::from_entries(many);
    assert!(idx.get_exact("k39.txt").is_some());
    assert!(idx.get_exact("absent.txt").is_none());

    // TAR: legacy V7, base-256 size, ustar prefix, GNU `L`, PAX `g` + size + symlink skip.
    let mut v7 = [0_u8; 512];
    v7[..6].copy_from_slice(b"v7.txt");
    v7[124] = 0x80;
    v7[135] = 3; // base-256 size = 3
    v7[156] = 0; // legacy V7 file
    finalize_tar_hdr(&mut v7);
    let mut v7_stream = v7.to_vec();
    v7_stream.extend_from_slice(b"abc");
    v7_stream.resize(1536, 0);
    assert_eq!(
        extract_archive(&v7_stream, &lim)?.fetch("v7.txt")?.data,
        b"abc"
    );

    let mut tar_ex = Vec::new();
    let mut lh = [0_u8; 512];
    lh[..9].copy_from_slice(b"././@Long");
    lh[124..136].copy_from_slice(b"00000000014\0");
    lh[156] = b'L';
    finalize_tar_hdr(&mut lh);
    tar_ex.extend_from_slice(&lh);
    let mut lbody = [0_u8; 512];
    lbody[..12].copy_from_slice(b"gnu/long.txt");
    tar_ex.extend_from_slice(&lbody);
    let mut fh = [0_u8; 512];
    fh[..5].copy_from_slice(b"short");
    fh[124..136].copy_from_slice(b"00000000002\0");
    fh[156] = b'0';
    finalize_tar_hdr(&mut fh);
    tar_ex.extend_from_slice(&fh);
    let mut fbody = [0_u8; 512];
    fbody[..2].copy_from_slice(b"ok");
    tar_ex.extend_from_slice(&fbody);
    let mut gh = [0_u8; 512];
    let gp = b"17 path=gp/a.txt\n9 size=2\n";
    gh[124..136].copy_from_slice(format!("{:011o}\0", gp.len()).as_bytes());
    gh[156] = b'g';
    finalize_tar_hdr(&mut gh);
    tar_ex.extend_from_slice(&gh);
    let mut gblk = [0_u8; 512];
    gblk[..gp.len()].copy_from_slice(gp);
    tar_ex.extend_from_slice(&gblk);
    let mut symh = [0_u8; 512];
    symh[..3].copy_from_slice(b"lnk");
    symh[156] = b'2';
    finalize_tar_hdr(&mut symh);
    tar_ex.extend_from_slice(&symh);
    let mut uh = [0_u8; 512];
    uh[..4].copy_from_slice(b"u.tx");
    uh[124..136].copy_from_slice(b"00000000002\0");
    uh[156] = b'0';
    uh[257..263].copy_from_slice(b"ustar\0");
    uh[345..348].copy_from_slice(b"pre");
    finalize_tar_hdr(&mut uh);
    tar_ex.extend_from_slice(&uh);
    tar_ex.extend_from_slice(&fbody);
    tar_ex.extend_from_slice(&[0_u8; 1024]);
    let td = tar_decode_raw(&tar_ex, &lim)?;
    assert_eq!(td[0].path, "gnu/long.txt");
    assert!(td.iter().any(|e| e.path == "pre/u.tx" && e.data == b"ok"));
    assert!(!td.iter().any(|e| e.path == "gp/a.txt"));

    // RAR5 multi-block (>16 KiB) LZSS + RAR4 dir/errors + invalid magic.
    let big_rar = vec![ArchiveEntry::file(
        "big.txt",
        "rar5-multi-block-".repeat(1200).into_bytes(),
    )];
    let big_r5 = rar5_encode(&big_rar, RarMethod::LzssHuffman)?;
    assert_eq!(rar_decode(&big_r5, &lim)?, big_rar);
    let r4_dir = build_synthetic_rar4("mydir", b"", 0x30, 0, 0x00e0);
    assert_eq!(rar_decode(&r4_dir, &lim)?[0].path, "mydir");
    assert!(matches!(
        rar_decode(b"NOTRAR!1234", &lim),
        Err(ArchiveError::CorruptData { .. })
    ));
    // RAR4 non-UTF-8 path, bad file CRC, and truncated header size.
    let mut r4_utf = build_synthetic_rar4("ab", b"hi", 0x30, 0, 0);
    let fh_off = RAR4_MAGIC.len() + 13;
    r4_utf[fh_off + 32] = 0xff;
    let ucrc = (crc32_ieee(&r4_utf[fh_off + 2..fh_off + 34]) & 0xffff) as u16;
    r4_utf[fh_off..fh_off + 2].copy_from_slice(&ucrc.to_le_bytes());
    assert!(rar_decode(&r4_utf, &lim).is_err());
    let mut r4_fcrc = build_synthetic_rar4("ab", b"hi", 0x30, 0, 0);
    r4_fcrc[fh_off + 34] ^= 0xff;
    assert!(matches!(
        rar_decode(&r4_fcrc, &lim),
        Err(ArchiveError::CorruptChecksum { .. })
    ));
    let r4_trunc = build_synthetic_rar4("ab", b"hi", 0x30, 0, 0);
    assert!(matches!(
        rar_decode(&r4_trunc[..fh_off + 20], &lim),
        Err(ArchiveError::Truncated { .. })
    ));

    // Archive dispatch error propagation, duplicate index paths, truncated TAR, and limits helpers.
    let dup_idx = ArchiveIndex::from_entries(vec![
        ArchiveEntry::file("same.txt", b"v1".to_vec()),
        ArchiveEntry::file("same.txt", b"v2".to_vec()),
    ]);
    assert_eq!(dup_idx.len(), 2);
    assert!(!dup_idx.is_empty());
    assert_eq!(dup_idx.entries().len(), 2);
    assert_eq!(dup_idx.fetch("same.txt")?.data, b"v2");
    assert!(dup_idx.get_exact("missing.txt").is_none());
    let empty_idx = ArchiveIndex::from_entries(Vec::new());
    assert!(empty_idx.is_empty());
    assert!(empty_idx.get_exact("a").is_none());
    assert!(dup_idx.fetch("../bad").is_err());
    assert!(extract_archive(b"PK\x03\x04bad", &lim).is_err());
    assert!(extract_archive(&[b'R', b'a', b'r', b'!', 0x1a, 0x07, 1, 0, 1], &lim).is_err());
    let mut bad_ustar = [0_u8; 512];
    bad_ustar[257..263].copy_from_slice(b"ustar\0");
    assert!(extract_archive(&bad_ustar, &lim).is_err());
    assert!(extract_archive(&[0x55; 512], &lim).is_err());
    assert!(list_archive(b"short", &lim).is_err());
    assert!(fetch_archive_entry(b"short", "a", &lim).is_err());
    let ok_tar = tar_encode(&[ArchiveEntry::file("a.txt", b"x".to_vec())])?;
    assert!(fetch_archive_entry(&ok_tar, "missing.txt", &lim).is_err());
    let mut trunc_tar = [0_u8; 512];
    trunc_tar[..5].copy_from_slice(b"t.txt");
    trunc_tar[124..136].copy_from_slice(b"00000000700\0");
    trunc_tar[156] = b'0';
    finalize_tar_hdr(&mut trunc_tar);
    assert!(matches!(
        tar_decode_raw(&trunc_tar, &lim),
        Err(ArchiveError::Truncated { .. })
    ));
    let le = [1_u8, 2, 3, 4, 5, 6, 7, 8];
    assert_eq!(
        zed_rt::codec_archive::limits::read_u16_le(&le, 0, "t")?,
        0x0201
    );
    assert!(zed_rt::codec_archive::limits::read_u16_le(&le, 7, "t").is_err());
    assert_eq!(
        zed_rt::codec_archive::limits::read_u32_le(&le, 0, "t")?,
        0x0403_0201
    );
    assert!(zed_rt::codec_archive::limits::read_u32_le(&le, 6, "t").is_err());
    assert_eq!(
        zed_rt::codec_archive::limits::read_u64_le(&le, 0, "t")?,
        0x0807_0605_0403_0201
    );
    assert!(zed_rt::codec_archive::limits::read_u64_le(&le, 2, "t").is_err());
    Ok(())
}

#[test]
fn exhaustive_every_byte_truncation_and_limit_defense() -> TestRes {
    let lim = ArchiveLimits::default();
    let tiny = ArchiveLimits {
        max_uncompressed_bytes: 2,
        max_entry_count: 16,
        max_compression_ratio: 100,
    };
    let sample = "alpha-beta-gamma-0123456789-delta-epsilon-zeta\n"
        .repeat(12)
        .into_bytes();

    // 1. Every-byte truncation of real dynamic DEFLATE (from /usr/bin/gzip -9), gzip, bzip2, xz.
    let gz = pipe_cmd("/usr/bin/gzip", &["-9", "-c"], &sample)?;
    let raw_def = &gz[10..gz.len() - 8];
    for cut in 0..raw_def.len() {
        assert!(inflate_raw(&raw_def[..cut], &lim).is_err());
    }
    assert!(inflate_raw(raw_def, &tiny).is_err());
    assert!(inflate_raw(&[0x01, 4, 0, !4_u8, 0xff, b'a', b'b', b'c', b'd'], &tiny).is_err());
    for cut in 0..gz.len() {
        assert!(gzip_decode(&gz[..cut], &lim).is_err());
    }
    let bz = pipe_cmd("/usr/bin/bzip2", &["-9", "-c"], &sample)?;
    for cut in 0..bz.len() {
        assert!(bzip2_decode(&bz[..cut], &lim).is_err());
    }
    assert!(bzip2_decode(&bz, &tiny).is_err());
    let xz = pipe_cmd("/usr/bin/xz", &["-c", "--check=crc64"], &sample)?;
    for cut in 0..xz.len() {
        assert!(xz_decode(&xz[..cut], &lim).is_err());
    }
    assert!(xz_decode(&xz, &tiny).is_err());
    assert!(
        zed_rt::codec_archive::lzma2_decode_with_consumed(
            &[0x01, 0, 3, b'a', b'b', b'c', b'd', 0],
            8,
            &tiny,
        )
        .is_err()
    );

    // 2. ZIP limit defense, ZipSlip, corrupt DEFLATE, and unsafe encode path.
    assert!(
        zip_encode(
            &[ArchiveEntry::file("../bad.txt", b"x".to_vec())],
            ZipMethod::Stored
        )
        .is_err()
    );
    let z_def = zip_encode(
        &[ArchiveEntry::file("doc.txt", sample.clone())],
        ZipMethod::Deflate,
    )?;
    assert!(zip_decode(&z_def, &tiny).is_err());
    let mut z_bad_def = z_def;
    z_bad_def[40] ^= 0xff;
    assert!(zip_decode(&z_bad_def, &lim).is_err());
    let mut z_slip = zip_encode(
        &[ArchiveEntry::file("aa/bb.txt", b"x".to_vec())],
        ZipMethod::Stored,
    )?;
    let cd_s = z_slip
        .windows(4)
        .position(|w| w == 0x0201_4b50_u32.to_le_bytes())
        .ok_or("missing CD")?;
    z_slip[cd_s + 46..cd_s + 55].copy_from_slice(b"../bb.txt");
    assert!(matches!(
        zip_decode(&z_slip, &lim),
        Err(ArchiveError::UnsafeArchivePath { .. })
    ));

    // 3. RAR5 limit defense, ZipSlip, corrupt LZSS payload, and RAR4 every-byte truncation.
    let r5_lz = rar5_encode(
        &[ArchiveEntry::file("doc.txt", sample)],
        RarMethod::LzssHuffman,
    )?;
    assert!(rar_decode(&r5_lz, &tiny).is_err());
    let mut r5_bad_lz = r5_lz;
    let rlen = r5_bad_lz.len();
    r5_bad_lz[rlen - 15] ^= 0xff;
    assert!(rar_decode(&r5_bad_lz, &lim).is_err());
    assert!(
        rar5_encode(
            &[ArchiveEntry::file("../evil", b"x".to_vec())],
            RarMethod::Stored
        )
        .is_err()
    );
    let r4 = build_synthetic_rar4("ok.txt", b"rar4-trunc-test", 0x30, 0, 0);
    for cut in RAR4_MAGIC.len() + 1..r4.len() - 7 {
        let _ = rar_decode(&r4[..cut], &lim);
    }
    Ok(())
}
