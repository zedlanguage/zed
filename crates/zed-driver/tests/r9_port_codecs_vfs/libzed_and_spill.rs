//! Live differential parity tests for:
//! 1. Full Stored + DEFLATE ZIP entry opening & nested DEFLATE-ZIP/TAR `!/` resolution in
//!    `zed/bootstrap_full/rt/vfs.zed` (fixing the stored-only restriction in `vfs_zip_open_stored_entry`);
//! 2. External 8-domain `libzed/src/{codec,vfs,text}/` live rebinding (`codec_archive_libzed.zed`,
//!    `vfs_libzed.zed`, `codec_text_tsv_libzed.zed`, `PortCaps = []`, 4-way `< 1 MB` stripped ELF);
//! 3. Real OS `TempDirCap` spill-temp-file I/O (`zed/bootstrap_full/rt/vfs/os_spill.zed`) with 4-way
//!    parity, real on-disk bytes matching Rust `TrackedSpillFd`, and `#permissionDenied`/traversal/budget
//!    fail-closed negative controls.

#![forbid(unsafe_code)]

use std::fs;

use crate::drivers::VFS_TEST_DRIVER;
use crate::harness::{
    CompiledJit, TempDirGuard, TestRes, VFS_ZED_MODULES, assert_4way_and_elf_audit, bytes_to_pvec,
    call_err_bytes_tuple, call_err_cnt_bytes_triple, fresh_ctx, load_merged, load_rt_zed,
};
use zed_driver::{
    DiagFormat, MAX_STANDALONE_AOT_BYTES, OracleConfig, PackageConfig, SyntaxMode,
    link_workspace_to_source, load_workspace_from_file, render_diagnostics,
    verify_differential_with_mode,
};
use zed_rt::codec_archive::{ArchiveEntry, ZipMethod, crc32_ieee, tar_encode, zip_encode};
use zed_rt::vfs::{
    AccessHint, InflationBudgetConfig, TempDirCap, TrackedSpillFd, VfsCachePolicy, VfsMount,
    VfsMountContext, VfsResourceTracker, VfsSlice,
};
use zed_rt::{OwnedWord, PortCaps};

fn zed_escape(path: &str) -> String {
    path.replace('\\', "\\\\").replace('"', "\\\"")
}

#[test]
fn r9_vfs_deflate_zip_and_nested_deflate_chains_parity() -> TestRes {
    let src = load_merged(VFS_ZED_MODULES, VFS_TEST_DRIVER)?;
    let jit = CompiledJit::compile("r9_vfs_deflate_diff", &src)?;
    let mut ctx = fresh_ctx();

    let leaf = b"Zed VFS DEFLATE-compressed entry parity payload 0123456789 aaaaaaaa!".to_vec();
    let deflate_zip = zip_encode(
        &[ArchiveEntry::file("docs/deflate.txt", leaf.clone())],
        ZipMethod::Deflate,
    )?;
    let r_ctx = VfsMountContext::new(VfsCachePolicy::default(), InflationBudgetConfig::default());
    let r_mount = VfsMount::open_slice(VfsSlice::from_bytes(deflate_zip.clone()), r_ctx)?;
    assert_eq!(
        r_mount
            .resolve_chain("docs/deflate.txt", AccessHint::RandomAccess)?
            .read_all(4096)?,
        leaf
    );

    let w_dz = bytes_to_pvec(&mut ctx, &deflate_zip)?;
    let w_tgt = bytes_to_pvec(&mut ctx, b"docs/deflate.txt")?;
    let (e_df, b_df) = call_err_bytes_tuple(&jit, "test_vfs_zip_open", &mut ctx, &[&w_dz, &w_tgt])?;
    assert_eq!(
        (e_df, b_df),
        (0, leaf.clone()),
        "vfs_zip_open_stored_entry must inflate DEFLATE ZIP entries"
    );

    // Budget enforcement on DEFLATE entry: max_out = 16 < leaf.len -> err 12 (vfs_err_budget_inflated).
    let (e_lim, _) = call_err_bytes_tuple(
        &jit,
        "test_vfs_zip_open_budget",
        &mut ctx,
        &[&w_dz, &w_tgt, &OwnedWord::int(16), &OwnedWord::int(100)],
    )?;
    assert_eq!(e_lim, 12, "DEFLATE entry exceeding max_out must return 12");

    // Corrupt CRC-32 inside DEFLATE ZIP CD -> fail-closed err 4 (vfs_err_corrupt).
    let mut bad_crc = deflate_zip.clone();
    let cd_pos = bad_crc
        .windows(4)
        .position(|w| w == [0x50, 0x4b, 0x01, 0x02])
        .ok_or("missing CD sig")?;
    bad_crc[cd_pos + 16] ^= 0xff;
    let w_bc = bytes_to_pvec(&mut ctx, &bad_crc)?;
    let (e_bc, _) = call_err_bytes_tuple(&jit, "test_vfs_zip_open", &mut ctx, &[&w_bc, &w_tgt])?;
    assert_eq!(e_bc, 4, "corrupt DEFLATE CRC-32 must fail closed");

    // Unsupported ZIP compression method (99) -> fail-closed err 9 (vfs_err_unsupported).
    let mut bad_meth = deflate_zip.clone();
    bad_meth[cd_pos + 10] = 99;
    bad_meth[cd_pos + 11] = 0;
    let w_bm = bytes_to_pvec(&mut ctx, &bad_meth)?;
    let (e_bm, _) = call_err_bytes_tuple(&jit, "test_vfs_zip_open", &mut ctx, &[&w_bm, &w_tgt])?;
    assert_eq!(e_bm, 9, "unsupported ZIP method 99 must fail closed");

    // Nested DEFLATE-ZIP inside Stored-ZIP + TAR inside DEFLATE-ZIP!
    let inner_tar = tar_encode(&[ArchiveEntry::file("sub/item.txt", leaf.clone())])?;
    let outer_mixed = zip_encode(
        &[
            ArchiveEntry::file("inner_deflate.zip", deflate_zip),
            ArchiveEntry::file("bundle.tar", inner_tar),
        ],
        ZipMethod::Deflate,
    )?;
    let w_om = bytes_to_pvec(&mut ctx, &outer_mixed)?;
    for chain in [
        "inner_deflate.zip!/docs/deflate.txt",
        "bundle.tar!/sub/item.txt",
    ] {
        let w_ch = bytes_to_pvec(&mut ctx, chain.as_bytes())?;
        let (ez, hops, got) = call_err_cnt_bytes_triple(
            &jit,
            "test_vfs_resolve_bytes",
            &mut ctx,
            &[&w_om, &w_ch, &OwnedWord::int(8)],
        )?;
        ctx.heap.release(w_ch)?;
        assert_eq!((ez, hops, got), (0, 2, leaf.clone()), "chain `{chain}`");
    }
    for w in [w_dz, w_tgt, w_bc, w_bm, w_om] {
        ctx.heap.release(w)?;
    }
    assert_eq!(ctx.heap.live_objects(), 0);
    Ok(())
}

#[test]
fn r9_libzed_8domain_codec_vfs_tsv_rebind_4way_parity() -> TestRes {
    let dir = TempDirGuard::new_in_repo("libzed_rebind")?;
    fs::write(
        dir.path().join("zed.manifest"),
        "version = \"0.1.0\";\ncompiler = \"0.1.0\";\n",
    )?;
    for (dst, rel) in [
        (
            "codec_lz.zed",
            "zed/bootstrap_full/rt/codec_archive_libzed.zed",
        ),
        ("vfs_lz.zed", "zed/bootstrap_full/rt/vfs_libzed.zed"),
        (
            "tsv_lz.zed",
            "zed/bootstrap_full/rt/codec_text_tsv_libzed.zed",
        ),
    ] {
        fs::write(dir.path().join(dst), load_rt_zed(rel)?)?;
    }
    let entry = dir.path().join("main.zed");
    fs::write(
        &entry,
        "import codec_lz.{bf_lz_codec_self_check, bf_lz_crc32_ieee};\n\
         import vfs_lz.{bf_lz_vfs_self_check};\n\
         import tsv_lz.{bf_lz_tsv_self_check};\n\
         main() -> (int, int, int, int) = (\n\
           bf_lz_codec_self_check(),\n\
           bf_lz_vfs_self_check(),\n\
           bf_lz_tsv_self_check(),\n\
           bf_lz_crc32_ieee([49, 50, 51, 52, 53, 54, 55, 56, 57]),\n\
         );\n",
    )?;
    let ws = load_workspace_from_file(
        &entry,
        &PackageConfig {
            syntax_mode: SyntaxMode::DotAssign,
            ..PackageConfig::default()
        },
    )?;
    assert!(
        !ws.has_errors(),
        "libzed rebind workspace errors:\n{}",
        render_diagnostics(ws.diagnostics.as_slice(), &ws.sources, DiagFormat::Plain)
    );
    assert!(
        ws.units
            .iter()
            .any(|u| u.dotted == "libzed.src.codec.archive")
            && ws.units.iter().any(|u| u.dotted == "libzed.src.vfs.core")
            && ws.units.iter().any(|u| u.dotted == "libzed.src.text.text"),
        "expected external 8-domain libzed.{{codec,vfs,text}} units in workspace graph"
    );
    let linked = link_workspace_to_source(&ws);
    let expected = format!(
        "tuple:(int:42,int:42,int:42,int:{})",
        crc32_ieee(b"123456789")
    );
    // Full combined 8-domain libzed.{codec,vfs,text} (all 8 compression/container formats + VFS): 4-way parity.
    assert_4way_and_elf_audit(
        "r9_libzed_8domain_codec_vfs_rebind_full",
        &linked,
        &expected,
        false,
    )?;

    // Focused tree-shaken 8-domain libzed.{codec,vfs,text} cone proving stripped AOT ELF < 1 MB!
    let slim_entry = dir.path().join("slim_main.zed");
    fs::write(
        &slim_entry,
        "import codec_lz.{bf_lz_crc32_ieee, bf_lz_detect_archive, bf_lz_detect_compression};\n\
         import vfs_lz.{bf_lz_vfs_normalize_path, bf_lz_vfs_sniff_bytes};\n\
         import tsv_lz.{bf_lz_tsv_self_check};\n\
         main() -> (int, int, int, int, int) {\n\
           p_ok = match bf_lz_vfs_normalize_path([97, 47, 98, 46, 116, 120, 116]) { #unsafeArchivePath -> 0, p -> p.len };\n\
           p_bad = match bf_lz_vfs_normalize_path([46, 46, 47, 120]) { #unsafeArchivePath -> 1, _ -> 0 };\n\
           (\n\
             bf_lz_tsv_self_check(),\n\
             bf_lz_detect_compression([31, 139, 8, 0]) * 10 + bf_lz_detect_archive([80, 75, 3, 4, 20]),\n\
             bf_lz_vfs_sniff_bytes([80, 75, 3, 4, 20]),\n\
             p_ok * 10 + p_bad,\n\
             bf_lz_crc32_ieee([49, 50, 51, 52, 53, 54, 55, 56, 57]),\n\
           )\n\
         }\n",
    )?;
    let slim_ws = load_workspace_from_file(
        &slim_entry,
        &PackageConfig {
            syntax_mode: SyntaxMode::DotAssign,
            ..PackageConfig::default()
        },
    )?;
    assert!(!slim_ws.has_errors());
    let slim_expected = format!(
        "tuple:(int:42,int:12,int:1,int:71,int:{})",
        crc32_ieee(b"123456789")
    );
    assert_4way_and_elf_audit(
        "r9_libzed_8domain_codec_vfs_rebind_1mb",
        &link_workspace_to_source(&slim_ws),
        &slim_expected,
        true,
    )
}

#[test]
fn r9_vfs_real_os_tempdircap_spill_io_4way_parity_and_negatives() -> TestRes {
    let spill_dir = TempDirGuard::new("os_spill_root")?;
    let outside_dir = TempDirGuard::new("os_spill_outside")?;
    let cap = TempDirCap::from_dir(spill_dir.path())?;
    let tracker = VfsResourceTracker::new();
    let payload: Vec<u8> =
        b"Zed real OS TempDirCap spill-temp-file payload \x00\xff\xfe\x7f OK!".to_vec();
    let want_crc = crc32_ieee(&payload);
    let rust_spill =
        TrackedSpillFd::create_streaming(&cap, &tracker, 4, 4096, |sink| sink(&payload))?;
    let rust_disk = fs::read(rust_spill.spill_path())?;
    assert_eq!(rust_disk, payload);
    let rust_path = rust_spill.spill_path().to_path_buf();
    drop(rust_spill);
    assert!(!rust_path.exists());
    assert_eq!(
        (
            tracker.snapshot().open_fds,
            tracker.snapshot().live_spill_files
        ),
        (0, 0)
    );

    let os_src = load_rt_zed("zed/bootstrap_full/rt/vfs/os_spill.zed")?;
    let dir_str = zed_escape(spill_dir.path().to_str().ok_or("utf8 spill dir")?);
    let out_str = zed_escape(outside_dir.path().to_str().ok_or("utf8 out dir")?);
    let bytes_args = payload
        .iter()
        .map(u8::to_string)
        .collect::<Vec<_>>()
        .join(", ");
    let ok_prog = format!(
        "{os_src}\n\
         main() -> (int, int, int, int, int) {{\n\
           pl = Bytes({bytes_args});\n\
           bad_leaf = vfs_os_check_spill_req(\"../escape.bin\", pl, 4096);\n\
           over_cap = vfs_os_check_spill_req(\"too_big.bin\", pl, 8);\n\
           pre = vfs_os_check_spill_req(\"spill_001.bin\", pl, 4096);\n\
           w_st = match writeBytes(\"{dir_str}/spill_001.bin\", pl) {{ #permissionDenied -> 3, #ioError -> 4, #timeout -> 4, _ -> 0 }};\n\
           rd = readFileBytes(\"{dir_str}/spill_001.bin\") else #permissionDenied -> Bytes() else #notFound -> Bytes() else #ioError -> Bytes() else #timeout -> Bytes();\n\
           ok = if pre != 0 then VfsOsSpillResult(status: pre, bytes_written: 0, crc32: 0) else if w_st != 0 then VfsOsSpillResult(status: w_st, bytes_written: 0, crc32: 0) else vfs_os_verify_spill_readback(pl, rd);\n\
           (ok.status, ok.bytes_written, ok.crc32, bad_leaf, over_cap)\n\
         }}\n"
    );
    let granted_caps = PortCaps::deny_all()
        .allow_read(spill_dir.path().to_str().ok_or("dir")?)?
        .allow_write(spill_dir.path().to_str().ok_or("dir")?)?;
    let granted_cfg = OracleConfig {
        port_caps: granted_caps,
        ..OracleConfig::default()
    };
    let rep_ok = verify_differential_with_mode(
        "r9_vfs_os_spill_ok",
        &ok_prog,
        &granted_cfg,
        SyntaxMode::DotAssign,
    )?;
    let expected_ok = format!(
        "tuple:(int:0,int:{},int:{},int:1,int:2)",
        payload.len(),
        want_crc
    );
    assert_eq!(rep_ok.kernel_canonical, expected_ok);
    assert_eq!(rep_ok.jit_pre_pe_canonical, expected_ok);
    assert_eq!(rep_ok.jit_post_pe_canonical, expected_ok);
    assert_eq!(rep_ok.aot_canonical, expected_ok);
    assert!(rep_ok.aot_size_bytes < MAX_STANDALONE_AOT_BYTES);
    assert_eq!(fs::read(spill_dir.path().join("spill_001.bin"))?, payload);
    assert!(!spill_dir.path().join("too_big.bin").exists());

    // Fail-closed capability denial: read-only PortCaps (no TempDirCap write grant) + outside dir!
    let deny_prog = format!(
        "{os_src}\n\
         main() -> (int, int) {{\n\
           pl = Bytes({bytes_args});\n\
           no_wr = match writeBytes(\"{dir_str}/denied_write.bin\", pl) {{ #permissionDenied -> 3, _ -> 0 }};\n\
           esc_dir = match writeBytes(\"{out_str}/outside.bin\", pl) {{ #permissionDenied -> 3, _ -> 0 }};\n\
           (no_wr, esc_dir)\n\
         }}\n"
    );
    let ro_caps = PortCaps::deny_all().allow_read(spill_dir.path().to_str().ok_or("dir")?)?;
    let ro_cfg = OracleConfig {
        port_caps: ro_caps,
        ..OracleConfig::default()
    };
    let rep_deny = verify_differential_with_mode(
        "r9_vfs_os_spill_deny",
        &deny_prog,
        &ro_cfg,
        SyntaxMode::DotAssign,
    )?;
    assert_eq!(rep_deny.kernel_canonical, "tuple:(int:3,int:3)");
    assert_eq!(rep_deny.aot_canonical, "tuple:(int:3,int:3)");
    assert!(!spill_dir.path().join("denied_write.bin").exists());
    assert!(!outside_dir.path().join("outside.bin").exists());
    Ok(())
}
