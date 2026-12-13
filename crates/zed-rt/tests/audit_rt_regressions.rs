//! Regression tests for zed-rt security, capability confinement, and archive codec bugs.

#![forbid(unsafe_code)]

use std::error::Error;
use std::time::{Duration, SystemTime, UNIX_EPOCH};

use zed_rt::codec_archive::{ArchiveError, ArchiveLimits, RAR4_MAGIC, RAR5_MAGIC, rar_decode};
use zed_rt::port_fs::{FsError, SandboxedFs};
use zed_rt::ports::{PortError, RtPortHost};
use zed_rt::vfs::crc32_ieee;
use zed_rt::{IoReason, PortCaps, StdPortHost};

type Res = Result<(), Box<dyn Error>>;

fn unique_temp_dir(tag: &str) -> Result<std::path::PathBuf, Box<dyn Error>> {
    let nanos = SystemTime::now().duration_since(UNIX_EPOCH)?.as_nanos();
    let dir =
        std::env::temp_dir().join(format!("zed_rt_audit_{tag}_{}_{nanos}", std::process::id()));
    std::fs::create_dir_all(&dir)?;
    Ok(dir)
}

#[cfg(unix)]
#[test]
fn std_port_host_file_list_rejects_swapped_grant_symlink() -> Res {
    use std::os::unix::fs::symlink;

    let root = unique_temp_dir("symlink_list")?;
    let allowed = root.join("allowed");
    let secret = root.join("secret");
    std::fs::create_dir_all(&allowed)?;
    std::fs::create_dir_all(&secret)?;
    std::fs::write(allowed.join("ok.txt"), b"ok")?;
    std::fs::write(secret.join("secret.txt"), b"classified")?;

    let link = root.join("grant_link");
    symlink(&allowed, &link)?;
    let link_str = link.to_string_lossy().into_owned();

    let caps = PortCaps::deny_all().allow_read(&link_str)?;
    let mut host = StdPortHost::new(caps);

    // Swap the grant symlink to point outside the startup-pinned canonical root.
    std::fs::remove_file(&link)?;
    symlink(&secret, &link)?;

    let res = host.file_list(&link_str);
    let _ = std::fs::remove_dir_all(&root);
    match res {
        Err(PortError::PermissionDenied { capability, .. }) => {
            assert_eq!(capability, "fs.read");
            Ok(())
        }
        other => {
            Err(format!("expected PermissionDenied after grant symlink swap, got {other:?}").into())
        }
    }
}

fn write_vint(mut val: u64, out: &mut Vec<u8>) {
    loop {
        let mut b = (val & 0x7f) as u8;
        val >>= 7;
        if val != 0 {
            b |= 0x80;
        }
        out.push(b);
        if val == 0 {
            break;
        }
    }
}

fn push_rar5_block(htype: u64, hflags: u64, body: &[u8], data: &[u8], out: &mut Vec<u8>) {
    let mut inner = Vec::new();
    write_vint(htype, &mut inner);
    write_vint(hflags, &mut inner);
    if (hflags & 2) != 0 {
        write_vint(data.len() as u64, &mut inner);
    }
    inner.extend_from_slice(body);
    let mut sized = Vec::new();
    write_vint(inner.len() as u64, &mut sized);
    sized.extend_from_slice(&inner);
    let crc = crc32_ieee(&sized);
    out.extend_from_slice(&crc.to_le_bytes());
    out.extend_from_slice(&sized);
    out.extend_from_slice(data);
}

#[test]
fn rar5_lzss_rejects_empty_block_underflow() -> Res {
    // Corrupt 0-byte RAR5 LZSS block with pad_bits = 7:
    // flags = 0x40 (last_block=1, byte_count=1, pad_bits=7),
    // csum  = 0x5a ^ 0x40 ^ 0x00 = 0x1a, bsize = 0x00.
    let packed = [0x40_u8, 0x1a, 0x00];
    let mut archive = Vec::new();
    archive.extend_from_slice(&RAR5_MAGIC);
    push_rar5_block(1, 0, &[0], &[], &mut archive);
    let mut body = Vec::new();
    write_vint(4, &mut body); // fflags = CRC32 present
    write_vint(1, &mut body); // uncomp_size = 1
    write_vint(0, &mut body);
    body.extend_from_slice(&crc32_ieee(b"x").to_le_bytes());
    write_vint(1 << 7, &mut body); // method = 1 (LZSS)
    write_vint(1, &mut body);
    write_vint(5, &mut body);
    body.extend_from_slice(b"a.txt");
    push_rar5_block(2, 2, &body, &packed, &mut archive);
    push_rar5_block(5, 0, &[0], &[], &mut archive);

    let err = rar_decode(&archive, &ArchiveLimits::default());
    match err {
        Err(ArchiveError::CorruptData { why, .. }) if why.contains("underflow") => Ok(()),
        other => Err(
            format!("expected CorruptData underflow for empty RAR5 block, got {other:?}").into(),
        ),
    }
}

#[test]
fn rar4_decode_handles_lhd_large_64bit_sizes() -> Res {
    let payload = b"hello rar4 large";
    let name = b"hello.txt";
    // RAR4 file header with LHD_LARGE (0x0100) | LONG_BLOCK (0x8000):
    // 32-byte base header + 8-byte HIGH_PACK_SIZE/HIGH_UNP_SIZE + filename.
    let hsize = (32 + 8 + name.len()) as u16;
    let hflags: u16 = 0x8100;
    let mut hdr = Vec::with_capacity(usize::from(hsize));
    hdr.extend_from_slice(&0u16.to_le_bytes()); // CRC placeholder
    hdr.push(0x74); // HEAD_FILE
    hdr.extend_from_slice(&hflags.to_le_bytes());
    hdr.extend_from_slice(&hsize.to_le_bytes());
    hdr.extend_from_slice(&(payload.len() as u32).to_le_bytes()); // PACK_SIZE
    hdr.extend_from_slice(&(payload.len() as u32).to_le_bytes()); // UNP_SIZE
    hdr.push(3); // HOST_OS = Unix
    hdr.extend_from_slice(&crc32_ieee(payload).to_le_bytes()); // FILE_CRC
    hdr.extend_from_slice(&0u32.to_le_bytes()); // FTIME
    hdr.push(29); // UNP_VER
    hdr.push(0x30); // METHOD = Store
    hdr.extend_from_slice(&(name.len() as u16).to_le_bytes()); // NAME_SIZE
    hdr.extend_from_slice(&0u32.to_le_bytes()); // ATTR
    // LHD_LARGE 64-bit high size fields (8 bytes before filename).
    hdr.extend_from_slice(&0u32.to_le_bytes()); // HIGH_PACK_SIZE
    hdr.extend_from_slice(&0u32.to_le_bytes()); // HIGH_UNP_SIZE
    hdr.extend_from_slice(name);
    let hcrc = (crc32_ieee(&hdr[2..]) & 0xffff) as u16;
    hdr[0..2].copy_from_slice(&hcrc.to_le_bytes());

    let mut archive = Vec::new();
    archive.extend_from_slice(&RAR4_MAGIC);
    archive.extend_from_slice(&hdr);
    archive.extend_from_slice(payload);

    let entries = rar_decode(&archive, &ArchiveLimits::default())?;
    assert_eq!(entries.len(), 1);
    assert_eq!(entries[0].path, "hello.txt");
    assert_eq!(entries[0].data, payload);
    Ok(())
}

#[cfg(unix)]
#[test]
fn sandboxed_fs_read_file_rejects_fifo_without_blocking() -> Res {
    let root = unique_temp_dir("fifo_read")?;
    let fifo = root.join("pipe.fifo");
    let status = std::process::Command::new("mkfifo").arg(&fifo).status()?;
    assert!(status.success(), "mkfifo failed");

    let root_str = root.to_string_lossy().into_owned();
    let fifo_str = fifo.to_string_lossy().into_owned();
    let caps = PortCaps::deny_all().allow_read(&root_str)?;
    let fs = SandboxedFs::new(caps);

    let (tx, rx) = std::sync::mpsc::channel();
    let handle = std::thread::spawn(move || {
        let res = fs.read_file_bounded(&fifo_str, None);
        let _ = tx.send(res);
    });

    let outcome = rx.recv_timeout(Duration::from_secs(2));
    if outcome.is_err() {
        // Unblock the hung reader thread by briefly opening the write end of the FIFO.
        let _ = std::fs::OpenOptions::new().write(true).open(&fifo);
        let _ = handle.join();
        let _ = std::fs::remove_dir_all(&root);
        return Err("SandboxedFs::read_file_bounded blocked on FIFO without writer".into());
    }
    let _ = handle.join();
    let _ = std::fs::remove_dir_all(&root);

    let res = outcome?;
    match res {
        Err(FsError::Io {
            reason: IoReason::NotAFile,
            ..
        }) => Ok(()),
        other => Err(format!("expected FsError::Io(NotAFile) on FIFO, got {other:?}").into()),
    }
}
