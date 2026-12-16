//! Stage-2 == Stage-3 deterministic self-hosting fixpoint attestation (`TOOL-02`).
//!
//! Ensures that a bootstrapped `stage2` pure-Zed compiler reproduces itself
//! byte-for-byte when compiling `stage3`, emitting a BLAKE3 attestation sidecar
//! and failing closed on any divergence or empty artifact.

#![forbid(unsafe_code)]

use std::fs;
use std::path::{Path, PathBuf};
use std::process::Command;

use crate::CompiledUnit;
use crate::agent_targets_triples::ReleaseTargetTriple;

use super::{PureZedBeError, PureZedConfig, be_io, link};

/// Deterministic BLAKE3 attestation proving `stage2 == stage3` byte-for-byte.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct BootstrapFixpointAttestation {
    /// Hex-encoded BLAKE3 digest of the `stage2` binary.
    pub stage2_blake3: String,
    /// Hex-encoded BLAKE3 digest of the `stage3` binary.
    pub stage3_blake3: String,
    /// Byte length of the `stage2` binary.
    pub stage2_bytes: usize,
    /// Byte length of the `stage3` binary.
    pub stage3_bytes: usize,
    /// `true` iff `stage2` and `stage3` are non-empty and byte-identical.
    pub fixpoint_matched: bool,
}

/// Computes the deterministic lowercase hex BLAKE3 digest of `bytes`.
#[must_use]
pub fn blake3_hex(bytes: &[u8]) -> String {
    let mut h = zed_hash::Hasher::with_domain("zed.bootstrap_fixpoint.v1");
    h.write_bytes(bytes);
    h.finish().to_hex()
}

/// Verifies `stage2_bytes == stage3_bytes` and returns a signed BLAKE3 attestation.
///
/// Fails closed with [`PureZedBeError::ElfAuditFailed`] if either artifact is empty
/// or if any byte differs between `stage2` and `stage3`.
pub fn attest_stage2_stage3_bytes(
    stage2_bytes: &[u8],
    stage3_bytes: &[u8],
) -> Result<BootstrapFixpointAttestation, PureZedBeError> {
    if stage2_bytes.is_empty() || stage3_bytes.is_empty() {
        return Err(PureZedBeError::ElfAuditFailed(format!(
            "stage2/stage3 fixpoint verification failed: empty artifact \
             (stage2={} bytes, stage3={} bytes)",
            stage2_bytes.len(),
            stage3_bytes.len()
        )));
    }
    let stage2_blake3 = blake3_hex(stage2_bytes);
    let stage3_blake3 = blake3_hex(stage3_bytes);
    if stage2_bytes != stage3_bytes || stage2_blake3 != stage3_blake3 {
        return Err(PureZedBeError::ElfAuditFailed(format!(
            "stage2 != stage3 bootstrap fixpoint mismatch: \
             stage2={stage2_blake3} ({} B) vs stage3={stage3_blake3} ({} B)",
            stage2_bytes.len(),
            stage3_bytes.len()
        )));
    }
    Ok(BootstrapFixpointAttestation {
        stage2_blake3,
        stage3_blake3,
        stage2_bytes: stage2_bytes.len(),
        stage3_bytes: stage3_bytes.len(),
        fixpoint_matched: true,
    })
}

/// Reads `stage2_path` and `stage3_path` from disk and verifies byte-for-byte
/// Stage-2 == Stage-3 bootstrap fixpoint equality.
pub fn attest_stage2_stage3_files(
    stage2_path: &Path,
    stage3_path: &Path,
) -> Result<BootstrapFixpointAttestation, PureZedBeError> {
    let s2 = fs::read(stage2_path).map_err(be_io)?;
    let s3 = fs::read(stage3_path).map_err(be_io)?;
    attest_stage2_stage3_bytes(&s2, &s3)
}

/// Returns the canonical sidecar path (`<bin>.fixpoint.blake3`) for a cached compiler binary.
#[must_use]
pub fn fixpoint_sidecar_path(stage2_path: &Path) -> PathBuf {
    let mut os = stage2_path.as_os_str().to_os_string();
    os.push(".fixpoint.blake3");
    PathBuf::from(os)
}

/// Formats and atomically writes the canonical `0600` fixpoint attestation sidecar next to `stage2_path`.
pub fn write_fixpoint_attestation_sidecar(
    stage2_path: &Path,
    att: &BootstrapFixpointAttestation,
) -> Result<PathBuf, PureZedBeError> {
    let sidecar = fixpoint_sidecar_path(stage2_path);
    let body = format!(
        "stage2_blake3={}\nstage3_blake3={}\nstage2_bytes={}\nstage3_bytes={}\nfixpoint=verified\n",
        att.stage2_blake3, att.stage3_blake3, att.stage2_bytes, att.stage3_bytes
    );
    let mut tmp_os = sidecar.as_os_str().to_os_string();
    tmp_os.push(format!(".{}.tmp", std::process::id()));
    let tmp_path = PathBuf::from(tmp_os);
    fs::write(&tmp_path, body).map_err(be_io)?;
    #[cfg(unix)]
    {
        use std::os::unix::fs::PermissionsExt as _;
        fs::set_permissions(&tmp_path, fs::Permissions::from_mode(0o600)).map_err(be_io)?;
    }
    if let Err(err) = fs::rename(&tmp_path, &sidecar) {
        let _ = fs::remove_file(&tmp_path);
        return Err(be_io(err));
    }
    Ok(sidecar)
}

/// Verifies an existing `stage2` binary against its private `.fixpoint.blake3` sidecar.
pub fn verify_fixpoint_sidecar(
    stage2_path: &Path,
) -> Result<BootstrapFixpointAttestation, PureZedBeError> {
    let sidecar = fixpoint_sidecar_path(stage2_path);
    super::private_dir::verify_private_regular_file(&sidecar, false).map_err(be_io)?;
    let text = fs::read_to_string(&sidecar).map_err(be_io)?;
    let bytes = fs::read(stage2_path).map_err(be_io)?;
    if bytes.is_empty() {
        return Err(PureZedBeError::ElfAuditFailed(
            "fixpoint attestation rejected empty stage2 binary".to_owned(),
        ));
    }
    let actual_hash = blake3_hex(&bytes);
    let (mut s2_hash, mut s3_hash) = (None, None);
    let (mut s2_len, mut s3_len) = (None, None);
    let mut verified_flag = false;
    for line in text.lines() {
        if let Some(v) = line.strip_prefix("stage2_blake3=") {
            s2_hash = Some(v.trim().to_owned());
        } else if let Some(v) = line.strip_prefix("stage3_blake3=") {
            s3_hash = Some(v.trim().to_owned());
        } else if let Some(v) = line.strip_prefix("stage2_bytes=") {
            s2_len = v.trim().parse::<usize>().ok();
        } else if let Some(v) = line.strip_prefix("stage3_bytes=") {
            s3_len = v.trim().parse::<usize>().ok();
        } else if line.trim() == "fixpoint=verified" {
            verified_flag = true;
        }
    }
    let (Some(h2), Some(h3), Some(l2), Some(l3)) = (s2_hash, s3_hash, s2_len, s3_len) else {
        return Err(PureZedBeError::ElfAuditFailed(
            "malformed fixpoint attestation sidecar".to_owned(),
        ));
    };
    if !verified_flag || h2 != h3 || h2 != actual_hash || l2 != bytes.len() || l3 != bytes.len() {
        return Err(PureZedBeError::ElfAuditFailed(format!(
            "fixpoint attestation sidecar mismatch: expected {h2} ({l2} B), actual {actual_hash} ({} B)",
            bytes.len()
        )));
    }
    Ok(BootstrapFixpointAttestation {
        stage2_blake3: h2,
        stage3_blake3: h3,
        stage2_bytes: bytes.len(),
        stage3_bytes: bytes.len(),
        fixpoint_matched: true,
    })
}

pub(crate) fn build_bootstrap_stage_exe(
    compiler_bin: &Path,
    ws_root: &Path,
    rt_shim: &Path,
    entry_c: &Path,
    obj_path: &Path,
    out_exe: &Path,
    config: &PureZedConfig,
) -> Result<(), PureZedBeError> {
    let entry = ws_root.join("stage1_driver/main.zed");
    link::invoke_hermetic_emit_obj(compiler_bin, ws_root, &entry, obj_path)?;
    let mut cmd = Command::new("cc");
    cmd.args([
        "-O2",
        "-std=c99",
        "-no-pie",
        "-fno-strict-aliasing",
        "-Wl,--build-id=none",
    ]);
    if config.linker == zed_codegen::LinkerKind::Lld {
        cmd.arg("-fuse-ld=lld");
    }
    cmd.args([entry_c, rt_shim, obj_path])
        .arg("-o")
        .arg(out_exe);
    link::run_tool_checked(&mut cmd)?;
    link::strip_elf_binary(out_exe)?;
    link::audit_standalone_elf_file(out_exe, None, true)?;
    Ok(())
}

const DYNAMIC_CROSS_INPUT_FIELDS: &[&str] = &[
    "args", "stdin", "env", "files", "clock", "socket", "process", "net", "random",
];

/// Fails closed when a non-WASM cross-target program reads dynamic runtime inputs
/// or declares `@foreign`, preventing silent baking of host-JIT replay output (`TOOL-03`).
pub(crate) fn ensure_cross_replay_eligible(
    unit: &CompiledUnit,
    triple: ReleaseTargetTriple,
) -> Result<(), PureZedBeError> {
    for raw in 0..unit.staged.parsed.arena.decl_count() {
        let did = zed_syntax::ast::DeclId(raw as u32);
        if let Some(zed_syntax::ast::Decl::Annotated { annots, .. }) =
            unit.staged.parsed.arena.decl(did)
            && annots
                .iter()
                .any(|a| unit.interner.resolve(a.name) == Some("foreign"))
        {
            return Err(PureZedBeError::UnsupportedTargetFormat(format!(
                "cross-target replay for `{}` rejects dynamic `@foreign` declarations; compile natively on target or target `wasm32-wasi`",
                triple.as_str()
            )));
        }
    }
    for raw in 0..unit.staged.parsed.arena.expr_count() {
        let eid = zed_syntax::ast::ExprId(raw as u32);
        if let Some(
            zed_syntax::ast::Expr::Field { field, .. }
            | zed_syntax::ast::Expr::SafeField { field, .. },
        ) = unit.staged.parsed.arena.expr(eid)
        {
            let name = unit.interner.resolve(*field).unwrap_or("");
            if DYNAMIC_CROSS_INPUT_FIELDS.contains(&name) {
                return Err(PureZedBeError::UnsupportedTargetFormat(format!(
                    "cross-target replay for `{}` rejects dynamic runtime input `.{name}`; compile natively on target or target `wasm32-wasi`",
                    triple.as_str()
                )));
            }
        }
    }
    Ok(())
}
