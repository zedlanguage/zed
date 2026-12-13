//! Pure-Zed AArch64 (`zed/backend/arm64_full/`) ELF64 and Mach-O 64 object emission
//! and independent header/symbol verification wired into `zed-driver`.

#![forbid(unsafe_code)]

use std::error::Error;
use std::ffi::OsStr;
use std::path::Path;

use zed_codegen::{JitConfig, JitModule, OptLevel, inspect_elf_summary, list_elf_symbols};
use zed_rt::{DEFAULT_STACK_LIMIT, ObjTag, RtContext};
use zed_syntax::SyntaxMode;

use crate::pure_zed_be::{
    PureZedArch, PureZedBeError, PureZedObjectFormat, PureZedObjectOutput, cache,
};
use crate::{PackageConfig, compile_workspace_file, inspect_elf64};

const EM_AARCH64: u16 = 183;
const MACHO64_MAGIC_LE: u32 = 0xFEED_FACF;
const CPU_TYPE_ARM64: u32 = 0x0100_000C;

type BoxErr = Box<dyn Error>;

fn arm64_err(err: BoxErr) -> PureZedBeError {
    PureZedBeError::Arm64EmitFailed(err.to_string())
}

/// Emits and independently verifies an AArch64 relocatable object (`ELF64` or `Mach-O 64`)
/// directly through the pure-Zed `zed/backend/arm64_full/` backend.
pub fn emit_pure_zed_arm64_object(
    format: PureZedObjectFormat,
) -> Result<PureZedObjectOutput, PureZedBeError> {
    let env_root = std::env::var_os(crate::pure_zed_be::ENV_PURE_ZED_ROOT);
    emit_pure_zed_arm64_object_with_env(env_root.as_deref(), format)
}

pub(crate) fn emit_pure_zed_arm64_object_with_env(
    env_root: Option<&OsStr>,
    format: PureZedObjectFormat,
) -> Result<PureZedObjectOutput, PureZedBeError> {
    let root = cache::discover_pure_zed_root_with_env(env_root)?;
    let suite_path = root.join("zed/backend/arm64_full/suite.zed");
    emit_pure_zed_arm64_object_from_suite(&suite_path, format)
}

pub(crate) fn emit_pure_zed_arm64_object_from_suite(
    suite_path: &Path,
    format: PureZedObjectFormat,
) -> Result<PureZedObjectOutput, PureZedBeError> {
    let bytes = emit_arm64_bytes(suite_path, format).map_err(arm64_err)?;
    validate_arm64_object(bytes, format)
}

fn emit_arm64_bytes(suite_path: &Path, format: PureZedObjectFormat) -> Result<Vec<u8>, BoxErr> {
    let cfg = PackageConfig {
        syntax_mode: SyntaxMode::DotAssign,
        ..PackageConfig::default()
    };
    let cw = compile_workspace_file(suite_path, cfg)?;
    let unit = cw.require_compiled()?;
    let res = unit.residual().ok_or("missing residual ZIR")?;
    let jit = JitModule::compile(
        &res.residual_module,
        &res.residual_rc_plan,
        JitConfig {
            atoms: unit.atoms,
            opt_level: OptLevel::Speed,
            ..JitConfig::default()
        },
    )?;

    let fn_name = match format {
        PureZedObjectFormat::Elf64 => "emit_suite_elf64",
        PureZedObjectFormat::MachO64 => "emit_suite_macho64",
    };
    let sym = unit
        .interner
        .get(fn_name)
        .ok_or_else(|| format!("missing `{fn_name}`"))?;

    invoke_byte_array_fn(&jit, sym)
}

fn invoke_byte_array_fn(jit: &JitModule, sym: zed_intern::SymId) -> Result<Vec<u8>, BoxErr> {
    let mut ctx = RtContext::new(DEFAULT_STACK_LIMIT);
    let out = jit.call_by_name_owned(sym, &mut ctx, &[])?;
    let extracted = extract_u8_vec(&ctx, &out);
    let _ = ctx.heap.release(out);
    check_no_rc_leak(ctx.heap.live_objects())?;
    extracted
}

pub(crate) fn check_no_rc_leak(live: u64) -> Result<(), BoxErr> {
    if live != 0 {
        return Err(format!("arm64_full emission leaked {live} RC heap object(s)").into());
    }
    Ok(())
}

pub(crate) fn extract_u8_vec(ctx: &RtContext, word: &zed_rt::OwnedWord) -> Result<Vec<u8>, BoxErr> {
    let w = word.as_ref(&ctx.heap)?;
    let items = match ctx.heap.inspect_obj_tag(w)? {
        ObjTag::PVecRoot => ctx.heap.inspect_pvec_items(w).unwrap_or_default(),
        ObjTag::Array => ctx.heap.inspect_array_items(w).unwrap_or_default(),
        ObjTag::FlatI64 | ObjTag::FlatF64 => ctx.heap.inspect_flat_items(w).unwrap_or_default(),
        other => return Err(format!("unexpected arm64_full return tag `{other:?}`").into()),
    };
    let mut bytes = Vec::with_capacity(items.len());
    for item in items {
        let v = item
            .as_word()
            .as_int()
            .ok_or("non-int byte element in arm64_full output")?;
        let b = u8::try_from(v).map_err(|_| format!("byte `{v}` out of range"))?;
        bytes.push(b);
    }
    Ok(bytes)
}

pub(crate) fn validate_arm64_object(
    bytes: Vec<u8>,
    format: PureZedObjectFormat,
) -> Result<PureZedObjectOutput, PureZedBeError> {
    validate_arm64_object_inner(bytes, format).map_err(arm64_err)
}

fn validate_arm64_object_inner(
    bytes: Vec<u8>,
    format: PureZedObjectFormat,
) -> Result<PureZedObjectOutput, BoxErr> {
    match format {
        PureZedObjectFormat::Elf64 => {
            if bytes.len() < 64 || &bytes[..4] != b"\x7fELF" || bytes[4] != 2 {
                return Err("arm64_full ELF64 output failed magic/class check".into());
            }
            let machine = u16::from_le_bytes([bytes[18], bytes[19]]);
            if machine != EM_AARCH64 {
                return Err(
                    format!("expected EM_AARCH64 ({EM_AARCH64}), got e_machine={machine}").into(),
                );
            }
            let info = inspect_elf64(&bytes)?;
            let summary = inspect_elf_summary(&bytes).unwrap_or_default();
            Ok(PureZedObjectOutput {
                bytes,
                arch: PureZedArch::Aarch64,
                format,
                compiler_bin: None,
                compiler_origin: None,
                defined_symbols: info.defined.into_iter().map(|s| s.name).collect(),
                undefined_symbols: info.undefined,
                text_bytes: summary.text_bytes,
                rodata_bytes: summary.rodata_bytes,
            })
        }
        PureZedObjectFormat::MachO64 => {
            if bytes.len() < 32 {
                return Err("arm64_full Mach-O 64 output truncated".into());
            }
            let magic = u32::from_le_bytes([bytes[0], bytes[1], bytes[2], bytes[3]]);
            let cputype = u32::from_le_bytes([bytes[4], bytes[5], bytes[6], bytes[7]]);
            if magic != MACHO64_MAGIC_LE || cputype != CPU_TYPE_ARM64 {
                return Err(format!(
                    "invalid Mach-O 64 ARM64 header: magic=0x{magic:08x}, cputype=0x{cputype:08x}"
                )
                .into());
            }
            let summary = inspect_elf_summary(&bytes)?;
            let syms = list_elf_symbols(&bytes).unwrap_or_default();
            Ok(PureZedObjectOutput {
                bytes,
                arch: PureZedArch::Aarch64,
                format,
                compiler_bin: None,
                compiler_origin: None,
                defined_symbols: syms,
                undefined_symbols: Vec::new(),
                text_bytes: summary.text_bytes,
                rodata_bytes: summary.rodata_bytes,
            })
        }
    }
}
