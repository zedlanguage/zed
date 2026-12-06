//! ELF `.note.zed.native` read-only section codec (`design/05-06 §10.1(2)`)
//! and `PT_DYNAMIC` / `SHT_DYNAMIC` `DT_NEEDED` / `DT_RPATH` / `DT_RUNPATH` extraction.

#![forbid(unsafe_code)]

use object::read::elf::{Dyn, ElfFile, FileHeader, ProgramHeader, SectionHeader};
use object::write::{Object as WriteObject, StandardSegment};
use object::{
    Architecture, BinaryFormat, Endianness, Object, ObjectSection, SectionFlags, SectionKind, elf,
};
use zed_hash::Digest;

use super::error::FfiCallError;

/// Canonical ELF read-only note section name (`design/05-06 §10.1(2)`).
pub const NATIVE_NOTE_SECTION: &str = ".note.zed.native";

/// Standard ELF note owner string (4 bytes including trailing NUL).
pub const NATIVE_NOTE_OWNER: &[u8; 4] = b"ZED\0";

/// Standard ELF `n_type` identifier for Zed native-bundle closure digests.
pub const NATIVE_NOTE_TYPE: u32 = 0x5A45_4401;

/// Payload magic prefix inside the `.note.zed.native` descriptor (`"ZNAT"`).
pub const NATIVE_NOTE_MAGIC: &[u8; 4] = b"ZNAT";

/// Current wire format version of `.note.zed.native`.
pub const NATIVE_NOTE_VERSION: u16 = 1;

/// Flag bit indicating `--strict` transitive pin verification was enforced.
pub const NATIVE_NOTE_FLAG_STRICT: u16 = 0x0001;

const DESC_LEN: usize = 40; // 4 magic + 2 version + 2 flags + 32 digest
const NOTE_TOTAL_LEN: usize = 12 + 4 + DESC_LEN; // 12 Nhdr + 4 owner + 40 desc = 56 bytes

/// Decoded payload carried inside an ELF `.note.zed.native` section.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct NativeNotePayload {
    /// Wire format version (`NATIVE_NOTE_VERSION`).
    pub version: u16,
    /// Bitflags (e.g. `NATIVE_NOTE_FLAG_STRICT`).
    pub flags: u16,
    /// 32-byte framed BLAKE3 transitive loader-closure digest.
    pub closure_digest: Digest,
}

impl NativeNotePayload {
    /// Constructs a v1 payload carrying `closure_digest` and strictness flag.
    #[must_use]
    pub const fn new(closure_digest: Digest, strict: bool) -> Self {
        Self {
            version: NATIVE_NOTE_VERSION,
            flags: if strict { NATIVE_NOTE_FLAG_STRICT } else { 0 },
            closure_digest,
        }
    }

    /// Returns `true` iff `NATIVE_NOTE_FLAG_STRICT` is set.
    #[must_use]
    pub const fn is_strict(self) -> bool {
        (self.flags & NATIVE_NOTE_FLAG_STRICT) != 0
    }
}

/// Encodes `payload` into a standard 4-byte aligned ELF `SHT_NOTE` record (56 bytes).
#[must_use]
pub fn encode_native_note(payload: NativeNotePayload, endian: Endianness) -> Vec<u8> {
    let mut out = Vec::with_capacity(NOTE_TOTAL_LEN);
    write_u32(&mut out, NATIVE_NOTE_OWNER.len() as u32, endian);
    write_u32(&mut out, DESC_LEN as u32, endian);
    write_u32(&mut out, NATIVE_NOTE_TYPE, endian);
    out.extend_from_slice(NATIVE_NOTE_OWNER);
    out.extend_from_slice(NATIVE_NOTE_MAGIC);
    write_u16(&mut out, payload.version, endian);
    write_u16(&mut out, payload.flags, endian);
    out.extend_from_slice(payload.closure_digest.as_bytes());
    out
}

/// Decodes and validates a standard ELF `.note.zed.native` record.
pub fn decode_native_note(
    bytes: &[u8],
    endian: Endianness,
) -> Result<NativeNotePayload, FfiCallError> {
    if bytes.len() != NOTE_TOTAL_LEN {
        return Err(FfiCallError::InvalidNativeNote(format!(
            "expected {NOTE_TOTAL_LEN} bytes, got {}",
            bytes.len()
        )));
    }
    let namesz = read_u32(&bytes[0..4], endian);
    let descsz = read_u32(&bytes[4..8], endian);
    let ntype = read_u32(&bytes[8..12], endian);
    if namesz != NATIVE_NOTE_OWNER.len() as u32 {
        return Err(FfiCallError::InvalidNativeNote(format!(
            "unexpected n_namesz {namesz}"
        )));
    }
    if descsz != DESC_LEN as u32 {
        return Err(FfiCallError::InvalidNativeNote(format!(
            "unexpected n_descsz {descsz}"
        )));
    }
    if ntype != NATIVE_NOTE_TYPE {
        return Err(FfiCallError::InvalidNativeNote(format!(
            "unexpected n_type 0x{ntype:08x}"
        )));
    }
    if &bytes[12..16] != NATIVE_NOTE_OWNER {
        return Err(FfiCallError::InvalidNativeNote(
            "unexpected ELF note owner (expected `ZED\\0`)".to_owned(),
        ));
    }
    if &bytes[16..20] != NATIVE_NOTE_MAGIC {
        return Err(FfiCallError::InvalidNativeNote(
            "invalid `.note.zed.native` magic prefix".to_owned(),
        ));
    }
    let version = read_u16(&bytes[20..22], endian);
    if version != NATIVE_NOTE_VERSION {
        return Err(FfiCallError::InvalidNativeNote(format!(
            "unsupported `.note.zed.native` version {version}"
        )));
    }
    let flags = read_u16(&bytes[22..24], endian);
    if (flags & !NATIVE_NOTE_FLAG_STRICT) != 0 {
        return Err(FfiCallError::InvalidNativeNote(format!(
            "unknown reserved `.note.zed.native` flags 0x{flags:04x}"
        )));
    }
    let mut digest_bytes = [0u8; 32];
    digest_bytes.copy_from_slice(&bytes[24..56]);
    Ok(NativeNotePayload {
        version,
        flags,
        closure_digest: Digest::from_bytes(digest_bytes),
    })
}

/// Emits a minimal valid relocatable ELF object containing a read-only `SHF_ALLOC`
/// `.note.zed.native` section carrying `payload`.
pub fn build_native_note_elf_object(
    arch: Architecture,
    endian: Endianness,
    payload: NativeNotePayload,
) -> Result<Vec<u8>, FfiCallError> {
    let mut obj = WriteObject::new(BinaryFormat::Elf, arch, endian);
    let seg = obj.segment_name(StandardSegment::Data).to_vec();
    let sec_id = obj.add_section(
        seg,
        NATIVE_NOTE_SECTION.as_bytes().to_vec(),
        SectionKind::Note,
    );
    obj.section_mut(sec_id).flags = SectionFlags::Elf {
        sh_type: elf::SHT_NOTE,
        sh_flags: elf::SHF_ALLOC,
    };
    let note_bytes = encode_native_note(payload, endian);
    obj.append_section_data(sec_id, &note_bytes, 4);
    match obj.write() {
        Ok(bytes) => Ok(bytes),
        Err(err) => Err(FfiCallError::ElfFormat(err.to_string())),
    }
}

/// Extracts `.note.zed.native` from raw ELF bytes, verifies ELF format,
/// `sh_type == SHT_NOTE`, and read-only non-executable section flags
/// (`SHF_ALLOC`, zero `SHF_WRITE`, zero `SHF_EXECINSTR`), decodes the payload,
/// and verifies its digest matches `expected_digest`.
pub fn extract_and_verify_native_note(
    elf_bytes: &[u8],
    expected_digest: Digest,
) -> Result<NativeNotePayload, FfiCallError> {
    let file = match object::File::parse(elf_bytes) {
        Ok(f) => f,
        Err(err) => return Err(FfiCallError::ElfFormat(err.to_string())),
    };
    match file {
        object::File::Elf64(elf) => extract_native_note_elf(&elf, expected_digest),
        object::File::Elf32(elf) => extract_native_note_elf(&elf, expected_digest),
        _ => Err(FfiCallError::InvalidNativeNote(
            "`.note.zed.native` verification requires an ELF32 or ELF64 binary".to_owned(),
        )),
    }
}

fn extract_native_note_elf<Elf: FileHeader>(
    elf: &ElfFile<'_, Elf>,
    expected_digest: Digest,
) -> Result<NativeNotePayload, FfiCallError> {
    let endian = elf.endianness();
    let Some(section) = elf.section_by_name(NATIVE_NOTE_SECTION) else {
        return Err(FfiCallError::InvalidNativeNote(format!(
            "missing `{NATIVE_NOTE_SECTION}` section"
        )));
    };
    let shdr = section.elf_section_header();
    let sh_type = shdr.sh_type(elf.endian());
    if sh_type != elf::SHT_NOTE {
        return Err(FfiCallError::InvalidNativeNote(format!(
            "`.note.zed.native` must have sh_type SHT_NOTE, got 0x{:x}",
            sh_type.0
        )));
    }
    let sh_flags = shdr.sh_flags(elf.endian());
    if (sh_flags.0 & elf::SHF_ALLOC.0) == 0 {
        return Err(FfiCallError::InvalidNativeNote(
            "`.note.zed.native` must be allocated (SHF_ALLOC required)".to_owned(),
        ));
    }
    if (sh_flags.0 & elf::SHF_WRITE.0) != 0 {
        return Err(FfiCallError::InvalidNativeNote(
            "`.note.zed.native` must be read-only (SHF_WRITE forbidden)".to_owned(),
        ));
    }
    if (sh_flags.0 & elf::SHF_EXECINSTR.0) != 0 {
        return Err(FfiCallError::InvalidNativeNote(
            "`.note.zed.native` must be non-executable (SHF_EXECINSTR forbidden)".to_owned(),
        ));
    }
    let data = match section.data() {
        Ok(d) => d,
        Err(err) => return Err(FfiCallError::ElfFormat(err.to_string())),
    };
    let payload = decode_native_note(data, endian)?;
    if payload.closure_digest != expected_digest {
        return Err(FfiCallError::InvalidNativeNote(format!(
            "closure digest mismatch: expected {}, embedded {}",
            expected_digest.to_hex(),
            payload.closure_digest.to_hex()
        )));
    }
    Ok(payload)
}

/// Extracts all `DT_NEEDED` shared-library sonames from an ELF32 or ELF64 image.
pub fn extract_elf_dt_needed(elf_bytes: &[u8]) -> Result<Vec<String>, FfiCallError> {
    extract_elf_dynamic_strings(elf_bytes, &[elf::DT_NEEDED])
}

/// Extracts all `DT_RPATH` and `DT_RUNPATH` strings from an ELF32 or ELF64 image.
pub fn extract_elf_rpaths(elf_bytes: &[u8]) -> Result<Vec<String>, FfiCallError> {
    extract_elf_dynamic_strings(elf_bytes, &[elf::DT_RPATH, elf::DT_RUNPATH])
}

fn extract_elf_dynamic_strings(
    elf_bytes: &[u8],
    tags: &[elf::DynamicTag],
) -> Result<Vec<String>, FfiCallError> {
    let file = match object::File::parse(elf_bytes) {
        Ok(f) => f,
        Err(err) => return Err(FfiCallError::ElfFormat(err.to_string())),
    };
    match file {
        object::File::Elf64(elf) => read_dynamic_strings_elf(&elf, tags),
        object::File::Elf32(elf) => read_dynamic_strings_elf(&elf, tags),
        _ => Err(FfiCallError::ElfFormat(
            "expected ELF32 or ELF64 binary for dynamic section audit".to_owned(),
        )),
    }
}

fn read_dynamic_strings_elf<Elf: FileHeader>(
    elf: &ElfFile<'_, Elf>,
    tags: &[elf::DynamicTag],
) -> Result<Vec<String>, FfiCallError> {
    if let Some(pt_strings) = read_pt_dynamic_strings_elf(elf, tags)? {
        return Ok(pt_strings);
    }
    let dyn_table = match elf
        .elf_section_table()
        .dynamic_table(elf.endian(), elf.data())
    {
        Ok(t) => t,
        Err(err) => return Err(FfiCallError::ElfFormat(err.to_string())),
    };
    let mut out = Vec::new();
    for entry in &dyn_table {
        if !tags.contains(&entry.tag) {
            continue;
        }
        let raw = match dyn_table.string(entry) {
            Ok(bytes) => bytes,
            Err(err) => return Err(FfiCallError::ElfFormat(err.to_string())),
        };
        let Ok(s) = std::str::from_utf8(raw) else {
            return Err(FfiCallError::ElfFormat(
                "non-UTF-8 string entry in ELF dynamic table".to_owned(),
            ));
        };
        out.push(s.to_owned());
    }
    Ok(out)
}

fn read_pt_dynamic_strings_elf<Elf: FileHeader>(
    elf: &ElfFile<'_, Elf>,
    tags: &[elf::DynamicTag],
) -> Result<Option<Vec<String>>, FfiCallError> {
    let endian = elf.endian();
    let data = elf.data();
    let phdrs = elf.elf_program_headers();
    let mut dyn_slice: Option<&[Elf::Dyn]> = None;
    for ph in phdrs {
        match ph.dynamic(endian, data) {
            Ok(Some(slice)) => {
                dyn_slice = Some(slice);
                break;
            }
            Ok(None) => {}
            Err(err) => return Err(FfiCallError::ElfFormat(err.to_string())),
        }
    }
    let Some(dynamics) = dyn_slice else {
        return Ok(None);
    };
    let mut strtab_vaddr: Option<u64> = None;
    let mut strsz: Option<u64> = None;
    let mut offsets = Vec::new();
    for d in dynamics {
        let tag = d.d_tag(endian);
        if tag == elf::DT_NULL {
            break;
        }
        let val = d.val(endian);
        if tag == elf::DT_STRTAB {
            strtab_vaddr = Some(val);
        } else if tag == elf::DT_STRSZ {
            strsz = Some(val);
        } else if tags.contains(&tag) {
            offsets.push(val);
        }
    }
    if offsets.is_empty() {
        return Ok(Some(Vec::new()));
    }
    let Some(vaddr) = strtab_vaddr else {
        return Err(FfiCallError::ElfFormat(
            "ELF PT_DYNAMIC contains string entries without DT_STRTAB".to_owned(),
        ));
    };
    let strtab = resolve_pt_load_vaddr::<Elf>(phdrs, endian, data, vaddr, strsz)?;
    let mut out = Vec::with_capacity(offsets.len());
    for off_u64 in offsets {
        let s = read_cstr_from_strtab(strtab, off_u64)?;
        out.push(s);
    }
    Ok(Some(out))
}

fn read_cstr_from_strtab(strtab: &[u8], off_u64: u64) -> Result<String, FfiCallError> {
    let Some(tail) = usize::try_from(off_u64).ok().and_then(|o| strtab.get(o..)) else {
        return Err(FfiCallError::ElfFormat(
            "PT_DYNAMIC string offset out of DT_STRTAB bounds".to_owned(),
        ));
    };
    let Some(nul) = tail.iter().position(|&b| b == 0) else {
        return Err(FfiCallError::ElfFormat(
            "unterminated string in PT_DYNAMIC DT_STRTAB".to_owned(),
        ));
    };
    match std::str::from_utf8(&tail[..nul]) {
        Ok(s) => Ok(s.to_owned()),
        Err(_) => Err(FfiCallError::ElfFormat(
            "non-UTF-8 string entry in ELF PT_DYNAMIC table".to_owned(),
        )),
    }
}

fn resolve_pt_load_vaddr<'data, Elf: FileHeader>(
    phdrs: &[Elf::ProgramHeader],
    endian: Elf::Endian,
    data: &'data [u8],
    vaddr: u64,
    req_len: Option<u64>,
) -> Result<&'data [u8], FfiCallError> {
    for ph in phdrs {
        if ph.p_type(endian) != elf::PT_LOAD {
            continue;
        }
        let seg_vaddr: u64 = ph.p_vaddr(endian).into();
        let seg_filesz: u64 = ph.p_filesz(endian).into();
        let Some(rel) = vaddr.checked_sub(seg_vaddr) else {
            continue;
        };
        if rel >= seg_filesz {
            continue;
        }
        let avail = seg_filesz - rel;
        let len = match req_len {
            Some(sz) if sz <= avail => sz,
            Some(_) => {
                return Err(FfiCallError::ElfFormat(
                    "DT_STRSZ exceeds containing PT_LOAD segment".to_owned(),
                ));
            }
            None => avail,
        };
        let seg_offset: u64 = ph.p_offset(endian).into();
        if let Some(start) = seg_offset
            .checked_add(rel)
            .and_then(|v| usize::try_from(v).ok())
            && let Some(end) = usize::try_from(len).ok().and_then(|l| start.checked_add(l))
            && let Some(slice) = data.get(start..end)
        {
            return Ok(slice);
        }
        return Err(FfiCallError::ElfFormat(
            "DT_STRTAB file range exceeds ELF binary length".to_owned(),
        ));
    }
    Err(FfiCallError::ElfFormat(
        "DT_STRTAB virtual address not mapped by any PT_LOAD segment".to_owned(),
    ))
}

fn write_u16(buf: &mut Vec<u8>, v: u16, endian: Endianness) {
    match endian {
        Endianness::Little => buf.extend_from_slice(&v.to_le_bytes()),
        Endianness::Big => buf.extend_from_slice(&v.to_be_bytes()),
    }
}

fn write_u32(buf: &mut Vec<u8>, v: u32, endian: Endianness) {
    match endian {
        Endianness::Little => buf.extend_from_slice(&v.to_le_bytes()),
        Endianness::Big => buf.extend_from_slice(&v.to_be_bytes()),
    }
}

fn read_u16(slice: &[u8], endian: Endianness) -> u16 {
    let arr = [slice[0], slice[1]];
    match endian {
        Endianness::Little => u16::from_le_bytes(arr),
        Endianness::Big => u16::from_be_bytes(arr),
    }
}

fn read_u32(slice: &[u8], endian: Endianness) -> u32 {
    let arr = [slice[0], slice[1], slice[2], slice[3]];
    match endian {
        Endianness::Little => u32::from_le_bytes(arr),
        Endianness::Big => u32::from_be_bytes(arr),
    }
}
