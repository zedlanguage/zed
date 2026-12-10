//! Deterministic framed binary encoder and fail-closed decoder with BLAKE3-256
//! integrity verification for [`PreludeInterface`] (`R2-04` `prelude-load`).

use zed_hash::{Digest, Domain, Hasher};

use crate::prelude_interface::{
    PRELUDE_INTERFACE_MAGIC, PRELUDE_INTERFACE_VERSION, PreludeDeclInterface, PreludeDeclKind,
    PreludeInterface, PreludeInterfaceError, PreludeUnitInterface,
};

/// Domain-separation tag hashed into the trailing BLAKE3-256 integrity digest
/// of serialized [`PreludeInterface`] frames.
pub const PRELUDE_INTERFACE_INTEGRITY_DOMAIN: &str = "zed-prelude-interface-bin-v1";
const HEADER_LEN: usize = 8 + 4 + Digest::LEN;
const MIN_FRAME_LEN: usize = HEADER_LEN + Digest::LEN;

/// Encodes `iface` into a deterministic framed binary byte stream terminated
/// by a 32-byte BLAKE3-256 (`Domain::Module`) integrity digest.
fn encoded_str_vec_len(items: &[String]) -> usize {
    4 + items.iter().map(|s| 4 + s.len()).sum::<usize>()
}

fn encoded_interface_len(iface: &PreludeInterface) -> usize {
    let mut n = MIN_FRAME_LEN + 8;
    for u in iface.units() {
        n += encoded_str_vec_len(&u.path)
            + encoded_str_vec_len(&u.public_values)
            + encoded_str_vec_len(&u.public_types)
            + encoded_str_vec_len(&u.public_structs)
            + encoded_str_vec_len(&u.unary_funcs);
    }
    for d in iface.decls() {
        n += 2 + 1 + 1 + 4 + 4 + 4 + d.name.len() + 4 + d.deps.len() * 4;
    }
    n
}

pub(crate) fn encode_interface(iface: &PreludeInterface) -> Vec<u8> {
    let mut buf = Vec::with_capacity(encoded_interface_len(iface));
    buf.extend_from_slice(PRELUDE_INTERFACE_MAGIC);
    write_u32(&mut buf, iface.format_version());
    buf.extend_from_slice(iface.content_hash().as_bytes());

    write_u32(&mut buf, u32::try_from(iface.units().len()).unwrap_or(0));
    for unit in iface.units() {
        write_unit(&mut buf, unit);
    }

    write_u32(&mut buf, u32::try_from(iface.decls().len()).unwrap_or(0));
    for decl in iface.decls() {
        write_decl(&mut buf, decl);
    }

    let tag = compute_interface_integrity_digest(&buf);
    buf.extend_from_slice(tag.as_bytes());
    buf
}

/// Decodes and validates a framed binary [`PreludeInterface`], rejecting any
/// bad magic, unsupported version, checksum tamper, truncation, invalid UTF-8,
/// unsorted table, out-of-range index, invalid span, or trailing garbage.
pub(crate) fn decode_interface(bytes: &[u8]) -> Result<PreludeInterface, PreludeInterfaceError> {
    if bytes.len() < MIN_FRAME_LEN {
        return Err(PreludeInterfaceError::UnexpectedEof {
            offset: bytes.len(),
            needed: MIN_FRAME_LEN,
        });
    }
    if &bytes[..8] != PRELUDE_INTERFACE_MAGIC {
        return Err(PreludeInterfaceError::InvalidMagic);
    }

    let version = u32::from_le_bytes([bytes[8], bytes[9], bytes[10], bytes[11]]);
    if version != PRELUDE_INTERFACE_VERSION {
        return Err(PreludeInterfaceError::UnsupportedVersion {
            found: version,
            expected: PRELUDE_INTERFACE_VERSION,
        });
    }

    let payload_end = bytes.len() - Digest::LEN;
    let payload = &bytes[..payload_end];
    let mut tag_raw = [0u8; Digest::LEN];
    tag_raw.copy_from_slice(&bytes[payload_end..]);
    let expected_tag = Digest::from_bytes(tag_raw);
    let actual_tag = compute_interface_integrity_digest(payload);
    if actual_tag != expected_tag {
        return Err(PreludeInterfaceError::IntegrityMismatch {
            expected: expected_tag,
            actual: actual_tag,
        });
    }

    let mut cur = Cursor {
        bytes: payload,
        pos: 12,
    };
    let content_hash = cur.read_digest()?;

    let unit_count = cur.read_count()?;
    let mut units = Vec::with_capacity(unit_count.min(64));
    for _ in 0..unit_count {
        units.push(read_unit(&mut cur)?);
    }

    let decl_count = cur.read_count()?;
    let mut decls = Vec::with_capacity(decl_count.min(payload.len() / 20));
    for _ in 0..decl_count {
        decls.push(read_decl(&mut cur)?);
    }

    if cur.pos != cur.bytes.len() {
        return Err(PreludeInterfaceError::TrailingBytes {
            remaining: cur.bytes.len() - cur.pos,
        });
    }

    validate_decoded_tables(&units, &decls)?;
    Ok(PreludeInterface::assemble(
        version,
        content_hash,
        units,
        decls,
    ))
}

/// Computes the framed BLAKE3-256 (`Domain::Module`) integrity digest over a
/// serialized [`PreludeInterface`] payload (everything preceding the trailing
/// 32-byte digest).
#[must_use]
pub fn compute_interface_integrity_digest(payload: &[u8]) -> Digest {
    let mut hasher = Hasher::new(Domain::Module);
    hasher.write_str(PRELUDE_INTERFACE_INTEGRITY_DOMAIN);
    hasher.write_bytes(payload);
    hasher.finish()
}

fn write_u16(buf: &mut Vec<u8>, v: u16) {
    buf.extend_from_slice(&v.to_le_bytes());
}

fn write_u32(buf: &mut Vec<u8>, v: u32) {
    buf.extend_from_slice(&v.to_le_bytes());
}

fn write_str(buf: &mut Vec<u8>, s: &str) {
    write_u32(buf, u32::try_from(s.len()).unwrap_or(u32::MAX));
    buf.extend_from_slice(s.as_bytes());
}

fn write_str_vec(buf: &mut Vec<u8>, items: &[String]) {
    write_u32(buf, u32::try_from(items.len()).unwrap_or(u32::MAX));
    for s in items {
        write_str(buf, s);
    }
}

fn write_unit(buf: &mut Vec<u8>, unit: &PreludeUnitInterface) {
    write_str_vec(buf, &unit.path);
    write_str(buf, &unit.dotted);
    buf.extend_from_slice(unit.source_hash.as_bytes());
    buf.extend_from_slice(unit.export_address.as_bytes());
    write_str_vec(buf, &unit.public_values);
    write_str_vec(buf, &unit.public_types);
    write_str_vec(buf, &unit.public_structs);
    write_str_vec(buf, &unit.unary_funcs);
    write_str_vec(buf, &unit.local_values);
    write_str_vec(buf, &unit.local_types);
}

fn write_decl(buf: &mut Vec<u8>, decl: &PreludeDeclInterface) {
    write_u16(buf, decl.unit_idx);
    write_str(buf, &decl.name);
    buf.push(decl.kind.to_tag());
    buf.push(u8::from(decl.is_local));
    buf.push(u8::from(decl.is_unary));
    write_u32(buf, decl.span_start);
    write_u32(buf, decl.span_end);
    write_u32(buf, u32::try_from(decl.deps.len()).unwrap_or(u32::MAX));
    for &dep in &decl.deps {
        write_u32(buf, dep);
    }
}

struct Cursor<'a> {
    bytes: &'a [u8],
    pos: usize,
}

impl<'a> Cursor<'a> {
    fn read_slice(&mut self, len: usize) -> Result<&'a [u8], PreludeInterfaceError> {
        let end = self
            .pos
            .checked_add(len)
            .ok_or(PreludeInterfaceError::UnexpectedEof {
                offset: self.pos,
                needed: len,
            })?;
        if end > self.bytes.len() {
            return Err(PreludeInterfaceError::UnexpectedEof {
                offset: self.pos,
                needed: len,
            });
        }
        let out = &self.bytes[self.pos..end];
        self.pos = end;
        Ok(out)
    }

    fn read_u8(&mut self) -> Result<u8, PreludeInterfaceError> {
        Ok(self.read_slice(1)?[0])
    }

    fn read_bool(&mut self, kind: &'static str) -> Result<bool, PreludeInterfaceError> {
        match self.read_u8()? {
            0 => Ok(false),
            1 => Ok(true),
            tag => Err(PreludeInterfaceError::InvalidTag { kind, tag }),
        }
    }

    fn read_u16(&mut self) -> Result<u16, PreludeInterfaceError> {
        let s = self.read_slice(2)?;
        Ok(u16::from_le_bytes([s[0], s[1]]))
    }

    fn read_u32(&mut self) -> Result<u32, PreludeInterfaceError> {
        let s = self.read_slice(4)?;
        Ok(u32::from_le_bytes([s[0], s[1], s[2], s[3]]))
    }

    fn read_count(&mut self) -> Result<usize, PreludeInterfaceError> {
        let n = self.read_u32()? as usize;
        let rem = self.bytes.len().saturating_sub(self.pos);
        if n > rem {
            return Err(PreludeInterfaceError::UnexpectedEof {
                offset: self.pos,
                needed: n,
            });
        }
        Ok(n)
    }

    fn read_digest(&mut self) -> Result<Digest, PreludeInterfaceError> {
        let s = self.read_slice(Digest::LEN)?;
        let mut raw = [0u8; Digest::LEN];
        raw.copy_from_slice(s);
        Ok(Digest::from_bytes(raw))
    }

    fn read_str(&mut self) -> Result<String, PreludeInterfaceError> {
        let len = self.read_u32()? as usize;
        let start = self.pos;
        let raw = self.read_slice(len)?;
        let s = std::str::from_utf8(raw)
            .map_err(|_| PreludeInterfaceError::InvalidUtf8 { offset: start })?;
        Ok(s.to_owned())
    }

    fn read_str_vec(&mut self) -> Result<Vec<String>, PreludeInterfaceError> {
        let count = self.read_count()?;
        let mut out = Vec::with_capacity(count.min(256));
        for _ in 0..count {
            out.push(self.read_str()?);
        }
        Ok(out)
    }
}

fn read_unit(cur: &mut Cursor<'_>) -> Result<PreludeUnitInterface, PreludeInterfaceError> {
    let path = cur.read_str_vec()?;
    let dotted = cur.read_str()?;
    let source_hash = cur.read_digest()?;
    let export_address = cur.read_digest()?;
    let public_values = cur.read_str_vec()?;
    let public_types = cur.read_str_vec()?;
    let public_structs = cur.read_str_vec()?;
    let unary_funcs = cur.read_str_vec()?;
    let local_values = cur.read_str_vec()?;
    let local_types = cur.read_str_vec()?;
    Ok(PreludeUnitInterface {
        path,
        dotted,
        source_hash,
        export_address,
        public_values,
        public_types,
        public_structs,
        unary_funcs,
        local_values,
        local_types,
    })
}

fn read_decl(cur: &mut Cursor<'_>) -> Result<PreludeDeclInterface, PreludeInterfaceError> {
    let unit_idx = cur.read_u16()?;
    let name = cur.read_str()?;
    let kind_tag = cur.read_u8()?;
    let kind = PreludeDeclKind::from_tag(kind_tag).ok_or(PreludeInterfaceError::InvalidTag {
        kind: "decl_kind",
        tag: kind_tag,
    })?;
    let is_local = cur.read_bool("is_local")?;
    let is_unary = cur.read_bool("is_unary")?;
    let span_start = cur.read_u32()?;
    let span_end = cur.read_u32()?;
    let dep_count = cur.read_count()?;
    let mut deps = Vec::with_capacity(dep_count.min(64));
    for _ in 0..dep_count {
        deps.push(cur.read_u32()?);
    }
    Ok(PreludeDeclInterface {
        unit_idx,
        name,
        kind,
        is_local,
        is_unary,
        span_start,
        span_end,
        deps,
    })
}

fn check_strictly_sorted(
    items: &[String],
    table: &'static str,
) -> Result<(), PreludeInterfaceError> {
    if items.windows(2).any(|w| w[0] >= w[1]) {
        return Err(PreludeInterfaceError::UnsortedTable { table });
    }
    Ok(())
}

fn validate_decoded_tables(
    units: &[PreludeUnitInterface],
    decls: &[PreludeDeclInterface],
) -> Result<(), PreludeInterfaceError> {
    for unit in units {
        check_strictly_sorted(&unit.public_values, "public_values")?;
        check_strictly_sorted(&unit.public_types, "public_types")?;
        check_strictly_sorted(&unit.public_structs, "public_structs")?;
        check_strictly_sorted(&unit.unary_funcs, "unary_funcs")?;
        check_strictly_sorted(&unit.local_values, "local_values")?;
        check_strictly_sorted(&unit.local_types, "local_types")?;
    }
    for (idx, decl) in decls.iter().enumerate() {
        if usize::from(decl.unit_idx) >= units.len() {
            return Err(PreludeInterfaceError::InvalidIndex {
                kind: "unit_idx",
                index: u32::from(decl.unit_idx),
                limit: units.len(),
            });
        }
        if decl.span_start > decl.span_end {
            return Err(PreludeInterfaceError::InvalidSpan {
                decl_idx: idx,
                start: decl.span_start,
                end: decl.span_end,
            });
        }
        if decl.deps.windows(2).any(|w| w[0] >= w[1]) {
            return Err(PreludeInterfaceError::UnsortedTable { table: "deps" });
        }
        for &dep in &decl.deps {
            if (dep as usize) >= decls.len() {
                return Err(PreludeInterfaceError::InvalidIndex {
                    kind: "dep_idx",
                    index: dep,
                    limit: decls.len(),
                });
            }
        }
    }
    Ok(())
}

#[cfg(test)]
#[path = "prelude_interface_cov_tests.rs"]
mod cov_tests;
