//! Strict canonical ASN.1 DER reader, iterative tree validator, UTC/GeneralizedTime
//! decoder, and DER encoder helpers for X.509 v3 certificates (`R9-02c/ring2-crypto`).

#![forbid(unsafe_code)]

use crate::tls_chain::TlsChainError;

/// Maximum accepted DER certificate byte length (`16 KiB`, matching `net/tls13/x509.zed`).
pub const MAX_CERT_DER_BYTES: usize = 16_384;
/// Maximum permitted ASN.1 constructed nesting depth during iterative DER validation.
const MAX_DER_DEPTH: usize = 16;

/// ASN.1 DER universal and context-specific tags used in X.509 v3.
pub(crate) mod der_tag {
    pub const BOOLEAN: u8 = 0x01;
    pub const INTEGER: u8 = 0x02;
    pub const BIT_STRING: u8 = 0x03;
    pub const OCTET_STRING: u8 = 0x04;
    pub const NULL: u8 = 0x05;
    pub const OID: u8 = 0x06;
    pub const UTF8_STRING: u8 = 0x0c;
    pub const PRINTABLE_STRING: u8 = 0x13;
    pub const IA5_STRING: u8 = 0x16;
    pub const UTC_TIME: u8 = 0x17;
    pub const GENERALIZED_TIME: u8 = 0x18;
    pub const SEQUENCE: u8 = 0x30;
    pub const SET: u8 = 0x31;
    pub const CTX_CONSTRUCTED_0: u8 = 0xa0;
    pub const CTX_CONSTRUCTED_3: u8 = 0xa3;
    pub const CTX_DNS_NAME: u8 = 0x82;
    pub const CTX_IP_ADDR: u8 = 0x87;
}

/// Decoded ASN.1 DER element slice offsets within an input buffer.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub(crate) struct DerElem {
    /// Raw DER tag byte.
    pub tag: u8,
    /// Offset of the element's tag byte (start of full TLV).
    pub tlv_start: usize,
    /// Start offset of the element's content bytes.
    pub content_start: usize,
    /// Exclusive end offset of the element's content bytes (also end of TLV).
    pub end: usize,
}

impl DerElem {
    /// Returns the content byte slice of this element.
    #[must_use]
    pub fn content<'a>(&self, buf: &'a [u8]) -> &'a [u8] {
        &buf[self.content_start..self.end]
    }

    /// Returns the full Tag-Length-Value byte slice of this element.
    #[must_use]
    pub fn tlv<'a>(&self, buf: &'a [u8]) -> &'a [u8] {
        &buf[self.tlv_start..self.end]
    }
}

/// Parses one strict canonical DER TLV starting at `pos` within `buf[..limit]`.
pub(crate) fn read_der_elem(
    buf: &[u8],
    pos: usize,
    limit: usize,
) -> Result<DerElem, TlsChainError> {
    if limit > buf.len() || pos >= limit || limit - pos < 2 {
        return Err(TlsChainError::MalformedDer("truncated DER element"));
    }
    let tag = buf[pos];
    if tag == 0 || (tag & 0x1f) == 0x1f {
        return Err(TlsChainError::MalformedDer("invalid or high-form DER tag"));
    }
    let lead = buf[pos + 1];
    let (content_start, len) = if lead < 0x80 {
        (pos + 2, usize::from(lead))
    } else if lead == 0x81 {
        if limit - pos < 3 {
            return Err(TlsChainError::MalformedDer("truncated 1-byte DER length"));
        }
        let n = usize::from(buf[pos + 2]);
        if n < 0x80 {
            return Err(TlsChainError::MalformedDer("non-minimal DER length"));
        }
        (pos + 3, n)
    } else if lead == 0x82 {
        if limit - pos < 4 {
            return Err(TlsChainError::MalformedDer("truncated 2-byte DER length"));
        }
        let n = (usize::from(buf[pos + 2]) << 8) | usize::from(buf[pos + 3]);
        if n < 0x100 {
            return Err(TlsChainError::MalformedDer("non-minimal DER length"));
        }
        (pos + 4, n)
    } else {
        return Err(TlsChainError::MalformedDer(
            "indefinite or oversized DER length",
        ));
    };
    let end = content_start
        .checked_add(len)
        .ok_or(TlsChainError::MalformedDer("DER length overflow"))?;
    if end > limit {
        return Err(TlsChainError::MalformedDer(
            "DER element exceeds parent limit",
        ));
    }
    Ok(DerElem {
        tag,
        tlv_start: pos,
        content_start,
        end,
    })
}

/// Validates a canonical base-128 ASN.1 OID content slice.
pub(crate) fn validate_oid_content(oid: &[u8]) -> Result<(), TlsChainError> {
    if oid.is_empty() || oid[oid.len() - 1] >= 0x80 {
        return Err(TlsChainError::MalformedDer("invalid DER OID"));
    }
    for (idx, &b) in oid.iter().enumerate() {
        let starts_subid = idx == 0 || oid[idx - 1] < 0x80;
        if b == 0x80 && starts_subid {
            return Err(TlsChainError::MalformedDer("non-minimal DER OID subid"));
        }
    }
    Ok(())
}

/// Validates a primitive DER element's canonical encoding rules.
fn validate_primitive(buf: &[u8], elem: DerElem) -> Result<(), TlsChainError> {
    let body = elem.content(buf);
    match elem.tag {
        der_tag::BOOLEAN => {
            if body.len() != 1 || (body[0] != 0x00 && body[0] != 0xff) {
                return Err(TlsChainError::MalformedDer("non-canonical DER BOOLEAN"));
            }
        }
        der_tag::INTEGER | 0x0a => {
            if body.is_empty() {
                return Err(TlsChainError::MalformedDer("empty DER INTEGER"));
            }
            if body.len() > 1 {
                let (b0, b1) = (body[0], body[1]);
                if (b0 == 0x00 && b1 < 0x80) || (b0 == 0xff && b1 >= 0x80) {
                    return Err(TlsChainError::MalformedDer("non-minimal DER INTEGER"));
                }
            }
        }
        der_tag::BIT_STRING => {
            if body.is_empty() || body[0] > 7 {
                return Err(TlsChainError::MalformedDer("invalid DER BIT STRING"));
            }
            let unused = body[0];
            if body.len() == 1 {
                if unused != 0 {
                    return Err(TlsChainError::MalformedDer("empty BIT STRING unused bits"));
                }
            } else if unused > 0 {
                let mask = (1u8 << unused) - 1;
                if (body[body.len() - 1] & mask) != 0 {
                    return Err(TlsChainError::MalformedDer(
                        "non-zero BIT STRING padding bits",
                    ));
                }
            }
        }
        der_tag::NULL => {
            if !body.is_empty() {
                return Err(TlsChainError::MalformedDer("non-empty DER NULL"));
            }
        }
        der_tag::OID => validate_oid_content(body)?,
        0x10 | 0x11 => {
            return Err(TlsChainError::MalformedDer(
                "primitive SEQUENCE/SET forbidden",
            ));
        }
        _ => {}
    }
    Ok(())
}

/// Iteratively validates that `buf` is a single well-formed canonical DER tree.
pub(crate) fn validate_der_tree(buf: &[u8]) -> Result<(), TlsChainError> {
    if buf.len() < 2 || buf.len() > MAX_CERT_DER_BYTES {
        return Err(TlsChainError::MalformedDer("certificate size out of range"));
    }
    let mut pos = 0usize;
    let mut ends: Vec<usize> = Vec::with_capacity(MAX_DER_DEPTH);
    ends.push(buf.len());
    while let Some(&bound) = ends.last() {
        if pos == bound {
            ends.pop();
            continue;
        }
        let elem = read_der_elem(buf, pos, bound)?;
        let constructed = (elem.tag & 0x20) != 0;
        if constructed {
            let allowed =
                elem.tag == der_tag::SEQUENCE || elem.tag == der_tag::SET || elem.tag >= 0xa0;
            if !allowed || ends.len() >= MAX_DER_DEPTH {
                return Err(TlsChainError::MalformedDer(
                    "invalid constructed tag or excessive DER depth",
                ));
            }
            pos = elem.content_start;
            ends.push(elem.end);
        } else {
            validate_primitive(buf, elem)?;
            pos = elem.end;
        }
    }
    if pos != buf.len() {
        return Err(TlsChainError::MalformedDer("trailing bytes after DER root"));
    }
    Ok(())
}

/// Validates a positive X.509 serial number (`1..=20` content octets per RFC 5280 §4.1.2.2).
pub(crate) fn parse_positive_serial(buf: &[u8], elem: DerElem) -> Result<Vec<u8>, TlsChainError> {
    if elem.tag != der_tag::INTEGER {
        return Err(TlsChainError::MalformedDer("serial is not INTEGER"));
    }
    let body = elem.content(buf);
    if body.is_empty() || body.len() > 20 || body[0] >= 0x80 || (body.len() == 1 && body[0] == 0) {
        return Err(TlsChainError::MalformedDer("invalid X.509 serial number"));
    }
    Ok(body.to_vec())
}

/// Extracts byte-aligned BIT STRING payload (requiring `unused_bits == 0`).
pub(crate) fn decode_aligned_bit_string(buf: &[u8], elem: DerElem) -> Result<&[u8], TlsChainError> {
    if elem.tag != der_tag::BIT_STRING {
        return Err(TlsChainError::MalformedDer("expected BIT STRING"));
    }
    let body = elem.content(buf);
    if body.len() < 2 || body[0] != 0 {
        return Err(TlsChainError::MalformedDer(
            "expected non-empty byte-aligned BIT STRING",
        ));
    }
    Ok(&body[1..])
}

fn parse_two_digits(b: &[u8], off: usize) -> Result<u64, TlsChainError> {
    if off + 2 > b.len() {
        return Err(TlsChainError::MalformedDer("truncated DER time"));
    }
    let d0 = b[off].wrapping_sub(b'0');
    let d1 = b[off + 1].wrapping_sub(b'0');
    if d0 > 9 || d1 > 9 {
        return Err(TlsChainError::MalformedDer("non-digit in DER time"));
    }
    Ok(u64::from(d0) * 10 + u64::from(d1))
}

/// Decodes calendar-valid ASN.1 `UTCTime` or `GeneralizedTime` ending in `Z` into `YYYYMMDDhhmmss`.
pub(crate) fn parse_der_time(buf: &[u8], elem: DerElem) -> Result<u64, TlsChainError> {
    let body = elem.content(buf);
    let year_digits = match elem.tag {
        der_tag::UTC_TIME => 2usize,
        der_tag::GENERALIZED_TIME => 4usize,
        _ => return Err(TlsChainError::MalformedDer("expected UTC/GeneralizedTime")),
    };
    if body.len() != year_digits + 11 || body[body.len() - 1] != b'Z' {
        return Err(TlsChainError::MalformedDer("invalid DER time length/zone"));
    }
    let year = if year_digits == 2 {
        let yy = parse_two_digits(body, 0)?;
        if yy < 50 { 2000 + yy } else { 1900 + yy }
    } else {
        parse_two_digits(body, 0)? * 100 + parse_two_digits(body, 2)?
    };
    let month = parse_two_digits(body, year_digits)?;
    let day = parse_two_digits(body, year_digits + 2)?;
    let hour = parse_two_digits(body, year_digits + 4)?;
    let min = parse_two_digits(body, year_digits + 6)?;
    let sec = parse_two_digits(body, year_digits + 8)?;
    let leap = year.is_multiple_of(4) && (!year.is_multiple_of(100) || year.is_multiple_of(400));
    let max_day = match month {
        2 => {
            if leap {
                29
            } else {
                28
            }
        }
        4 | 6 | 9 | 11 => 30,
        1 | 3 | 5 | 7 | 8 | 10 | 12 => 31,
        _ => return Err(TlsChainError::MalformedDer("invalid DER time month")),
    };
    if year == 0 || day < 1 || day > max_day || hour > 23 || min > 59 || sec > 59 {
        return Err(TlsChainError::MalformedDer("invalid DER calendar date"));
    }
    Ok(((((year * 100 + month) * 100 + day) * 100 + hour) * 100 + min) * 100 + sec)
}

/// Encodes one canonical DER TLV with definite minimal length (`<= 65_535` bytes).
pub(crate) fn der_tlv(tag: u8, content: &[u8]) -> Vec<u8> {
    let len = content.len();
    let mut out = Vec::with_capacity(len + 4);
    out.push(tag);
    if len < 0x80 {
        out.push(len as u8);
    } else if len < 0x100 {
        out.push(0x81);
        out.push(len as u8);
    } else {
        out.push(0x82);
        out.push(((len >> 8) & 0xff) as u8);
        out.push((len & 0xff) as u8);
    }
    out.extend_from_slice(content);
    out
}

/// Encodes a DER SEQUENCE from concatenated child TLVs.
pub(crate) fn der_seq(parts: &[&[u8]]) -> Vec<u8> {
    let total: usize = parts.iter().map(|p| p.len()).sum();
    let mut body = Vec::with_capacity(total);
    for p in parts {
        body.extend_from_slice(p);
    }
    der_tlv(der_tag::SEQUENCE, &body)
}

/// Encodes a DER SET from concatenated child TLVs.
pub(crate) fn der_set(parts: &[&[u8]]) -> Vec<u8> {
    let total: usize = parts.iter().map(|p| p.len()).sum();
    let mut body = Vec::with_capacity(total);
    for p in parts {
        body.extend_from_slice(p);
    }
    der_tlv(der_tag::SET, &body)
}

/// Encodes a non-negative big-endian byte slice as a minimal DER INTEGER.
pub(crate) fn der_int_unsigned(be: &[u8]) -> Vec<u8> {
    let first_nz = be.iter().position(|&b| b != 0);
    let trimmed = match first_nz {
        Some(idx) => &be[idx..],
        None => &[0u8],
    };
    if trimmed[0] >= 0x80 {
        let mut body = Vec::with_capacity(trimmed.len() + 1);
        body.push(0);
        body.extend_from_slice(trimmed);
        der_tlv(der_tag::INTEGER, &body)
    } else {
        der_tlv(der_tag::INTEGER, trimmed)
    }
}

/// Encodes a byte-aligned DER BIT STRING (`unused_bits = 0`).
pub(crate) fn der_bit_string(bytes: &[u8]) -> Vec<u8> {
    let mut body = Vec::with_capacity(bytes.len() + 1);
    body.push(0);
    body.extend_from_slice(bytes);
    der_tlv(der_tag::BIT_STRING, &body)
}

/// Encodes a DER BOOLEAN (`0x00` for false, `0xff` for true).
pub(crate) fn der_bool(v: bool) -> Vec<u8> {
    der_tlv(der_tag::BOOLEAN, &[if v { 0xff } else { 0x00 }])
}

/// Encodes a `YYYYMMDDhhmmss` UTC timestamp as DER `UTCTime` (`1950..=2049`) or `GeneralizedTime`.
pub(crate) fn der_time(utc: u64) -> Vec<u8> {
    let sec = utc % 100;
    let min = (utc / 100) % 100;
    let hour = (utc / 10_000) % 100;
    let day = (utc / 1_000_000) % 100;
    let month = (utc / 100_000_000) % 100;
    let year = utc / 10_000_000_000;
    if (1950..=2049).contains(&year) {
        let text = format!(
            "{:02}{:02}{:02}{:02}{:02}{:02}Z",
            year % 100,
            month,
            day,
            hour,
            min,
            sec
        );
        der_tlv(der_tag::UTC_TIME, text.as_bytes())
    } else {
        let text = format!(
            "{:04}{:02}{:02}{:02}{:02}{:02}Z",
            year, month, day, hour, min, sec
        );
        der_tlv(der_tag::GENERALIZED_TIME, text.as_bytes())
    }
}
