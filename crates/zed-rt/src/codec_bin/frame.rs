//! Zero-copy borrowed and [`RtHeap`] `BytesSlice` framing codecs:
//! `fixedSize(n)`, `lengthPrefixed(width:, endian:, max_frame_len)`, and
//! `delimited(b, max_frame_len)` (`R5-01b/bin-codecs`, `design/03-03 §3.8`).

#![forbid(unsafe_code)]

use std::marker::PhantomData;

use crate::codec_bin::{BinCodecError, BinCursor, Endian, LengthWidth};
use crate::heap::RtHeap;
use crate::owned::OwnedWord;

/// Zero-copy borrowed frame slice carrying its exact base byte offset in `B`.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct FrameSlice<'a> {
    /// Exact payload start byte offset in base byte stream `B`.
    pub base_offset: u64,
    /// Borrowed payload slice (zero allocation, zero payload byte copy).
    pub bytes: &'a [u8],
}

/// Zero-copy reference-counted [`OwnedWord`] (`ObjTag::BytesSlice`) frame view
/// sharing the input buffer on [`RtHeap`] with zero payload byte copy.
#[derive(Debug)]
pub struct HeapFrameSlice {
    /// Exact payload start byte offset in base byte stream `B`.
    pub base_offset: u64,
    /// Owned `BytesSlice` handle (must be released via [`RtHeap::release`]).
    pub bytes: OwnedWord,
}

/// Encodes one fixed-size payload of exact length `size` onto `out`.
pub fn encode_fixed_size(
    payload: &[u8],
    size: usize,
    out: &mut Vec<u8>,
) -> Result<(), BinCodecError> {
    if size == 0 {
        return Err(BinCodecError::InvalidConfig {
            layer: "fixedSize",
            why: "frame size must be >= 1",
        });
    }
    if payload.len() != size {
        return Err(BinCodecError::InvalidConfig {
            layer: "fixedSize",
            why: "payload length does not match fixed frame size",
        });
    }
    out.extend_from_slice(payload);
    Ok(())
}

/// Decodes one `fixedSize(size)` frame as a zero-copy borrowed [`FrameSlice`].
pub fn decode_fixed_size_slice<'a>(
    cursor: &mut BinCursor<'a>,
    size: usize,
) -> Result<FrameSlice<'a>, BinCodecError> {
    if size == 0 {
        return Err(BinCodecError::InvalidConfig {
            layer: "fixedSize",
            why: "frame size must be >= 1",
        });
    }
    let base_offset = cursor.base_pos();
    let bytes = cursor.read_exact(size, "fixedSize")?;
    Ok(FrameSlice { base_offset, bytes })
}

/// Decodes one `fixedSize(size)` frame from an [`RtHeap`] `BytesSlice` into a
/// zero-copy child [`OwnedWord`] `BytesSlice` sharing the backing `BytesBuf`.
pub fn decode_fixed_size_heap(
    heap: &mut RtHeap,
    input: &OwnedWord,
    cursor: &mut usize,
    base_offset: u64,
    size: usize,
) -> Result<HeapFrameSlice, BinCodecError> {
    if size == 0 {
        return Err(BinCodecError::InvalidConfig {
            layer: "fixedSize",
            why: "frame size must be >= 1",
        });
    }
    let raw = heap
        .check_owned(input)
        .map_err(|_| BinCodecError::InvalidConfig {
            layer: "fixedSize",
            why: "input Bytes handle does not belong to RtHeap",
        })?;
    let total_len = heap
        .bytes_len_inner(raw)
        .map_err(|_| BinCodecError::InvalidConfig {
            layer: "fixedSize",
            why: "input handle is not a BytesSlice",
        })?;
    let start = *cursor;
    let have = total_len.saturating_sub(start);
    if have < size {
        return Err(BinCodecError::Truncated {
            at: base_offset.saturating_add(start as u64),
            layer: "fixedSize",
            need: size,
            have,
        });
    }
    let end = start + size;
    let sliced =
        heap.bytes_slice_inner(raw, start, end)
            .map_err(|_| BinCodecError::BudgetExceeded {
                at: base_offset.saturating_add(start as u64),
                layer: "fixedSize",
                requested: 32,
            })?;
    *cursor = end;
    Ok(HeapFrameSlice {
        base_offset: base_offset.saturating_add(start as u64),
        bytes: OwnedWord {
            word: sliced,
            heap_id: heap.heap_id(),
            _not_send_sync: PhantomData,
        },
    })
}

/// Encodes a `lengthPrefixed(width, endian)` frame rejecting payloads exceeding
/// `max_frame_len` or `width.max_len()`.
pub fn encode_length_prefixed(
    payload: &[u8],
    width: LengthWidth,
    endian: Endian,
    max_frame_len: u64,
    out: &mut Vec<u8>,
) -> Result<(), BinCodecError> {
    let len = payload.len() as u64;
    let cap = max_frame_len.min(width.max_len());
    if len > cap {
        return Err(BinCodecError::FrameTooLarge {
            at: 0,
            layer: "lengthPrefixed",
            len,
            max: cap,
        });
    }
    write_length_header(len, width, endian, out);
    out.extend_from_slice(payload);
    Ok(())
}

/// Decodes one `lengthPrefixed` frame as a zero-copy borrowed [`FrameSlice`].
pub fn decode_length_prefixed_slice<'a>(
    cursor: &mut BinCursor<'a>,
    width: LengthWidth,
    endian: Endian,
    max_frame_len: u64,
) -> Result<FrameSlice<'a>, BinCodecError> {
    let header_at = cursor.base_pos();
    let hdr = cursor.read_exact(width.byte_len(), "lengthPrefixed")?;
    let len = read_length_header(hdr, width, endian);
    let len_usize = checked_frame_len(len, max_frame_len, header_at)?;
    let payload_base = cursor.base_pos();
    let bytes = cursor.read_exact(len_usize, "lengthPrefixed")?;
    Ok(FrameSlice {
        base_offset: payload_base,
        bytes,
    })
}

/// Decodes one `lengthPrefixed` frame from an [`RtHeap`] `BytesSlice` into a
/// zero-copy child [`OwnedWord`] `BytesSlice` sharing the backing `BytesBuf`.
pub fn decode_length_prefixed_heap(
    heap: &mut RtHeap,
    input: &OwnedWord,
    cursor: &mut usize,
    base_offset: u64,
    width: LengthWidth,
    endian: Endian,
    max_frame_len: u64,
) -> Result<HeapFrameSlice, BinCodecError> {
    let raw = heap
        .check_owned(input)
        .map_err(|_| BinCodecError::InvalidConfig {
            layer: "lengthPrefixed",
            why: "input Bytes handle does not belong to RtHeap",
        })?;
    let (payload_start, payload_end) = {
        let full = heap
            .bytes_as_slice_inner(raw)
            .map_err(|_| BinCodecError::InvalidConfig {
                layer: "lengthPrefixed",
                why: "input handle is not a BytesSlice",
            })?;
        parse_length_prefixed_bounds(full, *cursor, base_offset, width, endian, max_frame_len)?
    };
    let sliced = heap
        .bytes_slice_inner(raw, payload_start, payload_end)
        .map_err(|_| BinCodecError::BudgetExceeded {
            at: base_offset.saturating_add(payload_start as u64),
            layer: "lengthPrefixed",
            requested: 32,
        })?;
    *cursor = payload_end;
    Ok(HeapFrameSlice {
        base_offset: base_offset.saturating_add(payload_start as u64),
        bytes: OwnedWord {
            word: sliced,
            heap_id: heap.heap_id(),
            _not_send_sync: PhantomData,
        },
    })
}

/// Encodes a `delimited(delimiter)` frame, rejecting payloads containing `delimiter`
/// (preserving lossless `decode(encode(v)) == v`) or exceeding `max_frame_len`.
pub fn encode_delimited(
    payload: &[u8],
    delimiter: u8,
    max_frame_len: usize,
    out: &mut Vec<u8>,
) -> Result<(), BinCodecError> {
    if payload.len() > max_frame_len {
        return Err(BinCodecError::FrameTooLarge {
            at: 0,
            layer: "delimited",
            len: payload.len() as u64,
            max: max_frame_len as u64,
        });
    }
    if let Some(pos) = payload.iter().position(|&b| b == delimiter) {
        return Err(BinCodecError::BadEncoding {
            at: pos as u64,
            layer: "delimited",
            why: "payload contains frame delimiter byte",
        });
    }
    out.extend_from_slice(payload);
    out.push(delimiter);
    Ok(())
}

/// Decodes one `delimited(delimiter)` frame as a zero-copy borrowed [`FrameSlice`].
pub fn decode_delimited_slice<'a>(
    cursor: &mut BinCursor<'a>,
    delimiter: u8,
    max_frame_len: usize,
) -> Result<FrameSlice<'a>, BinCodecError> {
    let base_offset = cursor.base_pos();
    let rem = cursor.remaining();
    let search_cap = rem.len().min(max_frame_len.saturating_add(1));
    if let Some(idx) = rem[..search_cap].iter().position(|&b| b == delimiter) {
        let bytes = cursor.read_exact(idx, "delimited")?;
        let _ = cursor.read_u8("delimited")?;
        return Ok(FrameSlice { base_offset, bytes });
    }
    if rem.len() > max_frame_len {
        return Err(BinCodecError::FrameTooLarge {
            at: base_offset,
            layer: "delimited",
            len: (max_frame_len + 1) as u64,
            max: max_frame_len as u64,
        });
    }
    Err(BinCodecError::Truncated {
        at: base_offset.saturating_add(rem.len() as u64),
        layer: "delimited",
        need: 1,
        have: 0,
    })
}

fn parse_length_prefixed_bounds(
    full: &[u8],
    header_start: usize,
    base_offset: u64,
    width: LengthWidth,
    endian: Endian,
    max_frame_len: u64,
) -> Result<(usize, usize), BinCodecError> {
    let header_at = base_offset.saturating_add(header_start as u64);
    let hdr_bytes = width.byte_len();
    let have_hdr = full.len().saturating_sub(header_start);
    if have_hdr < hdr_bytes {
        return Err(BinCodecError::Truncated {
            at: header_at,
            layer: "lengthPrefixed",
            need: hdr_bytes,
            have: have_hdr,
        });
    }
    let len = read_length_header(&full[header_start..header_start + hdr_bytes], width, endian);
    let len_usize = checked_frame_len(len, max_frame_len, header_at)?;
    let p_start = header_start + hdr_bytes;
    let have_pay = full.len().saturating_sub(p_start);
    if have_pay < len_usize {
        return Err(BinCodecError::Truncated {
            at: base_offset.saturating_add(p_start as u64),
            layer: "lengthPrefixed",
            need: len_usize,
            have: have_pay,
        });
    }
    Ok((p_start, p_start + len_usize))
}

pub(crate) fn checked_frame_len(
    len: u64,
    max_frame_len: u64,
    header_at: u64,
) -> Result<usize, BinCodecError> {
    if len > max_frame_len {
        return Err(BinCodecError::FrameTooLarge {
            at: header_at,
            layer: "lengthPrefixed",
            len,
            max: max_frame_len,
        });
    }
    let Ok(len_usize) = usize::try_from(len) else {
        return Err(BinCodecError::FrameTooLarge {
            at: header_at,
            layer: "lengthPrefixed",
            len,
            max: max_frame_len,
        });
    };
    Ok(len_usize)
}

fn write_length_header(len: u64, width: LengthWidth, endian: Endian, out: &mut Vec<u8>) {
    match width {
        LengthWidth::W1 => out.push(len as u8),
        LengthWidth::W2 => {
            let v = len as u16;
            let b = match endian {
                Endian::Big => v.to_be_bytes(),
                Endian::Little => v.to_le_bytes(),
            };
            out.extend_from_slice(&b);
        }
        LengthWidth::W4 => {
            let v = len as u32;
            let b = match endian {
                Endian::Big => v.to_be_bytes(),
                Endian::Little => v.to_le_bytes(),
            };
            out.extend_from_slice(&b);
        }
        LengthWidth::W8 => {
            let b = match endian {
                Endian::Big => len.to_be_bytes(),
                Endian::Little => len.to_le_bytes(),
            };
            out.extend_from_slice(&b);
        }
    }
}

pub(crate) fn read_length_header(bytes: &[u8], width: LengthWidth, endian: Endian) -> u64 {
    match width {
        LengthWidth::W1 => u64::from(bytes[0]),
        LengthWidth::W2 => {
            let a = [bytes[0], bytes[1]];
            u64::from(match endian {
                Endian::Big => u16::from_be_bytes(a),
                Endian::Little => u16::from_le_bytes(a),
            })
        }
        LengthWidth::W4 => {
            let a = [bytes[0], bytes[1], bytes[2], bytes[3]];
            u64::from(match endian {
                Endian::Big => u32::from_be_bytes(a),
                Endian::Little => u32::from_le_bytes(a),
            })
        }
        LengthWidth::W8 => {
            let a = [
                bytes[0], bytes[1], bytes[2], bytes[3], bytes[4], bytes[5], bytes[6], bytes[7],
            ];
            match endian {
                Endian::Big => u64::from_be_bytes(a),
                Endian::Little => u64::from_le_bytes(a),
            }
        }
    }
}
