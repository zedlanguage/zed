//! Value-level execution shared by the reference interpreter and the native codec ABI.
#![forbid(unsafe_code)]

use crate::{codec_bin as bin, codec_text as text};
use std::borrow::Cow;

pub use crate::codec_value_archive::MAX_DECOMPRESSED_BYTES;

/// Values crossing a codec layer. Bytes can borrow the native input buffer.
#[derive(Debug, PartialEq)]
pub enum CodecValue<'a> {
    /// Exact scalar in the range of the binary codecs.
    Int(i128),
    /// IEEE scalar.
    Float(f64),
    /// Binary wire or payload.
    Bytes(Cow<'a, [u8]>),
    /// Unicode text.
    Text(String),
    /// Sequence of values (including rows and fields).
    List(Vec<CodecValue<'a>>),
    /// Archive entry tuple.
    Tuple(Vec<CodecValue<'a>>),
}

/// Failure at a byte offset in the current layer.
#[derive(Debug)]
pub struct CodecFailure {
    /// First offending byte.
    pub at: u64,
    /// Codec reporting the error.
    pub layer: &'static str,
    /// Diagnostic reason.
    pub why: String,
}

impl CodecFailure {
    pub(crate) fn invalid(layer: &'static str, why: &str) -> Self {
        Self {
            at: 0,
            layer,
            why: why.to_owned(),
        }
    }
}

impl From<bin::BinCodecError> for CodecFailure {
    fn from(err: bin::BinCodecError) -> Self {
        Self {
            at: err.base_offset(),
            layer: err.layer(),
            why: err.to_string(),
        }
    }
}

impl From<text::TextCodecError> for CodecFailure {
    fn from(err: text::TextCodecError) -> Self {
        Self {
            at: err.base_offset(),
            layer: err.layer(),
            why: err.to_string(),
        }
    }
}

pub(crate) type Output = Result<CodecValue<'static>, CodecFailure>;

impl<'a> CodecValue<'a> {
    pub(crate) fn bytes(&self) -> Result<&[u8], CodecFailure> {
        match self {
            Self::Bytes(b) => Ok(b),
            _ => Err(CodecFailure::invalid("codec", "expected Bytes")),
        }
    }

    pub(crate) fn text(&self) -> Result<&str, CodecFailure> {
        match self {
            Self::Text(t) => Ok(t),
            _ => Err(CodecFailure::invalid("codec", "expected Utf8String")),
        }
    }

    pub(crate) fn items(&self) -> Result<&[Self], CodecFailure> {
        match self {
            Self::List(v) => Ok(v),
            _ => Err(CodecFailure::invalid("codec", "expected array")),
        }
    }
}

/// Executes the signed layer instruction emitted by the standard prelude.
/// Positive instructions encode, negative instructions decode.
pub fn apply_codec(op: i64, param: i64, value: CodecValue<'_>) -> Output {
    let id = op.unsigned_abs();
    match id {
        1..=17 => binary(id, op > 0, param, &value),
        18..=30 => crate::codec_value_text::apply(id, op > 0, param, &value),
        31..=37 | 39 | 40 => crate::codec_value_archive::apply(id, op > 0, param, value),
        38 => crate::codec_value_offset::rebase(param, &value),
        _ => Err(CodecFailure::invalid("codec", "unknown layer")),
    }
}

fn frame_config<T>(_: T) -> CodecFailure {
    CodecFailure::invalid("frame", "invalid framing parameter")
}

fn binary(id: u64, encode: bool, param: i64, value: &CodecValue<'_>) -> Output {
    let endian = if param < 0 {
        bin::Endian::Little
    } else {
        bin::Endian::Big
    };
    if id <= 12 {
        return scalar(id, encode, endian, value);
    }
    let data = value.bytes()?;
    let init_cap = match (id, encode) {
        (16, true) => data.len().saturating_mul(2),
        (16, false) => data.len() / 2,
        (17, true) => data.len().div_ceil(3).saturating_mul(4),
        (17, false) => (data.len() / 4).saturating_mul(3),
        _ => data.len().saturating_add(8),
    };
    let mut out = Vec::with_capacity(init_cap);
    let mut cur = bin::BinCursor::new(data);
    match id {
        13 => {
            let n = usize::try_from(param).map_err(frame_config)?;
            if encode {
                bin::encode_fixed_size(data, n, &mut out)?;
            } else {
                out.extend(bin::decode_fixed_size_slice(&mut cur, n)?.bytes);
            }
        }
        14 => {
            let width = match param.unsigned_abs() {
                1 => bin::LengthWidth::W1,
                2 => bin::LengthWidth::W2,
                4 => bin::LengthWidth::W4,
                8 => bin::LengthWidth::W8,
                _ => return Err(frame_config(())),
            };
            if encode {
                bin::encode_length_prefixed(data, width, endian, u64::MAX, &mut out)?;
            } else {
                out.extend(
                    bin::decode_length_prefixed_slice(&mut cur, width, endian, u64::MAX)?.bytes,
                );
            }
        }
        15 => {
            let byte = u8::try_from(param).map_err(frame_config)?;
            if encode {
                bin::encode_delimited(data, byte, usize::MAX, &mut out)?;
            } else {
                out.extend(bin::decode_delimited_slice(&mut cur, byte, usize::MAX)?.bytes);
            }
        }
        16 if encode => {
            bin::encode_hex(data, &mut out);
        }
        16 => {
            bin::decode_hex(data, 0, None, &mut out)?;
        }
        _ if encode => {
            bin::encode_base64(data, &mut out);
        }
        _ => {
            bin::decode_base64(data, 0, None, &mut out)?;
        }
    }
    if !encode && id <= 15 {
        finish_item(&cur)?;
    }
    Ok(CodecValue::Bytes(out.into()))
}

fn finish_item(cur: &bin::BinCursor<'_>) -> Result<(), CodecFailure> {
    if cur.is_empty() {
        Ok(())
    } else {
        Err(CodecFailure {
            at: cur.base_pos(),
            layer: "binary",
            why: "trailing bytes after item".into(),
        })
    }
}

fn scalar(id: u64, encode: bool, endian: bin::Endian, value: &CodecValue<'_>) -> Output {
    if !encode {
        let mut c = bin::BinCursor::new(value.bytes()?);
        let v = match id {
            1 => CodecValue::Int(bin::decode_u8(&mut c)?.into()),
            2 => CodecValue::Int(bin::decode_i8(&mut c)?.into()),
            3 => CodecValue::Int(bin::decode_u16(&mut c, endian)?.into()),
            4 => CodecValue::Int(bin::decode_i16(&mut c, endian)?.into()),
            5 => CodecValue::Int(bin::decode_u32(&mut c, endian)?.into()),
            6 => CodecValue::Int(bin::decode_i32(&mut c, endian)?.into()),
            7 => CodecValue::Int(bin::decode_u64(&mut c, endian)?.into()),
            8 => CodecValue::Int(bin::decode_i64(&mut c, endian)?.into()),
            9 => CodecValue::Float(bin::decode_f32_canonical(&mut c, endian)?.into()),
            10 => CodecValue::Float(bin::decode_f64_canonical(&mut c, endian)?),
            11 => CodecValue::Int(bin::decode_uleb128(&mut c)?.into()),
            _ => CodecValue::Int(bin::decode_sleb128(&mut c)?.into()),
        };
        finish_item(&c)?;
        return Ok(v);
    }
    let mut buf = Vec::with_capacity(8);
    let range = |_| CodecFailure::invalid("scalar", "integer outside codec range");
    match (id, value) {
        (1, CodecValue::Int(n)) => bin::encode_u8((*n).try_into().map_err(range)?, &mut buf),
        (2, CodecValue::Int(n)) => bin::encode_i8((*n).try_into().map_err(range)?, &mut buf),
        (3, CodecValue::Int(n)) => {
            bin::encode_u16((*n).try_into().map_err(range)?, endian, &mut buf)
        }
        (4, CodecValue::Int(n)) => {
            bin::encode_i16((*n).try_into().map_err(range)?, endian, &mut buf)
        }
        (5, CodecValue::Int(n)) => {
            bin::encode_u32((*n).try_into().map_err(range)?, endian, &mut buf)
        }
        (6, CodecValue::Int(n)) => {
            bin::encode_i32((*n).try_into().map_err(range)?, endian, &mut buf)
        }
        (7, CodecValue::Int(n)) => {
            bin::encode_u64((*n).try_into().map_err(range)?, endian, &mut buf)
        }
        (8, CodecValue::Int(n)) => {
            bin::encode_i64((*n).try_into().map_err(range)?, endian, &mut buf)
        }
        (9, CodecValue::Float(n)) => bin::encode_f32(*n as f32, endian, &mut buf),
        (10, CodecValue::Float(n)) => bin::encode_f64(*n, endian, &mut buf),
        (11, CodecValue::Int(n)) => {
            bin::encode_uleb128((*n).try_into().map_err(range)?, &mut buf);
        }
        (12, CodecValue::Int(n)) => {
            bin::encode_sleb128((*n).try_into().map_err(range)?, &mut buf);
        }
        _ => return Err(CodecFailure::invalid("scalar", "expected numeric scalar")),
    }
    Ok(CodecValue::Bytes(buf.into()))
}

/// Rejects invalid instruction parameters before inspecting or allocating a payload.
#[must_use]
pub fn valid_param(op: i64, param: i64) -> bool {
    match op.unsigned_abs() {
        3..=10 => matches!(param, 1 | -1),
        13 => param > 0,
        14 => matches!(param.unsigned_abs(), 1 | 2 | 4 | 8),
        15 => u8::try_from(param).is_ok(),
        26 => matches!(param, 0 | 1),
        18..=20 => matches!(param.unsigned_abs(), 1 | 2),
        25 => u32::try_from(param).ok().and_then(char::from_u32).is_some(),
        1..=30 | 36..=37 => param == 0,
        31..=35 | 39 | 40 => {
            param == 0
                || (op < 0 && u64::try_from(param).is_ok_and(|n| n <= MAX_DECOMPRESSED_BYTES))
        }
        38 => (1..=35).contains(&param) || matches!(param, 39 | 40),
        _ => false,
    }
}
