//! Bounds-checked binary cursor and iterative [`ZirType`] decoder.

use num_bigint::BigInt;
use zed_intern::SymId;
use zed_num::Int;
use zed_span::{BytePos, FileId, Span};

use crate::error::CodecError;
use crate::facts::ZirType;

/// Maximum permitted nesting depth for decoded recursive [`ZirType`] and certificate trees.
///
/// Prevents stack exhaustion in derived recursive `Drop` on adversarial inputs while
/// preserving existing deep-type tests (1,500+ levels).
pub(crate) const MAX_TYPE_DEPTH: usize = 2048;

pub(crate) struct BinReader<'a> {
    bytes: &'a [u8],
    pub(crate) pos: usize,
}

impl<'a> BinReader<'a> {
    pub(crate) const fn new(bytes: &'a [u8]) -> Self {
        Self { bytes, pos: 0 }
    }

    pub(crate) const fn remaining(&self) -> usize {
        self.bytes.len().saturating_sub(self.pos)
    }

    pub(crate) fn read_slice(&mut self, len: usize) -> Result<&'a [u8], CodecError> {
        let rem = self.remaining();
        if len > rem {
            return Err(CodecError::Truncated {
                offset: self.pos,
                needed: len,
                remaining: rem,
            });
        }
        let start = self.pos;
        self.pos += len;
        Ok(&self.bytes[start..self.pos])
    }

    pub(crate) fn read_u8(&mut self) -> Result<u8, CodecError> {
        Ok(self.read_slice(1)?[0])
    }

    pub(crate) fn read_bool(&mut self) -> Result<bool, CodecError> {
        let offset = self.pos;
        match self.read_u8()? {
            0 => Ok(false),
            1 => Ok(true),
            byte => Err(CodecError::InvalidBool { offset, byte }),
        }
    }

    pub(crate) fn read_u16(&mut self) -> Result<u16, CodecError> {
        let s = self.read_slice(2)?;
        Ok(u16::from_le_bytes([s[0], s[1]]))
    }

    pub(crate) fn read_u32(&mut self) -> Result<u32, CodecError> {
        let s = self.read_slice(4)?;
        Ok(u32::from_le_bytes([s[0], s[1], s[2], s[3]]))
    }

    pub(crate) fn read_u64(&mut self) -> Result<u64, CodecError> {
        let s = self.read_slice(8)?;
        Ok(u64::from_le_bytes([
            s[0], s[1], s[2], s[3], s[4], s[5], s[6], s[7],
        ]))
    }

    pub(crate) fn read_i64(&mut self) -> Result<i64, CodecError> {
        let s = self.read_slice(8)?;
        Ok(i64::from_le_bytes([
            s[0], s[1], s[2], s[3], s[4], s[5], s[6], s[7],
        ]))
    }

    pub(crate) fn read_opt_u32(&mut self) -> Result<Option<u32>, CodecError> {
        let offset = self.pos;
        match self.read_u8()? {
            0 => Ok(None),
            1 => Ok(Some(self.read_u32()?)),
            tag => Err(CodecError::UnknownTag {
                offset,
                what: "option",
                tag,
            }),
        }
    }

    pub(crate) fn read_count(&mut self, min_item_bytes: usize) -> Result<usize, CodecError> {
        let offset = self.pos;
        let count = self.read_u32()? as usize;
        let max_possible = self.remaining() / min_item_bytes.max(1);
        if count > max_possible {
            return Err(CodecError::Truncated {
                offset,
                needed: count.saturating_mul(min_item_bytes),
                remaining: self.remaining(),
            });
        }
        Ok(count)
    }

    pub(crate) fn read_str(&mut self) -> Result<&'a str, CodecError> {
        let offset = self.pos;
        let len = self.read_count(1)?;
        let slice = self.read_slice(len)?;
        std::str::from_utf8(slice).map_err(|_| CodecError::InvalidUtf8 { offset })
    }

    pub(crate) fn read_sym(&mut self, syms: &[SymId]) -> Result<SymId, CodecError> {
        let offset = self.pos;
        let index = self.read_u32()?;
        syms.get(index as usize)
            .copied()
            .ok_or(CodecError::SymbolOutOfBounds {
                offset,
                index,
                table_len: syms.len(),
            })
    }

    pub(crate) fn read_int(&mut self) -> Result<Int, CodecError> {
        let offset = self.pos;
        match self.read_u8()? {
            0 => Ok(Int::from(self.read_i64()?)),
            1 => {
                let len = self.read_count(1)?;
                let slice = self.read_slice(len)?;
                Ok(Int::from_bigint(BigInt::from_signed_bytes_le(slice)))
            }
            tag => Err(CodecError::UnknownTag {
                offset,
                what: "int",
                tag,
            }),
        }
    }

    pub(crate) fn read_opt_int(&mut self) -> Result<Option<Int>, CodecError> {
        let offset = self.pos;
        match self.read_u8()? {
            0 => Ok(None),
            1 => Ok(Some(self.read_int()?)),
            tag => Err(CodecError::UnknownTag {
                offset,
                what: "opt_int",
                tag,
            }),
        }
    }

    pub(crate) fn read_span(&mut self) -> Result<Span, CodecError> {
        let offset = self.pos;
        match self.read_u8()? {
            0 => Ok(Span::synthetic()),
            1 => {
                let file = FileId(self.read_u32()?);
                let start = BytePos(self.read_u32()?);
                let end = BytePos(self.read_u32()?);
                Ok(Span::new(file, start, end))
            }
            tag => Err(CodecError::UnknownTag {
                offset,
                what: "span",
                tag,
            }),
        }
    }
}

enum UnaryBinType {
    Array,
    Set,
    Range,
}

enum BinTypeFrame {
    Tuple {
        remaining: usize,
        elems: Vec<ZirType>,
    },
    Unary(UnaryBinType),
    Map {
        key: Option<ZirType>,
    },
    Union {
        remaining: usize,
        alts: Vec<ZirType>,
    },
    Fn {
        rem_params: usize,
        rem_results: usize,
        params: Vec<ZirType>,
        results: Vec<ZirType>,
    },
    Record {
        names: Vec<SymId>,
        fields: Vec<(SymId, ZirType)>,
    },
}

pub(crate) fn read_type(r: &mut BinReader<'_>, syms: &[SymId]) -> Result<ZirType, CodecError> {
    let mut stack: Vec<BinTypeFrame> = Vec::new();
    let mut pending_slots: usize = 1;
    let mut pending = read_one_type(r, syms, &mut stack, &mut pending_slots)?;
    if pending.is_none() && stack.len() > MAX_TYPE_DEPTH {
        return Err(CodecError::TypeTooDeep {
            offset: r.pos,
            max: MAX_TYPE_DEPTH,
        });
    }

    loop {
        if let Some(ty) = pending.take() {
            let Some(frame) = stack.pop() else {
                return Ok(ty);
            };
            if let Some(done) = step_type_frame(frame, ty, &mut stack) {
                pending = Some(done);
            }
            continue;
        }
        pending = read_one_type(r, syms, &mut stack, &mut pending_slots)?;
        if pending.is_none() && stack.len() > MAX_TYPE_DEPTH {
            return Err(CodecError::TypeTooDeep {
                offset: r.pos,
                max: MAX_TYPE_DEPTH,
            });
        }
    }
}

fn step_type_frame(
    frame: BinTypeFrame,
    ty: ZirType,
    stack: &mut Vec<BinTypeFrame>,
) -> Option<ZirType> {
    match frame {
        BinTypeFrame::Unary(kind) => Some(match kind {
            UnaryBinType::Array => ZirType::Array(Box::new(ty)),
            UnaryBinType::Set => ZirType::Set(Box::new(ty)),
            UnaryBinType::Range => ZirType::Range(Box::new(ty)),
        }),
        BinTypeFrame::Map { key: None } => {
            stack.push(BinTypeFrame::Map { key: Some(ty) });
            None
        }
        BinTypeFrame::Map { key: Some(k) } => Some(ZirType::Map(Box::new(k), Box::new(ty))),
        BinTypeFrame::Tuple {
            mut remaining,
            mut elems,
        } => {
            elems.push(ty);
            remaining -= 1;
            if remaining == 0 {
                Some(ZirType::Tuple(elems))
            } else {
                stack.push(BinTypeFrame::Tuple { remaining, elems });
                None
            }
        }
        BinTypeFrame::Union {
            mut remaining,
            mut alts,
        } => {
            alts.push(ty);
            remaining -= 1;
            if remaining == 0 {
                Some(ZirType::Union(alts))
            } else {
                stack.push(BinTypeFrame::Union { remaining, alts });
                None
            }
        }
        BinTypeFrame::Fn {
            mut rem_params,
            mut rem_results,
            mut params,
            mut results,
        } => {
            if rem_params > 0 {
                params.push(ty);
                rem_params -= 1;
            } else {
                results.push(ty);
                rem_results -= 1;
            }
            if rem_params == 0 && rem_results == 0 {
                Some(ZirType::Function { params, results })
            } else {
                stack.push(BinTypeFrame::Fn {
                    rem_params,
                    rem_results,
                    params,
                    results,
                });
                None
            }
        }
        BinTypeFrame::Record { names, mut fields } => {
            let sym = names[fields.len()];
            fields.push((sym, ty));
            if fields.len() == names.len() {
                Some(ZirType::Record(fields))
            } else {
                stack.push(BinTypeFrame::Record { names, fields });
                None
            }
        }
    }
}

fn read_one_type(
    r: &mut BinReader<'_>,
    syms: &[SymId],
    stack: &mut Vec<BinTypeFrame>,
    pending_slots: &mut usize,
) -> Result<Option<ZirType>, CodecError> {
    let offset = r.pos;
    let tag = r.read_u8()?;
    *pending_slots = pending_slots.saturating_sub(1);
    match tag {
        0 => Ok(Some(ZirType::Unknown)),
        1 => Ok(Some(ZirType::Unit)),
        2 => Ok(Some(ZirType::Bool)),
        3 => Ok(Some(ZirType::Int)),
        4 => Ok(Some(ZirType::Rat)),
        5 => Ok(Some(ZirType::F64)),
        6 => Ok(Some(ZirType::F32)),
        7 => Ok(Some(ZirType::Str)),
        8 => Ok(Some(ZirType::Bytes)),
        9 => {
            let opt = match r.read_opt_u32()? {
                None => None,
                Some(idx) => Some(syms.get(idx as usize).copied().ok_or_else(|| {
                    CodecError::SymbolOutOfBounds {
                        offset: r.pos.saturating_sub(4),
                        index: idx,
                        table_len: syms.len(),
                    }
                })?),
            };
            Ok(Some(ZirType::Atom(opt)))
        }
        10 => Ok(Some(ZirType::State(r.read_sym(syms)?))),
        11 => read_seq_type_frame(r, offset, stack, pending_slots, false),
        12 => {
            reserve_type_slots(r, r.pos, pending_slots, 1)?;
            stack.push(BinTypeFrame::Unary(UnaryBinType::Array));
            Ok(None)
        }
        13 => read_fn_type_frame(r, offset, stack, pending_slots),
        14 => read_seq_type_frame(r, offset, stack, pending_slots, true),
        15 => read_record_type_frame(r, syms, offset, stack, pending_slots),
        16 => {
            reserve_type_slots(r, r.pos, pending_slots, 2)?;
            stack.push(BinTypeFrame::Map { key: None });
            Ok(None)
        }
        17 => {
            reserve_type_slots(r, r.pos, pending_slots, 1)?;
            stack.push(BinTypeFrame::Unary(UnaryBinType::Set));
            Ok(None)
        }
        18 => {
            reserve_type_slots(r, r.pos, pending_slots, 1)?;
            stack.push(BinTypeFrame::Unary(UnaryBinType::Range));
            Ok(None)
        }
        other => Err(CodecError::UnknownTag {
            offset,
            what: "type",
            tag: other,
        }),
    }
}

fn reserve_type_slots(
    r: &BinReader<'_>,
    offset: usize,
    pending_slots: &mut usize,
    children: usize,
) -> Result<(), CodecError> {
    let total = pending_slots.saturating_add(children);
    if total > r.remaining() {
        return Err(CodecError::Truncated {
            offset,
            needed: total,
            remaining: r.remaining(),
        });
    }
    *pending_slots = total;
    Ok(())
}

fn read_seq_type_frame(
    r: &mut BinReader<'_>,
    offset: usize,
    stack: &mut Vec<BinTypeFrame>,
    pending_slots: &mut usize,
    is_union: bool,
) -> Result<Option<ZirType>, CodecError> {
    let n = r.read_count(1)?;
    if n == 0 {
        return Ok(Some(if is_union {
            ZirType::Union(Vec::new())
        } else {
            ZirType::Tuple(Vec::new())
        }));
    }
    reserve_type_slots(r, offset, pending_slots, n)?;
    if is_union {
        stack.push(BinTypeFrame::Union {
            remaining: n,
            alts: Vec::with_capacity(n),
        });
    } else {
        stack.push(BinTypeFrame::Tuple {
            remaining: n,
            elems: Vec::with_capacity(n),
        });
    }
    Ok(None)
}

fn read_fn_type_frame(
    r: &mut BinReader<'_>,
    offset: usize,
    stack: &mut Vec<BinTypeFrame>,
    pending_slots: &mut usize,
) -> Result<Option<ZirType>, CodecError> {
    let np = r.read_count(1)?;
    let nr = r.read_count(1)?;
    let children = np.saturating_add(nr);
    if children == 0 {
        return Ok(Some(ZirType::Function {
            params: Vec::new(),
            results: Vec::new(),
        }));
    }
    reserve_type_slots(r, offset, pending_slots, children)?;
    stack.push(BinTypeFrame::Fn {
        rem_params: np,
        rem_results: nr,
        params: Vec::with_capacity(np),
        results: Vec::with_capacity(nr),
    });
    Ok(None)
}

fn read_record_type_frame(
    r: &mut BinReader<'_>,
    syms: &[SymId],
    offset: usize,
    stack: &mut Vec<BinTypeFrame>,
    pending_slots: &mut usize,
) -> Result<Option<ZirType>, CodecError> {
    let n = r.read_count(5)?;
    let mut names = Vec::with_capacity(n);
    for _ in 0..n {
        names.push(r.read_sym(syms)?);
    }
    if n == 0 {
        return Ok(Some(ZirType::Record(Vec::new())));
    }
    reserve_type_slots(r, offset, pending_slots, n)?;
    stack.push(BinTypeFrame::Record {
        names,
        fields: Vec::with_capacity(n),
    });
    Ok(None)
}
