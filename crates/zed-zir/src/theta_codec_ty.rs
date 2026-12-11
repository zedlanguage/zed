//! Iterative `ZirType` binary encoder/decoder and primitive byte-reader helpers
//! backing [`crate::theta_codec`].

use zed_intern::{Interner, SymId};

use crate::codec_bin_dec_reader::MAX_TYPE_DEPTH;
use crate::facts::ZirType;
use crate::theta_validate::ThetaError;

const MAX_DECODE_ITEMS: usize = 1 << 20;

pub(crate) fn encode_zir_type(buf: &mut Vec<u8>, root: &ZirType, interner: &Interner) {
    let mut stack = vec![root];
    while let Some(ty) = stack.pop() {
        encode_one_zir_type(buf, ty, interner, &mut stack);
    }
}

fn encode_one_zir_type<'a>(
    buf: &mut Vec<u8>,
    ty: &'a ZirType,
    interner: &Interner,
    stack: &mut Vec<&'a ZirType>,
) {
    match ty {
        ZirType::Unknown => buf.push(0),
        ZirType::Unit => buf.push(1),
        ZirType::Bool => buf.push(2),
        ZirType::Int => buf.push(3),
        ZirType::Rat => buf.push(4),
        ZirType::F64 => buf.push(5),
        ZirType::F32 => buf.push(6),
        ZirType::Str => buf.push(7),
        ZirType::Bytes => buf.push(8),
        ZirType::Atom(opt) => {
            buf.push(9);
            match opt {
                Some(s) => {
                    buf.push(1);
                    push_str(buf, interner.resolve_or_empty(*s));
                }
                None => buf.push(0),
            }
        }
        ZirType::State(s) => {
            buf.push(10);
            push_str(buf, interner.resolve_or_empty(*s));
        }
        ZirType::Tuple(xs) => {
            buf.push(11);
            push_len_and_rev(buf, xs, stack);
        }
        ZirType::Record(fs) => {
            buf.push(12);
            push_u32(buf, u32::try_from(fs.len()).unwrap_or(u32::MAX));
            for (name, _) in fs {
                push_str(buf, interner.resolve_or_empty(*name));
            }
            for (_, t) in fs.iter().rev() {
                stack.push(t);
            }
        }
        ZirType::Array(inner) => push_unary_ty(buf, 13, inner, stack),
        ZirType::Map(k, v) => {
            buf.push(14);
            stack.push(v);
            stack.push(k);
        }
        ZirType::Set(inner) => push_unary_ty(buf, 15, inner, stack),
        ZirType::Range(inner) => push_unary_ty(buf, 16, inner, stack),
        ZirType::Function { params, results } => {
            buf.push(17);
            push_u32(buf, u32::try_from(params.len()).unwrap_or(u32::MAX));
            push_u32(buf, u32::try_from(results.len()).unwrap_or(u32::MAX));
            for t in results.iter().rev() {
                stack.push(t);
            }
            for t in params.iter().rev() {
                stack.push(t);
            }
        }
        ZirType::Union(xs) => {
            buf.push(18);
            push_len_and_rev(buf, xs, stack);
        }
    }
}

fn push_unary_ty<'a>(buf: &mut Vec<u8>, tag: u8, inner: &'a ZirType, stack: &mut Vec<&'a ZirType>) {
    buf.push(tag);
    stack.push(inner);
}

fn push_len_and_rev<'a>(buf: &mut Vec<u8>, xs: &'a [ZirType], stack: &mut Vec<&'a ZirType>) {
    push_u32(buf, u32::try_from(xs.len()).unwrap_or(u32::MAX));
    for t in xs.iter().rev() {
        stack.push(t);
    }
}

enum TyBuild {
    ReadOne,
    FinishTuple(usize),
    FinishRecord(Vec<SymId>),
    FinishArray,
    FinishMap,
    FinishSet,
    FinishRange,
    FinishFunction { p: usize, r: usize },
    FinishUnion(usize),
}

pub(crate) fn decode_zir_type(
    r: &mut Reader<'_>,
    interner: &mut Interner,
) -> Result<ZirType, ThetaError> {
    let mut work = vec![TyBuild::ReadOne];
    let mut vals: Vec<ZirType> = Vec::new();
    let mut open_depth: usize = 0;
    let mut pending_reads: usize = 1;
    while let Some(step) = work.pop() {
        match step {
            TyBuild::ReadOne => {
                pending_reads = pending_reads.saturating_sub(1);
                decode_ty_tag(
                    r,
                    interner,
                    &mut work,
                    &mut vals,
                    &mut open_depth,
                    &mut pending_reads,
                )?;
            }
            TyBuild::FinishTuple(n) => {
                open_depth = open_depth.saturating_sub(1);
                let items = drain_tys(&mut vals, n);
                vals.push(ZirType::Tuple(items));
            }
            TyBuild::FinishRecord(names) => {
                open_depth = open_depth.saturating_sub(1);
                let tys = drain_tys(&mut vals, names.len());
                vals.push(ZirType::Record(names.into_iter().zip(tys).collect()));
            }
            TyBuild::FinishArray => {
                open_depth = open_depth.saturating_sub(1);
                let t = pop_ty(&mut vals)?;
                vals.push(ZirType::Array(Box::new(t)));
            }
            TyBuild::FinishMap => {
                open_depth = open_depth.saturating_sub(1);
                let v = pop_ty(&mut vals)?;
                let k = pop_ty(&mut vals)?;
                vals.push(ZirType::Map(Box::new(k), Box::new(v)));
            }
            TyBuild::FinishSet => {
                open_depth = open_depth.saturating_sub(1);
                let t = pop_ty(&mut vals)?;
                vals.push(ZirType::Set(Box::new(t)));
            }
            TyBuild::FinishRange => {
                open_depth = open_depth.saturating_sub(1);
                let t = pop_ty(&mut vals)?;
                vals.push(ZirType::Range(Box::new(t)));
            }
            TyBuild::FinishFunction { p, r: rc } => {
                open_depth = open_depth.saturating_sub(1);
                let results = drain_tys(&mut vals, rc);
                let params = drain_tys(&mut vals, p);
                vals.push(ZirType::Function { params, results });
            }
            TyBuild::FinishUnion(n) => {
                open_depth = open_depth.saturating_sub(1);
                let items = drain_tys(&mut vals, n);
                vals.push(ZirType::Union(items));
            }
        }
    }
    pop_ty(&mut vals)
}

fn decode_ty_tag(
    r: &mut Reader<'_>,
    interner: &mut Interner,
    work: &mut Vec<TyBuild>,
    vals: &mut Vec<ZirType>,
    open_depth: &mut usize,
    pending_reads: &mut usize,
) -> Result<(), ThetaError> {
    let tag = r.read_u8()?;
    if let Some(prim) = decode_primitive_ty(tag) {
        vals.push(prim);
        return Ok(());
    }
    match tag {
        9 => {
            let opt = match r.read_u8()? {
                0 => None,
                1 => Some(interner.intern(r.read_str()?)),
                _ => {
                    return Err(ThetaError::Codec {
                        reason: "invalid atom option tag",
                    });
                }
            };
            vals.push(ZirType::Atom(opt));
        }
        10 => vals.push(ZirType::State(interner.intern(r.read_str()?))),
        11 => {
            let n = r.read_count()?;
            schedule_ty_list(
                r.remaining(),
                work,
                open_depth,
                pending_reads,
                TyBuild::FinishTuple(0),
                n,
            )?;
        }
        12 => {
            let n = r.read_count()?;
            let mut names = Vec::with_capacity(n);
            for _ in 0..n {
                names.push(interner.intern(r.read_str()?));
            }
            schedule_ty_list(
                r.remaining(),
                work,
                open_depth,
                pending_reads,
                TyBuild::FinishRecord(names),
                n,
            )?;
        }
        13 => schedule_ty_list(
            r.remaining(),
            work,
            open_depth,
            pending_reads,
            TyBuild::FinishArray,
            1,
        )?,
        14 => schedule_ty_list(
            r.remaining(),
            work,
            open_depth,
            pending_reads,
            TyBuild::FinishMap,
            2,
        )?,
        15 => schedule_ty_list(
            r.remaining(),
            work,
            open_depth,
            pending_reads,
            TyBuild::FinishSet,
            1,
        )?,
        16 => schedule_ty_list(
            r.remaining(),
            work,
            open_depth,
            pending_reads,
            TyBuild::FinishRange,
            1,
        )?,
        17 => {
            let p = r.read_count()?;
            let rc = r.read_count()?;
            let total = p.checked_add(rc).ok_or(ThetaError::Codec {
                reason: "ZirType function arity overflow",
            })?;
            schedule_ty_list(
                r.remaining(),
                work,
                open_depth,
                pending_reads,
                TyBuild::FinishFunction { p, r: rc },
                total,
            )?;
        }
        18 => {
            let n = r.read_count()?;
            schedule_ty_list(
                r.remaining(),
                work,
                open_depth,
                pending_reads,
                TyBuild::FinishUnion(0),
                n,
            )?;
        }
        _ => {
            return Err(ThetaError::Codec {
                reason: "invalid ZirType tag",
            });
        }
    }
    Ok(())
}

fn decode_primitive_ty(tag: u8) -> Option<ZirType> {
    match tag {
        0 => Some(ZirType::Unknown),
        1 => Some(ZirType::Unit),
        2 => Some(ZirType::Bool),
        3 => Some(ZirType::Int),
        4 => Some(ZirType::Rat),
        5 => Some(ZirType::F64),
        6 => Some(ZirType::F32),
        7 => Some(ZirType::Str),
        8 => Some(ZirType::Bytes),
        _ => None,
    }
}

fn schedule_ty_list(
    remaining: usize,
    work: &mut Vec<TyBuild>,
    open_depth: &mut usize,
    pending_reads: &mut usize,
    finish: TyBuild,
    count: usize,
) -> Result<(), ThetaError> {
    let next_depth = open_depth.saturating_add(1);
    if next_depth > MAX_TYPE_DEPTH {
        return Err(ThetaError::Codec {
            reason: "ZirType nesting exceeds max depth",
        });
    }
    let next_pending = pending_reads.saturating_add(count);
    if next_pending > remaining {
        return Err(ThetaError::Codec {
            reason: "ZirType child count exceeds remaining payload",
        });
    }
    *open_depth = next_depth;
    *pending_reads = next_pending;
    let adjusted = match finish {
        TyBuild::FinishTuple(_) => TyBuild::FinishTuple(count),
        TyBuild::FinishUnion(_) => TyBuild::FinishUnion(count),
        other => other,
    };
    work.push(adjusted);
    for _ in 0..count {
        work.push(TyBuild::ReadOne);
    }
    Ok(())
}

fn drain_tys(vals: &mut Vec<ZirType>, n: usize) -> Vec<ZirType> {
    let start = vals.len().saturating_sub(n);
    vals.drain(start..).collect()
}

fn pop_ty(vals: &mut Vec<ZirType>) -> Result<ZirType, ThetaError> {
    vals.pop().ok_or(ThetaError::Codec {
        reason: "underflow decoding ZirType",
    })
}

pub(crate) fn push_u16(buf: &mut Vec<u8>, v: u16) {
    buf.extend_from_slice(&v.to_le_bytes());
}

pub(crate) fn push_u32(buf: &mut Vec<u8>, v: u32) {
    buf.extend_from_slice(&v.to_le_bytes());
}

pub(crate) fn push_u64(buf: &mut Vec<u8>, v: u64) {
    buf.extend_from_slice(&v.to_le_bytes());
}

pub(crate) fn push_opt_u32(buf: &mut Vec<u8>, v: Option<u32>) {
    match v {
        Some(x) => {
            buf.push(1);
            push_u32(buf, x);
        }
        None => buf.push(0),
    }
}

pub(crate) fn push_u32_vec(buf: &mut Vec<u8>, xs: &[u32]) {
    push_u32(buf, u32::try_from(xs.len()).unwrap_or(u32::MAX));
    for &x in xs {
        push_u32(buf, x);
    }
}

pub(crate) fn push_str(buf: &mut Vec<u8>, s: &str) {
    push_u32(buf, u32::try_from(s.len()).unwrap_or(u32::MAX));
    buf.extend_from_slice(s.as_bytes());
}

pub(crate) struct Reader<'a> {
    bytes: &'a [u8],
    pos: usize,
}

impl<'a> Reader<'a> {
    pub(crate) const fn new(bytes: &'a [u8]) -> Self {
        Self { bytes, pos: 0 }
    }

    pub(crate) const fn is_eof(&self) -> bool {
        self.pos == self.bytes.len()
    }

    pub(crate) fn read_bytes(&mut self, n: usize) -> Result<&'a [u8], ThetaError> {
        let end = self.pos.checked_add(n).ok_or(ThetaError::Codec {
            reason: "length overflow",
        })?;
        let slice = self.bytes.get(self.pos..end).ok_or(ThetaError::Codec {
            reason: "unexpected EOF",
        })?;
        self.pos = end;
        Ok(slice)
    }

    pub(crate) fn read_u8(&mut self) -> Result<u8, ThetaError> {
        Ok(self.read_bytes(1)?[0])
    }

    pub(crate) fn read_bool(&mut self) -> Result<bool, ThetaError> {
        match self.read_u8()? {
            0 => Ok(false),
            1 => Ok(true),
            _ => Err(ThetaError::Codec {
                reason: "invalid bool byte",
            }),
        }
    }

    pub(crate) fn read_u16(&mut self) -> Result<u16, ThetaError> {
        let b = self.read_bytes(2)?;
        Ok(u16::from_le_bytes([b[0], b[1]]))
    }

    pub(crate) fn read_u32(&mut self) -> Result<u32, ThetaError> {
        let b = self.read_bytes(4)?;
        Ok(u32::from_le_bytes([b[0], b[1], b[2], b[3]]))
    }

    pub(crate) fn read_u64(&mut self) -> Result<u64, ThetaError> {
        let b = self.read_bytes(8)?;
        Ok(u64::from_le_bytes([
            b[0], b[1], b[2], b[3], b[4], b[5], b[6], b[7],
        ]))
    }

    pub(crate) fn read_opt_u32(&mut self) -> Result<Option<u32>, ThetaError> {
        match self.read_u8()? {
            0 => Ok(None),
            1 => Ok(Some(self.read_u32()?)),
            _ => Err(ThetaError::Codec {
                reason: "invalid option tag",
            }),
        }
    }

    pub(crate) fn remaining(&self) -> usize {
        self.bytes.len().saturating_sub(self.pos)
    }

    pub(crate) fn read_count(&mut self) -> Result<usize, ThetaError> {
        let n = self.read_u32()? as usize;
        if n > MAX_DECODE_ITEMS || n > self.bytes.len().saturating_sub(self.pos) {
            return Err(ThetaError::Codec {
                reason: "count exceeds remaining payload",
            });
        }
        Ok(n)
    }

    pub(crate) fn read_u32_vec(&mut self) -> Result<Vec<u32>, ThetaError> {
        let n = self.read_count()?;
        let mut out = Vec::with_capacity(n);
        for _ in 0..n {
            out.push(self.read_u32()?);
        }
        Ok(out)
    }

    pub(crate) fn read_str(&mut self) -> Result<&'a str, ThetaError> {
        let n = self.read_count()?;
        let raw = self.read_bytes(n)?;
        std::str::from_utf8(raw).map_err(|_| ThetaError::Codec {
            reason: "invalid UTF-8 string",
        })
    }
}
