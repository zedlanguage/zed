//! Target-independent numeric and aggregate operators.
#![forbid(unsafe_code)]
use super::{
    MlirLowerError as Error,
    graph::{Arg, Builder, Inst, Reg, Result},
};
use zed_zir::{NodeId, NodeKind, PrimOp as P, TargetArch, required_feature_mask};
fn scalar_device(p: P) -> Option<&'static str> {
    Some(match p {
        P::Add => "add",
        P::Sub => "sub",
        P::Mul => "mul",
        P::Div => "div",
        P::Mod => "mod",
        P::Lt => "lt",
        P::Le => "le",
        P::Gt => "gt",
        P::Ge => "ge",
        P::Eq => "eq",
        P::Ne => "ne",
        P::Neg => "neg",
        P::Abs => "abs",
        P::Not => "not",
        P::And => "and",
        P::Or => "or",
        P::Xor => "xor",
        P::ArrayGet => "get",
        P::ArrayPush => "push",
        P::ArrayConcat => "concat",
        P::ArraySet => "set",
        P::ArrayLen => "len",
        P::IsAnyAtom => "isatom",
        P::CastToF64 => "as64",
        P::CastToF32 => "as32",
        P::CastFloatFormat => "cast_float_fmt",
        _ => return None,
    })
}
fn scalar_host(p: P) -> Option<&'static str> {
    Some(match p {
        P::StrFromCodepoint => "str_from_cp",
        P::StrCharAt => "str_char_at",
        P::StrSlice => "str_slice",
        P::StrByteAt => "str_byte_at",
        P::StrLen => "str_len",
        P::StrByteLen => "str_byte_len",
        P::StrBytes => "str_bytes",
        P::StrFromBytes => "str_from_bytes",
        P::StrCodepoints => "str_codepoints",
        P::StrSplit => "str_split",
        P::StrJoin => "str_join",
        P::StrLower => "str_lower",
        P::StrUpper => "str_upper",
        P::StrTrim => "str_trim",
        P::StrNfc => "str_nfc",
        P::StrNfd => "str_nfd",
        P::StrNfkc => "str_nfkc",
        P::StrNfkd => "str_nfkd",
        P::BytesLen => "bytes_len",
        P::BytesGet => "bytes_get",
        P::BytesSlice => "bytes_slice",
        P::BytesConcat => "bytes_concat",
        P::BitAnd => "bit_and",
        P::BitOr => "bit_or",
        P::BitXor => "bit_xor",
        P::BitNot => "bit_not",
        P::Shl => "shl",
        P::Shr => "shr",
        P::CastToInt => "asint",
        P::CastToStr => "asstr",
        P::CastF32ToStr => "asf32str",
        P::ArraySlice => "arr_slice",
        P::AtomTag => "atom_tag",
        P::AtomPayload => "atom_payload",
        P::RangeMake { inclusive: false } => "range_excl",
        P::RangeMake { inclusive: true } => "range_incl",
        P::RangeMakeOpen => "range_open",
        P::RangeLen => "range_len",
        P::RangeGet => "range_get",
        P::RangeContains => "range_contains",
        P::RangeSlice => "range_slice",
        _ => return None,
    })
}
pub(super) fn supported(p: P, host: bool) -> bool {
    scalar_device(p).is_some()
        || matches!(
            p,
            P::RecordWith(_)
                | P::TupleGet(_)
                | P::RecordGet(_)
                | P::AtomIs(_)
                | P::ArrayMake
                | P::TupleMake
                | P::RecordMake
        )
        || (host
            && (scalar_host(p).is_some()
                || matches!(p, P::BytesMake | P::AtomWrap(_) | P::TargetHasIntrinsic(_))))
}
impl Builder<'_, '_> {
    pub fn primitive(&mut self, id: NodeId, p: P, a: &[Reg], o: Reg) -> Result<()> {
        if let Some(name) = scalar_device(p).or_else(|| self.host.then(|| scalar_host(p)).flatten())
        {
            self.eval(o, name, a.iter().copied().map(Arg::Reg));
            return Ok(());
        }
        match p {
            P::RecordWith(key) => {
                self.eval(
                    o,
                    "withfield",
                    [a[0].into(), Arg::Word(4, i64::from(key.0)), a[1].into()],
                );
            }
            P::TupleGet(i) => {
                self.eval(o, "get", [a[0].into(), Arg::Word(0, i.into())]);
            }
            P::RecordGet(s) | P::AtomIs(s) => {
                self.eval(
                    o,
                    if matches!(p, P::RecordGet(_)) {
                        "field"
                    } else {
                        "atomis"
                    },
                    [a[0].into(), Arg::Word(4, s.0.into())],
                );
            }
            P::ArrayMake | P::TupleMake | P::RecordMake => {
                let tag = match p {
                    P::ArrayMake => 6,
                    P::TupleMake => 7,
                    _ => 8,
                };
                self.eval(o, "alloc", [Arg::Word(tag, a.len() as i64)]);
                for (i, &r) in a.iter().enumerate() {
                    let t = self.scratch();
                    self.eval(t, "store", [o.into(), Arg::Word(0, i as i64), r.into()]);
                }
            }
            P::BytesMake if self.host => {
                self.eval(o, "bytes_new", [Arg::Word(0, a.len() as i64)]);
                for (i, &r) in a.iter().enumerate() {
                    let t = self.scratch();
                    self.eval(t, "bytes_put", [o.into(), Arg::Word(0, i as i64), r.into()]);
                }
            }
            P::AtomWrap(sym) if self.host => {
                let payload = if a.len() == 1 {
                    a[0]
                } else {
                    let tup = self.scratch();
                    self.eval(tup, "alloc", [Arg::Word(7, a.len() as i64)]);
                    for (i, &r) in a.iter().enumerate() {
                        let t = self.scratch();
                        self.eval(t, "store", [tup.into(), Arg::Word(0, i as i64), r.into()]);
                    }
                    tup
                };
                self.eval(o, "alloc", [Arg::Word(11, 2)]);
                let t0 = self.scratch();
                self.eval(
                    t0,
                    "store",
                    [o.into(), Arg::Word(0, 0), Arg::Word(4, i64::from(sym.0))],
                );
                let t1 = self.scratch();
                self.eval(t1, "store", [o.into(), Arg::Word(0, 1), payload.into()]);
            }
            P::TargetHasIntrinsic(iid) if self.host => {
                let req = required_feature_mask(TargetArch::host(), iid);
                let has = req != u64::MAX && (zed_rt::host_cpu_feature_mask() & req) == req;
                self.ops.push(Inst::Copy(o, Arg::Word(1, i64::from(has))));
            }
            _ => return Err(Error::Unsupported(id, NodeKind::Prim(p))),
        }
        Ok(())
    }
}
