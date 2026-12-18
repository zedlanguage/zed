//! Primitive lowering, aggregate layouts, and packed small lookup tables.
#![forbid(unsafe_code)]
use super::{
    WasmLowerError as Error,
    lower::{Function, Result},
};
use std::fmt::Write as _;
use zed_zir::{ConstVal, NodeId, NodeKind, PrimOp as P, ValueId, ValueOrigin, ZirType};

impl Function<'_> {
    pub(super) fn prim(&mut self, id: NodeId, p: P, a: &[ValueId], out: ValueId) -> Result {
        match p {
            P::RecordMake => self.record(a, out)?,
            P::TupleMake | P::ArrayMake | P::BytesMake => self.sequence(p, a, out),
            P::ArrayGet if self.lookup_table(a) => {}
            P::ArrayGet | P::TupleGet(_) | P::BytesGet | P::StrByteAt => {
                self.get(a[0]);
                if let P::TupleGet(i) = p {
                    self.word(i.into());
                } else {
                    self.get(a[1]);
                    self.ins("call $integer");
                }
                self.ins(if matches!(p, P::BytesGet | P::StrByteAt) {
                    "i32.const 1 call $get"
                } else {
                    "i32.const 0 call $get"
                });
            }
            P::ArrayLen | P::BytesLen | P::StrByteLen => {
                self.get(a[0]);
                self.ins("call $len i64.extend_i32_u call $int");
            }
            P::ArraySlice | P::BytesSlice => {
                self.get(a[0]);
                for &v in &a[1..] {
                    self.get(v);
                    self.ins("call $integer");
                }
                self.ins(if p == P::ArraySlice {
                    "i32.const 8 call $slice"
                } else {
                    "i32.const 1 call $slice"
                });
            }
            P::RecordGet(sym) | P::RecordWith(sym) => {
                self.get(a[0]);
                self.word((u64::from(sym.0) << 4) | 3);
                if matches!(p, P::RecordWith(_)) {
                    self.get(a[1]);
                    self.ins("call $record_with");
                } else {
                    self.ins("call $field");
                }
            }
            P::ArrayConcat | P::BytesConcat => {
                self.gets(a);
                self.ins(if p == P::ArrayConcat {
                    "i32.const 8 call $concat"
                } else {
                    "i32.const 1 call $concat"
                });
            }
            P::SeqConcat => {
                self.gets(a);
                self.get(a[0]);
                self.ins(concat!(
                    "call $tag i32.const 7 i32.ge_u ",
                    "if (result i32) i32.const 8 else i32.const 1 end call $concat"
                ));
            }
            P::ArraySet => {
                self.get(a[0]);
                self.get(a[1]);
                self.ins("call $integer");
                self.get(a[2]);
                self.ins("call $array_set");
            }
            P::ArrayPush => {
                self.gets(a);
                self.ins("call $array_push");
            }
            _ => return self.scalar(id, p, a, out),
        }
        Ok(())
    }
    fn scalar(&mut self, id: NodeId, p: P, a: &[ValueId], out: ValueId) -> Result {
        match p {
            P::AtomWrap(sym) => {
                self.word((u64::from(sym.0) << 4) | 3);
                if a.len() == 1 {
                    self.get(a[0]);
                } else {
                    self.sequence(P::TupleMake, a, out);
                }
                self.ins("call $wrap");
            }
            P::AtomPayload => {
                self.get(a[0]);
                self.ins("call $payload");
            }
            P::AtomIs(sym) => {
                self.get(a[0]);
                self.ins("call $is_atom");
                self.get(a[0]);
                self.ins("call $atom_tag");
                self.word((u64::from(sym.0) << 4) | 3);
                self.ins("i64.eq i32.and call $bool");
            }
            P::IsAnyAtom => {
                self.get(a[0]);
                self.ins("call $is_atom call $bool");
            }
            P::AtomTag => {
                self.get(a[0]);
                self.ins("call $atom_tag");
            }
            P::Eq | P::Ne => {
                self.gets(a);
                let is_f32_vec =
                    |&v: &ValueId| matches!(self.ty(v),ZirType::Array(t) if **t==ZirType::F32);
                self.ins(if a.iter().all(is_f32_vec) {
                    "call $eq_f32vec"
                } else {
                    "call $eq"
                });
                if p == P::Ne {
                    self.ins("i32.eqz");
                }
                self.ins("call $bool");
            }
            P::CastToF64 | P::CastToF32 => {
                self.get(a[0]);
                self.ins(if p == P::CastToF64 {
                    "call $as64 call $f64"
                } else {
                    "call $as32 call $f32"
                });
            }
            P::CastToInt => {
                self.get(a[0]);
                if matches!(self.ty(a[0]), ZirType::F64 | ZirType::F32) {
                    self.ins("call $cast_int");
                } else if !matches!(self.ty(a[0]), ZirType::Int) {
                    return Err(Error::Unsupported(id, NodeKind::Prim(p)));
                }
            }
            P::And | P::Or | P::Xor | P::Not => {
                for &v in a {
                    self.get(v);
                    self.ins("call $truth");
                }
                self.ins(match p {
                    P::And => "i32.and",
                    P::Or => "i32.or",
                    P::Xor => "i32.xor",
                    _ => "i32.eqz",
                });
                self.ins("call $bool");
            }
            _ => return self.str_ops(id, p, a, out),
        }
        Ok(())
    }
    fn str_ops(&mut self, id: NodeId, p: P, a: &[ValueId], out: ValueId) -> Result {
        match p {
            P::StrFromCodepoint => {
                self.get(a[0]);
                self.ins("call $integer call $str_from_cp");
            }
            P::StrLen => {
                self.get(a[0]);
                self.ins("call $str_len");
            }
            P::StrSlice => {
                self.get(a[0]);
                self.get(a[1]);
                self.ins("call $integer");
                self.get(a[2]);
                self.ins("call $integer call $str_slice");
            }
            P::StrCharAt => {
                self.get(a[0]);
                self.get(a[1]);
                self.ins("call $integer call $str_char_at");
            }
            P::StrBytes => {
                self.get(a[0]);
                self.ins("i64.const 6 call $str_retag");
            }
            P::StrFromBytes => {
                self.get(a[0]);
                self.ins("call $str_from_bytes");
            }
            P::StrTrim => {
                self.get(a[0]);
                self.ins("call $str_trim");
            }
            P::StrSplit => {
                self.gets(a);
                self.ins("call $str_split");
            }
            P::StrJoin => {
                self.gets(a);
                self.ins("call $str_join");
            }
            P::StrLower => {
                self.get(a[0]);
                self.ins("call $str_lower");
            }
            P::StrUpper => {
                self.get(a[0]);
                self.ins("call $str_upper");
            }
            P::StrCodepoints => {
                self.get(a[0]);
                self.ins("call $str_codepoints");
            }
            P::CastToStr => {
                self.get(a[0]);
                self.ins("call $cast_to_str");
            }
            _ => return self.coll_ops(id, p, a, out),
        }
        Ok(())
    }
    fn coll_ops(&mut self, id: NodeId, p: P, a: &[ValueId], out: ValueId) -> Result {
        match p {
            P::MapMake => {
                self.ins("i32.const 0 i32.const 8 i64.const 13 call $seq");
                for pair in a.as_chunks::<2>().0 {
                    self.get(pair[0]);
                    self.get(pair[1]);
                    self.ins("call $map_set");
                }
            }
            P::MapGet => {
                self.gets(a);
                self.ins("call $map_get");
            }
            P::MapSet => {
                self.gets(a);
                self.ins("call $map_set");
            }
            P::MapRemove => {
                self.gets(a);
                self.ins("call $map_remove");
            }
            P::MapLen => {
                self.get(a[0]);
                self.ins("call $len i32.const 1 i32.shr_u i64.extend_i32_u call $int");
            }
            P::MapContains => {
                self.gets(a);
                self.ins("call $map_find i32.const -1 i32.ne call $bool");
            }
            P::MapKeys => {
                self.get(a[0]);
                self.ins("i32.const 0 call $map_proj");
            }
            P::MapValues => {
                self.get(a[0]);
                self.ins("i32.const 1 call $map_proj");
            }
            P::SetMake => {
                self.ins("i32.const 0 i32.const 8 i64.const 14 call $seq");
                for &v in a {
                    self.get(v);
                    self.ins("call $set_insert");
                }
            }
            P::SetInsert => {
                self.gets(a);
                self.ins("call $set_insert");
            }
            P::SetRemove => {
                self.gets(a);
                self.ins("call $set_remove");
            }
            P::SetContains => {
                self.gets(a);
                self.ins("call $set_find i32.const -1 i32.ne call $bool");
            }
            P::SetLen => {
                self.get(a[0]);
                self.ins("call $len i64.extend_i32_u call $int");
            }
            P::ArrayPop => {
                self.get(a[0]);
                self.ins("call $array_pop");
            }
            _ => return self.range_ops(id, p, a, out),
        }
        Ok(())
    }
    fn ty(&self, v: ValueId) -> &ZirType {
        &self.zir.edge_facts[v.0 as usize].ty
    }
    fn record(&mut self, a: &[ValueId], out: ValueId) -> Result {
        let mut fields = std::collections::BTreeMap::new();
        let (pairs, tail) = a.as_chunks::<2>();
        for pair in pairs {
            let key = self
                .producer(pair[0])
                .and_then(|n| match self.zir.nodes.as_slice()[n.0 as usize].kind {
                    NodeKind::Const(c) => match &self.zir.consts.as_slice()[c.0 as usize] {
                        ConstVal::Atom(sym) => Some(*sym),
                        _ => None,
                    },
                    _ => None,
                })
                .ok_or(Error::Invalid("record field must be a constant atom"))?;
            fields.insert(key, [pair[0], pair[1]]);
        }
        if !tail.is_empty() {
            return Err(Error::Invalid("unpaired record key"));
        }
        let values: Vec<_> = fields.into_values().flatten().collect();
        self.sequence(P::RecordMake, &values, out);
        Ok(())
    }
    fn sequence(&mut self, p: P, a: &[ValueId], out: ValueId) {
        let (stride, tag) = match p {
            P::BytesMake => (1, 6),
            P::ArrayMake => (8, 7),
            P::RecordMake => (8, 9),
            _ => (8, 8),
        };
        let _ = writeln!(
            self.code,
            "i32.const {} i32.const {stride} i64.const {tag} call $seq local.set ${out}",
            a.len()
        );
        for (i, &v) in a.iter().enumerate() {
            self.get(out);
            self.ins("call $data");
            self.get(v);
            if stride == 1 {
                self.ins("call $integer");
                let _ = writeln!(self.code, "i64.store8 offset={i}");
            } else {
                let _ = writeln!(self.code, "i64.store offset={}", i * 8);
            }
        }
        self.get(out);
    }
    fn producer(&self, v: ValueId) -> Option<NodeId> {
        match self.zir.values.as_slice()[v.0 as usize].origin {
            ValueOrigin::NodeOutput { node, .. } => Some(node),
            _ => None,
        }
    }
    // Fuse a dynamic gather from a static signed-byte table into one swizzle.
    fn lookup_table(&mut self, a: &[ValueId]) -> bool {
        let Some(node) = self.producer(a[0]) else {
            return false;
        };
        if self.zir.nodes.as_slice()[node.0 as usize].kind != NodeKind::Prim(P::ArrayMake) {
            return false;
        }
        let Some(vals) = self.zir.node_inputs(node) else {
            return false;
        };
        if vals.len() > 16 || vals.is_empty() {
            return false;
        }
        let mut lanes = [0i8; 16];
        for (lane, &v) in lanes.iter_mut().zip(vals) {
            let Some(NodeKind::Const(c)) = self
                .producer(v)
                .map(|n| self.zir.nodes.as_slice()[n.0 as usize].kind)
            else {
                return false;
            };
            let ConstVal::Int(i) = &self.zir.consts.as_slice()[c.0 as usize] else {
                return false;
            };
            let Some(n) = i.to_i64().and_then(|n| i8::try_from(n).ok()) else {
                return false;
            };
            *lane = n;
        }
        self.get(a[1]);
        self.ins("call $integer");
        self.word(vals.len() as u64);
        self.ins("i64.lt_u if (result i64)");
        self.code.push_str("v128.const i8x16");
        for n in lanes {
            let _ = write!(self.code, " {n}");
        }
        self.code.push('\n');
        self.get(a[1]);
        self.ins(concat!(
            "call $integer i32.wrap_i64 i8x16.splat i8x16.swizzle ",
            "i8x16.extract_lane_s 0 i64.extend_i32_s call $int else global.get $bounds end"
        ));
        true
    }
    pub(super) fn numeric(&mut self, id: NodeId, p: P, a: &[ValueId], out: ValueId) -> Result {
        let err = Error::Unsupported(id, NodeKind::Prim(p));
        let Some(&first) = a.first() else {
            return Err(err);
        };
        if p == P::Add
            && [out]
                .into_iter()
                .chain(a.iter().copied())
                .any(|v| matches!(self.ty(v), ZirType::Str))
        {
            self.gets(a);
            self.ins("i32.const 1 call $concat");
            return Ok(());
        }
        if matches!(self.ty(out), ZirType::Rat) {
            return Err(err);
        }
        let float = [out, first]
            .into_iter()
            .chain(a.iter().copied())
            .fold(None, |acc, v| match (acc, self.ty(v)) {
                (Some("f64"), _) | (_, ZirType::F64) => Some("f64"),
                (_, ZirType::F32) => Some("f32"),
                _ => acc,
            });
        if let Some(ty) = float {
            return self.float(p, a, ty, err);
        }
        if p == P::Add
            && a.len() == 2
            && !matches!(self.ty(out), ZirType::Int)
            && !a.iter().all(|&v| matches!(self.ty(v), ZirType::Int))
        {
            self.gets(a);
            self.ins("call $add_dyn");
            return Ok(());
        }
        let op = match p {
            P::Add => "call $add call $int",
            P::Sub => "call $sub call $int",
            P::Mul => "call $mul call $int",
            P::Div => "i32.const 0 call $divmod",
            P::Mod => "i32.const 1 call $divmod",
            P::Pow => "call $pow",
            P::Lt => "i64.lt_s call $bool",
            P::Le => "i64.le_s call $bool",
            P::Gt => "i64.gt_s call $bool",
            P::Ge => "i64.ge_s call $bool",
            P::BitAnd => "i64.and call $int",
            P::BitOr => "i64.or call $int",
            P::BitXor => "i64.xor call $int",
            P::Shl => "i32.const 0 call $shift",
            P::Shr => "i32.const 1 call $shift",
            P::Neg => "i64.const -1 call $mul call $int",
            P::BitNot => "i64.const -1 i64.xor call $int",
            P::Abs => "call $abs",
            _ => return Err(err),
        };
        for &v in a {
            self.get(v);
            self.ins("call $integer");
        }
        self.ins(op);
        Ok(())
    }
    fn float(&mut self, p: P, a: &[ValueId], ty: &str, err: Error) -> Result {
        let op = match p {
            P::Add => "add",
            P::Sub => "sub",
            P::Mul => "mul",
            P::Div => "div",
            P::Neg => "neg",
            P::Abs => "abs",
            P::Lt => "lt",
            P::Le => "le",
            P::Gt => "gt",
            P::Ge => "ge",
            _ => return Err(err),
        };
        for &v in a {
            self.get(v);
            self.ins(if ty == "f64" {
                "call $as64"
            } else {
                "call $as32"
            });
        }
        let ret = if matches!(p, P::Lt | P::Le | P::Gt | P::Ge) {
            "bool"
        } else {
            ty
        };
        let _ = writeln!(self.code, "{ty}.{op} call ${ret}");
        Ok(())
    }
}
