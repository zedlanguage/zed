//! Collection primitive evaluation (`Array*`, `Map*`, `Set*`, `Bytes*`,
//! `RangeSlice`) for the reference kernel.

use std::collections::BTreeMap;

use crate::coll_seq_prims::{
    eval_array_prim, eval_bytes_prim, eval_range_contains, eval_range_get, eval_range_slice,
};
use crate::error::{BuiltinAtoms, KernelError};
use crate::eval::{EvalBreak, EvalOutcome, EvalSession, break_to_outcome};
use crate::family::LazyFamilyNode;
use crate::term::Prim;
use crate::value::{Value, merge_failure_atoms};
use crate::value_ord::{canonical_sorted_entries, map_has_symbol_key};

impl EvalSession<'_, '_> {
    /// Evaluates collection primitives on already-evaluated operand values.
    pub(crate) fn eval_coll_prim(
        &mut self,
        prim: Prim,
        args: Vec<Value>,
    ) -> Result<EvalOutcome, KernelError> {
        break_to_outcome(self.eval_coll_prim_inner(prim, args))
    }

    fn eval_coll_prim_inner(
        &mut self,
        prim: Prim,
        args: Vec<Value>,
    ) -> Result<EvalOutcome, EvalBreak> {
        let pure_res = match prim {
            Prim::MapMake => {
                return self
                    .eval_coll_make(true, prim, args)
                    .map(EvalOutcome::Value);
            }
            Prim::SetMake => {
                return self
                    .eval_coll_make(false, prim, args)
                    .map(EvalOutcome::Value);
            }
            Prim::MapInverse | Prim::MapImage | Prim::Classes(_) | Prim::ArrayToFamily => {
                return self.eval_remap_prim(prim, args).map(EvalOutcome::Value);
            }
            Prim::KeypathShow
            | Prim::KeypathOrigin
            | Prim::KeypathOriginShow
            | Prim::KeypathShard
            | Prim::KeypathEntries => {
                return self.eval_keypath_prim(prim, args).map(EvalOutcome::Value);
            }
            Prim::ArrayLen
            | Prim::ArrayPush
            | Prim::ArrayPop
            | Prim::ArraySet
            | Prim::ArraySlice
            | Prim::ArrayConcat => eval_array_prim(&mut self.families, prim, args, self.atoms),
            Prim::BytesMake
            | Prim::BytesLen
            | Prim::BytesGet
            | Prim::BytesSlice
            | Prim::BytesConcat => eval_bytes_prim(&mut self.families, prim, args, self.atoms),
            Prim::CodecApply => self.eval_codec_apply_prim(args)?,
            Prim::DbspApply => self.eval_dbsp_apply_prim(args)?,
            Prim::RtCompile => self.eval_rt_compile_prim(args),
            Prim::GrammarParse | Prim::GrammarSerialize | Prim::GrammarParseRecover => {
                return self.eval_grammar_prim(prim, args).map(EvalOutcome::Value);
            }
            Prim::StoreOp => {
                return self.eval_store_prim(args).map(EvalOutcome::Value);
            }
            Prim::RangeGet => eval_range_get(args, self.atoms),
            Prim::RangeContains => eval_range_contains(args, self.atoms),
            Prim::RangeSlice => eval_range_slice(args, self.atoms),
            Prim::IntervalSetMake => {
                crate::interval_set::eval_interval_set_make(&self.families, args, self.atoms)
            }
            Prim::IntervalSetCount => crate::interval_set::eval_interval_set_count(args),
            Prim::TestIntervalSet => {
                crate::type_test::eval_test_or_interval_set(&self.families, args)
            }
            Prim::StrFromCodepoint
            | Prim::StrCharAt
            | Prim::StrSlice
            | Prim::StrByteAt
            | Prim::StrByteLen
            | Prim::StrBytes
            | Prim::StrFromBytes => {
                crate::prim_str::eval_str_prim(&self.families, prim, args, self.atoms)
            }
            Prim::CastToInt
            | Prim::CastToF64
            | Prim::CastToF32
            | Prim::CastFloatFormat
            | Prim::CastToStr
            | Prim::CastF32ToStr => crate::prim_cast::eval_cast_prim(prim, args, self.atoms),
            Prim::StrCodepoints
            | Prim::StrSplit
            | Prim::StrLower
            | Prim::StrUpper
            | Prim::StrTrim => {
                crate::prim_str_ext::eval_str_ext_prim(&mut self.families, prim, args, self.atoms)
            }
            _ => return self.eval_map_set_prim(prim, args).map(EvalOutcome::Value),
        };
        pure_res.map(EvalOutcome::Value).map_err(EvalBreak::from)
    }

    fn eval_codec_apply_prim(
        &mut self,
        args: Vec<Value>,
    ) -> Result<Result<Value, KernelError>, EvalBreak> {
        let [op, param, v] = take_n::<3>(args, Prim::CodecApply)?;
        let eval = self.arena.codec_eval.ok_or(KernelError::TypeMismatch {
            prim: Prim::CodecApply,
        })?;
        let (Value::Int(op), Value::Int(param)) = (&op, &param) else {
            return Ok(Ok(Value::atom(self.atoms.invalid)));
        };
        Ok(match op.to_i64().zip(param.to_i64()) {
            Some((o, p)) => Ok(eval(o, p, self.materialize_value(v)?, self.atoms)),
            None => Ok(Value::atom(self.atoms.invalid)),
        })
    }

    fn eval_dbsp_apply_prim(
        &mut self,
        args: Vec<Value>,
    ) -> Result<Result<Value, KernelError>, EvalBreak> {
        let [op, a, b, c] = take_n::<4>(args, Prim::DbspApply)?;
        let eval = self.arena.dbsp_eval.ok_or(KernelError::TypeMismatch {
            prim: Prim::DbspApply,
        })?;
        for w in [&op, &a, &b, &c] {
            if w.is_atom() {
                return Ok(Ok(w.clone()));
            }
        }
        let Value::Int(op_i) = &op else {
            return Ok(Ok(Value::atom(self.atoms.invalid)));
        };
        Ok(match op_i.to_i64() {
            Some(code) => Ok(eval(
                code,
                self.materialize_value(a)?,
                self.materialize_value(b)?,
                self.materialize_value(c)?,
                self.atoms,
            )),
            None => Ok(Value::atom(self.atoms.invalid)),
        })
    }

    fn eval_rt_compile_prim(&self, args: Vec<Value>) -> Result<Value, KernelError> {
        let mut it = args.into_iter();
        let (Some(_fid), Some(work_v), Some(mem_v), Some(mut target_v)) =
            (it.next(), it.next(), it.next(), it.next())
        else {
            return Err(KernelError::TypeMismatch {
                prim: Prim::RtCompile,
            });
        };
        let invalid_lim = self
            .interner
            .and_then(|i| i.get("invalidLimit"))
            .unwrap_or(self.atoms.invalid);
        let (Value::Int(wl), Value::Int(ml)) = (&work_v, &mem_v) else {
            return Ok(Value::atom(invalid_lim));
        };
        if wl.to_i64().is_none_or(|v| v <= 0) || ml.to_i64().is_none_or(|v| v <= 0) {
            return Ok(Value::atom(invalid_lim));
        }
        let Value::Closure(clo) = &mut target_v else {
            return Ok(Value::atom(self.atoms.invalid));
        };
        let static_args: Vec<Value> = it.collect();
        if static_args.len() > clo.params.len() {
            return Ok(Value::atom(self.atoms.invalid));
        }
        let bound_params: Vec<_> = clo.params.drain(..static_args.len()).collect();
        for (param_sym, val) in bound_params.into_iter().zip(static_args) {
            clo.captures.insert(param_sym, val);
        }
        Ok(target_v)
    }

    fn eval_grammar_prim(&mut self, prim: Prim, args: Vec<Value>) -> Result<Value, EvalBreak> {
        let eval = self
            .arena
            .grammar_eval
            .ok_or(KernelError::TypeMismatch { prim })?;
        let op: u8 = match prim {
            Prim::GrammarParse => 0,
            Prim::GrammarSerialize => 1,
            _ => 2,
        };
        let mut it = args.into_iter();
        let (Some(blob_v), Some(rule_v)) = (it.next(), it.next()) else {
            return Ok(Value::atom(self.atoms.invalid));
        };
        let blob_val = self.materialize_value(blob_v)?;
        let Value::Bytes(blob) = &blob_val else {
            return Ok(Value::atom(self.atoms.invalid));
        };
        let Value::Int(rule_n) = &rule_v else {
            return Ok(Value::atom(self.atoms.invalid));
        };
        let Some(rule_idx) = rule_n.to_i64().and_then(|v| u32::try_from(v).ok()) else {
            return Ok(Value::atom(self.atoms.invalid));
        };
        let mut rest = Vec::new();
        for v in it {
            rest.push(self.materialize_value(v)?);
        }
        Ok((eval.0)(op, blob.as_slice(), rule_idx, rest, self.atoms))
    }

    fn eval_store_prim(&mut self, args: Vec<Value>) -> Result<Value, EvalBreak> {
        let eval = self.arena.store_eval.ok_or(KernelError::TypeMismatch {
            prim: Prim::StoreOp,
        })?;
        let mut it = args.into_iter();
        let (Some(op_v), Some(sym_v)) = (it.next(), it.next()) else {
            return Ok(Value::atom(self.atoms.invalid));
        };
        let Value::Int(op_n) = &op_v else {
            return Ok(Value::atom(self.atoms.invalid));
        };
        let Some(op) = op_n.to_i64().and_then(|v| u8::try_from(v).ok()) else {
            return Ok(Value::atom(self.atoms.invalid));
        };
        let sym_val = self.materialize_value(sym_v)?;
        let Value::Bytes(sym_blob) = &sym_val else {
            return Ok(Value::atom(self.atoms.invalid));
        };
        let mut rest = Vec::new();
        for v in it {
            rest.push(self.materialize_value(v)?);
        }
        Ok((eval.0)(
            &mut self.ext_store_state,
            op,
            sym_blob.as_slice(),
            rest,
            self.atoms,
            self.interner,
        ))
    }
    fn materialize_checked(
        &mut self,
        prim: Prim,
        op_name: &'static str,
        val: Value,
    ) -> Result<BTreeMap<Value, Value>, EvalBreak> {
        match val.into_family() {
            Ok(map) => Ok(map),
            Err(other) => {
                let Some(fid) = self.families.ensure_family_id(other) else {
                    return Err(KernelError::TypeMismatch { prim }.into());
                };
                if self.families.is_unbounded(fid) {
                    return Err(KernelError::UnboundedFamily(op_name).into());
                }
                self.materialize_family_id(fid)
            }
        }
    }

    fn ensure_pmap_root(
        &mut self,
        prim: Prim,
        op_name: &'static str,
        val: Value,
    ) -> Result<u32, EvalBreak> {
        if let Value::Lazy(fid) = val {
            if self.families.pvec_root(fid).is_some() || self.families.pbytes_root(fid).is_some() {
                return Err(KernelError::TypeMismatch { prim }.into());
            }
            if let Some(LazyFamilyNode::PMap { root }) = self.families.get(fid) {
                return Ok(*root);
            }
        }
        let map = self.materialize_checked(prim, op_name, val)?;
        Ok(self.families.pmaps.build_from_btree(&map))
    }

    fn eval_map_set_prim(&mut self, prim: Prim, args: Vec<Value>) -> Result<Value, EvalBreak> {
        match prim {
            Prim::MapGet => self.eval_prim_map_get(args),
            Prim::MapSet => {
                let [base, key, val] = take_n::<3>(args, prim)?;
                if base.is_atom() {
                    return Ok(base);
                }
                let key = self.normalize_key_if_lazy(key)?;
                let root = self.ensure_pmap_root(prim, "map.set", base)?;
                let next = self.families.pmaps.insert(root, key, val);
                Ok(Value::Lazy(self.families.alloc_pmap(next)))
            }
            Prim::MapRemove | Prim::SetRemove => {
                let [base, key] = take_n::<2>(args, prim)?;
                if base.is_atom() {
                    return Ok(base);
                }
                let key = self.normalize_key_if_lazy(key)?;
                let root = self.ensure_pmap_root(prim, "remove", base)?;
                let next = self.families.pmaps.remove(root, &key);
                Ok(Value::Lazy(self.families.alloc_pmap(next)))
            }
            Prim::MapKeys | Prim::MapValues => {
                let [base] = take_n::<1>(args, prim)?;
                if base.is_atom() {
                    return Ok(base);
                }
                let is_keys = prim == Prim::MapKeys;
                let map =
                    self.materialize_checked(prim, if is_keys { "keys" } else { "values" }, base)?;
                let elems = if let Some(interner) = self.interner
                    && map_has_symbol_key(&map)
                {
                    let sorted = canonical_sorted_entries(&map, interner);
                    sorted
                        .into_iter()
                        .map(|(k, v)| if is_keys { k } else { v })
                        .collect()
                } else if is_keys {
                    map.into_keys().collect()
                } else {
                    map.into_values().collect()
                };
                Ok(self.make_pvec(elems))
            }
            Prim::SetInsert => {
                let [base, elem] = take_n::<2>(args, prim)?;
                if base.is_atom() {
                    return Ok(base);
                }
                let key = self.normalize_key_if_lazy(elem.clone())?;
                let root = self.ensure_pmap_root(prim, "set.insert", base)?;
                let next = self.families.pmaps.insert(root, key, elem);
                Ok(Value::Lazy(self.families.alloc_pmap(next)))
            }
            _ => self.eval_set_binary(prim, args),
        }
    }

    fn eval_prim_map_get(&mut self, args: Vec<Value>) -> Result<Value, EvalBreak> {
        let [base, key] = take_n::<2>(args, Prim::MapGet)?;
        if base.is_atom() {
            return Ok(base);
        }
        let key = self.normalize_key_if_lazy(key)?;
        let nf_sym = self.atoms.not_found;
        let nf = || Value::atom(nf_sym);
        match base {
            Value::Family(ref map) => Ok(map.get(&key).cloned().unwrap_or_else(nf)),
            Value::Range(ref r) => {
                if r.is_unbounded() {
                    return Err(KernelError::UnboundedFamily("map.get").into());
                }
                Ok(match &key {
                    Value::Atom { .. } => key,
                    Value::Int(k) if r.contains_int(k) => Value::Int(k.clone()),
                    _ => nf(),
                })
            }
            Value::Lazy(fid) => {
                if self.families.pvec_root(fid).is_some()
                    || self.families.pbytes_root(fid).is_some()
                {
                    return Err(KernelError::TypeMismatch { prim: Prim::MapGet }.into());
                }
                if let Some(LazyFamilyNode::PMap { root }) = self.families.get(fid) {
                    return Ok(self
                        .families
                        .pmaps
                        .get(*root, &key)
                        .cloned()
                        .unwrap_or_else(nf));
                }
                if self.families.is_unbounded(fid) {
                    return Err(KernelError::UnboundedFamily("map.get").into());
                }
                if !self.family_contains_key(fid, &key)? {
                    return Ok(nf());
                }
                self.demand_lookup(fid, &key)
            }
            _ => Err(KernelError::TypeMismatch { prim: Prim::MapGet }.into()),
        }
    }

    fn eval_set_binary(&mut self, prim: Prim, args: Vec<Value>) -> Result<Value, EvalBreak> {
        let [lhs, rhs] = take_n::<2>(args, prim)?;
        let is_interval = |v: &Value| matches!(v, Value::IntervalSet(_) | Value::Range(_));
        if is_interval(&lhs) || is_interval(&rhs) {
            return crate::interval_set::eval_interval_set_binary(prim, lhs, rhs, self.atoms)
                .map_err(EvalBreak::Err);
        }
        if lhs.is_atom() || rhs.is_atom() {
            let pair = [
                (&lhs, self.families.is_family_value(&lhs)),
                (&rhs, self.families.is_family_value(&rhs)),
            ];
            return propagate_args(prim, &pair, self.atoms).map_err(EvalBreak::Err);
        }
        let op_name = match prim {
            Prim::SetUnion => "set.union",
            Prim::SetInter => "set.inter",
            _ => "set.diff",
        };
        let mut lm = self.materialize_checked(prim, op_name, lhs)?;
        let rm = self.materialize_checked(prim, op_name, rhs)?;
        if prim == Prim::SetUnion {
            lm.extend(rm);
        } else {
            retain_sorted_set(&mut lm, &rm, prim == Prim::SetInter);
        }
        Ok(Value::Family(lm))
    }

    fn eval_coll_make(
        &mut self,
        is_map: bool,
        prim: Prim,
        args: Vec<Value>,
    ) -> Result<Value, EvalBreak> {
        let mut map = BTreeMap::new();
        if is_map {
            if !args.len().is_multiple_of(2) {
                return Err(KernelError::TypeMismatch { prim }.into());
            }
            let mut it = args.into_iter();
            while let (Some(k), Some(v)) = (it.next(), it.next()) {
                let k = self.normalize_key_if_lazy(k)?;
                map.insert(k, v);
            }
        } else {
            for elem in args {
                let k = self.normalize_key_if_lazy(elem.clone())?;
                map.insert(k, elem);
            }
        }
        Ok(Value::Family(map))
    }
}

fn retain_sorted_set(
    lm: &mut BTreeMap<Value, Value>,
    rm: &BTreeMap<Value, Value>,
    keep_matches: bool,
) {
    use std::cmp::Ordering;
    let mut rit = rm.keys().peekable();
    lm.retain(|k, _| {
        let mut found = false;
        while let Some(&rk) = rit.peek() {
            match rk.cmp(k) {
                Ordering::Less => {
                    rit.next();
                }
                Ordering::Equal => {
                    rit.next();
                    found = true;
                    break;
                }
                Ordering::Greater => break,
            }
        }
        found == keep_matches
    });
}

pub(crate) fn propagate_args(
    prim: Prim,
    args: &[(&Value, bool)],
    atoms: BuiltinAtoms,
) -> Result<Value, KernelError> {
    let mut found = Vec::new();
    for &(val, valid) in args {
        if val.is_atom() {
            found.push(val.clone());
        } else if !valid {
            return Err(KernelError::TypeMismatch { prim });
        }
    }
    Ok(merge_failure_atoms(found, atoms))
}

pub(crate) fn take_n<const N: usize>(
    args: Vec<Value>,
    prim: Prim,
) -> Result<[Value; N], KernelError> {
    args.try_into()
        .map_err(|_| KernelError::TypeMismatch { prim })
}
