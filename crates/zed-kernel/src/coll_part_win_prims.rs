//! Pattern collection (`.collect` / `.whereMap`), complement-narrowed `.partition`,
//! `.partitionMap`, prefix/suffix (`takeWhile`/`dropWhile`/`span`/`splitWhen`),
//! `isSorted`/`isSortedBy`, `distinct`/`dedup`, and `frequencies`/`countsBy`
//! for the reference kernel (`design/03-03 §3.4.1`, Wave Q3).

use std::cmp::Ordering;
use std::collections::BTreeMap;

use zed_intern::SymId;
use zed_num::Int;

use crate::error::KernelError;
use crate::eval::{EvalBreak, EvalOutcome, EvalSession};
use crate::term::Prim;
use crate::value::{IntRange, Value};

pub(crate) const WHERE_MAP_1: i64 = 1;
pub(crate) const WHERE_MAP_2: i64 = 2;
pub(crate) const PARTITION_1: i64 = 3;
pub(crate) const PARTITION_2: i64 = 4;
pub(crate) const PARTITION_MAP_1: i64 = 5;
pub(crate) const PARTITION_MAP_2: i64 = 6;
pub(crate) const TAKE_WHILE_1: i64 = 7;
pub(crate) const TAKE_WHILE_2: i64 = 8;
pub(crate) const DROP_WHILE_1: i64 = 9;
pub(crate) const DROP_WHILE_2: i64 = 10;
pub(crate) const SPAN_1: i64 = 11;
pub(crate) const SPAN_2: i64 = 12;
pub(crate) const SPLIT_WHEN_1: i64 = 13;
pub(crate) const SPLIT_WHEN_2: i64 = 14;
pub(crate) const SPLIT_BY_ELEM: i64 = 15;
pub(crate) const SPLIT_BY_SUBSEQ: i64 = 16;
pub(crate) const STARTS_WITH: i64 = 17;
pub(crate) const ENDS_WITH: i64 = 18;
pub(crate) const CONTAINS_SUBSEQ: i64 = 19;
pub(crate) const INDEX_OF_SUBSEQ: i64 = 20;
pub(crate) const IS_SORTED: i64 = 21;
pub(crate) const IS_SORTED_BY_1: i64 = 22;
pub(crate) const IS_SORTED_BY_2: i64 = 23;
pub(crate) const WINDOWS: i64 = 24;
pub(crate) const CHUNKS: i64 = 25;
pub(crate) const CHUNKS_EXACT: i64 = 26;
pub(crate) const PAIRS: i64 = 27;
pub(crate) const DISTINCT: i64 = 28;
pub(crate) const DISTINCT_BY_1: i64 = 29;
pub(crate) const DISTINCT_BY_2: i64 = 30;
pub(crate) const DEDUP: i64 = 31;
pub(crate) const DEDUP_BY: i64 = 32;
pub(crate) const FREQUENCIES: i64 = 33;
pub(crate) const COUNTS_BY_1: i64 = 34;
pub(crate) const COUNTS_BY_2: i64 = 35;

#[derive(Clone, Copy, PartialEq, Eq)]
pub(crate) enum CollKind {
    Array,
    Map,
    Set,
    Bytes,
}

impl EvalSession<'_, '_> {
    /// Evaluates [`Prim::CollPartWin`] (`[mode, recv, args...]`).
    pub(crate) fn eval_coll_part_win(
        &mut self,
        args: Vec<Value>,
    ) -> Result<EvalOutcome, EvalBreak> {
        let prim = Prim::CollPartWin;
        let mut it = args.into_iter();
        let (Some(mode_v), Some(recv)) = (it.next(), it.next()) else {
            return Err(KernelError::TypeMismatch { prim }.into());
        };
        let Value::Int(ref m_int) = mode_v else {
            return Err(KernelError::TypeMismatch { prim }.into());
        };
        let mode = m_int.to_i64().unwrap_or(0);
        if recv.is_atom() {
            return Ok(EvalOutcome::Value(recv));
        }
        let rest: Vec<Value> = it.collect();
        match mode {
            WHERE_MAP_1 | WHERE_MAP_2 => {
                let mut r = rest.into_iter();
                let f = r.next().ok_or(KernelError::TypeMismatch { prim })?;
                let skip = r.next().ok_or(KernelError::TypeMismatch { prim })?;
                self.eval_cpw_where_map(mode == WHERE_MAP_2, recv, f, skip)
            }
            PARTITION_1 | PARTITION_2 => {
                let p = rest
                    .into_iter()
                    .next()
                    .ok_or(KernelError::TypeMismatch { prim })?;
                self.eval_cpw_partition(mode == PARTITION_2, recv, p)
            }
            PARTITION_MAP_1 | PARTITION_MAP_2 => {
                let mut r = rest.into_iter();
                let f = r.next().ok_or(KernelError::TypeMismatch { prim })?;
                self.eval_cpw_partition_map(mode == PARTITION_MAP_2, recv, f, r.collect())
            }
            TAKE_WHILE_1 | TAKE_WHILE_2 | DROP_WHILE_1 | DROP_WHILE_2 | SPAN_1 | SPAN_2 => {
                let p = rest
                    .into_iter()
                    .next()
                    .ok_or(KernelError::TypeMismatch { prim })?;
                self.eval_cpw_while_span(mode, recv, p)
            }
            SPLIT_WHEN_1 | SPLIT_WHEN_2 => {
                let p = rest
                    .into_iter()
                    .next()
                    .ok_or(KernelError::TypeMismatch { prim })?;
                self.eval_cpw_split_when(mode == SPLIT_WHEN_2, recv, p)
            }
            SPLIT_BY_ELEM | SPLIT_BY_SUBSEQ => {
                let sep = rest
                    .into_iter()
                    .next()
                    .ok_or(KernelError::TypeMismatch { prim })?;
                self.eval_cpw_split_by(mode == SPLIT_BY_SUBSEQ, recv, sep)
            }
            STARTS_WITH | ENDS_WITH | CONTAINS_SUBSEQ | INDEX_OF_SUBSEQ => {
                let sub = rest
                    .into_iter()
                    .next()
                    .ok_or(KernelError::TypeMismatch { prim })?;
                self.eval_cpw_subseq(mode, recv, sub)
            }
            IS_SORTED | IS_SORTED_BY_1 | IS_SORTED_BY_2 => {
                self.eval_cpw_is_sorted(mode, recv, rest.into_iter().next())
            }
            WINDOWS | CHUNKS | CHUNKS_EXACT | PAIRS => {
                self.eval_cpw_windows_chunks(mode, recv, rest.into_iter().next())
            }
            DISTINCT | DISTINCT_BY_1 | DISTINCT_BY_2 => {
                self.eval_cpw_distinct(mode, recv, rest.into_iter().next())
            }
            DEDUP | DEDUP_BY => self.eval_cpw_dedup(mode, recv, rest.into_iter().next()),
            FREQUENCIES | COUNTS_BY_1 | COUNTS_BY_2 => {
                self.eval_cpw_counts(mode, recv, rest.into_iter().next())
            }
            _ => Err(KernelError::TypeMismatch { prim }.into()),
        }
    }

    pub(crate) fn detect_coll_kind(&self, val: &Value) -> CollKind {
        match val {
            Value::Bytes(_) => CollKind::Bytes,
            Value::Lazy(fid) if self.families.pbytes_root(*fid).is_some() => CollKind::Bytes,
            Value::Family(m) => {
                if !m.is_empty() && m.values().all(|v| matches!(v, Value::Unit)) {
                    CollKind::Set
                } else {
                    CollKind::Map
                }
            }
            Value::Lazy(fid)
                if matches!(
                    self.families.get(*fid),
                    Some(crate::family::LazyFamilyNode::PMap { .. })
                ) =>
            {
                let root = match self.families.get(*fid) {
                    Some(crate::family::LazyFamilyNode::PMap { root }) => *root,
                    _ => 0,
                };
                let entries = self.families.pmaps.to_entries(root);
                if !entries.is_empty() && entries.iter().all(|(_, v)| matches!(v, Value::Unit)) {
                    CollKind::Set
                } else {
                    CollKind::Map
                }
            }
            _ => CollKind::Array,
        }
    }

    pub(crate) fn rebuild_coll(&mut self, kind: CollKind, kvs: Vec<(Value, Value)>) -> Value {
        match kind {
            CollKind::Map => {
                let mut m = BTreeMap::new();
                for (k, v) in kvs {
                    m.insert(k, v);
                }
                Value::Family(m)
            }
            CollKind::Set => {
                let mut m = BTreeMap::new();
                for (_, v) in kvs {
                    m.insert(v, Value::Unit);
                }
                Value::Family(m)
            }
            CollKind::Bytes => {
                let bs: Vec<u8> = kvs
                    .into_iter()
                    .filter_map(|(_, v)| match v {
                        Value::Int(ref n) => u8::try_from(n.to_i64().unwrap_or(-1)).ok(),
                        _ => None,
                    })
                    .collect();
                Value::Bytes(bs)
            }
            CollKind::Array => self.make_pvec(kvs.into_iter().map(|(_, v)| v).collect()),
        }
    }

    pub(crate) fn extract_cpw_kv(
        &mut self,
        kind: CollKind,
        op: &'static str,
        recv: Value,
    ) -> Result<Vec<(Value, Value)>, EvalBreak> {
        if let Some(bs) = self.extract_bytes_vec(&recv) {
            return Ok(bs
                .into_iter()
                .enumerate()
                .map(|(i, b)| {
                    (
                        Value::Int(Int::from(i64::try_from(i).unwrap_or(i64::MAX))),
                        Value::Int(Int::from(i64::from(b))),
                    )
                })
                .collect());
        }
        let kvs = self.extract_ordered_kv(Prim::CollPartWin, op, recv)?;
        if kind == CollKind::Set {
            Ok(kvs.into_iter().map(|(k, _)| (k.clone(), k)).collect())
        } else {
            Ok(kvs)
        }
    }

    pub(crate) fn call_cb(
        &mut self,
        f: &Value,
        two_arg: bool,
        k: &Value,
        v: &Value,
    ) -> Result<EvalOutcome, EvalBreak> {
        let args = if two_arg {
            vec![k.clone(), v.clone()]
        } else {
            vec![v.clone()]
        };
        Ok(self.apply_value_call(f.clone(), args)?)
    }

    fn eval_cpw_where_map(
        &mut self,
        two_arg: bool,
        recv: Value,
        f: Value,
        skip: Value,
    ) -> Result<EvalOutcome, EvalBreak> {
        let kind = self.detect_coll_kind(&recv);
        let out_kind = if kind == CollKind::Bytes {
            CollKind::Array
        } else {
            kind
        };
        let entries = self.extract_cpw_kv(kind, "whereMap", recv)?;
        let mut kept: Vec<(Value, Value)> = Vec::new();
        for (k, v) in entries {
            let res = match self.call_cb(&f, two_arg, &k, &v)? {
                EvalOutcome::Value(val) => val,
                dep @ EvalOutcome::UndefinedDep { .. } => return Ok(dep),
            };
            if self.cmp_keys(&res, &skip) != Ordering::Equal {
                kept.push((k, res));
            }
        }
        Ok(EvalOutcome::Value(self.rebuild_coll(out_kind, kept)))
    }

    fn eval_cpw_partition(
        &mut self,
        two_arg: bool,
        recv: Value,
        p: Value,
    ) -> Result<EvalOutcome, EvalBreak> {
        let kind = self.detect_coll_kind(&recv);
        let entries = self.extract_cpw_kv(kind, "partition", recv)?;
        let mut yes: Vec<(Value, Value)> = Vec::new();
        let mut no: Vec<(Value, Value)> = Vec::new();
        for (k, v) in entries {
            let res = match self.call_cb(&p, two_arg, &k, &v)? {
                EvalOutcome::Value(val) => val,
                dep @ EvalOutcome::UndefinedDep { .. } => return Ok(dep),
            };
            if res.is_atom() {
                return Ok(EvalOutcome::Value(res));
            }
            let Value::Bool(b) = res else {
                return Err(KernelError::TypeMismatch {
                    prim: Prim::CollPartWin,
                }
                .into());
            };
            if b {
                yes.push((k, v));
            } else {
                no.push((k, v));
            }
        }
        let a = self.rebuild_coll(kind, yes);
        let b = self.rebuild_coll(kind, no);
        Ok(EvalOutcome::Value(Value::Tuple(vec![a, b])))
    }

    fn eval_cpw_partition_map(
        &mut self,
        two_arg: bool,
        recv: Value,
        f: Value,
        spec: Vec<Value>,
    ) -> Result<EvalOutcome, EvalBreak> {
        let prim = Prim::CollPartWin;
        let kind = self.detect_coll_kind(&recv);
        let out_kind = if kind == CollKind::Bytes {
            CollKind::Array
        } else {
            kind
        };
        let mut tag_specs: Vec<(SymId, SymId)> = Vec::new();
        let mut i = 0usize;
        while i + 1 < spec.len() {
            let (Value::Atom { name: tag_sym, .. }, Value::Int(fk)) = (&spec[i], &spec[i + 1])
            else {
                return Err(KernelError::TypeMismatch { prim }.into());
            };
            let field_sym = SymId(u32::try_from(fk.to_i64().unwrap_or(0)).unwrap_or(0));
            tag_specs.push((*tag_sym, field_sym));
            i += 2;
        }
        let mut buckets: Vec<Vec<(Value, Value)>> = vec![Vec::new(); tag_specs.len()];
        let entries = self.extract_cpw_kv(kind, "partitionMap", recv)?;
        for (k, v) in entries {
            let res = match self.call_cb(&f, two_arg, &k, &v)? {
                EvalOutcome::Value(val) => val,
                dep @ EvalOutcome::UndefinedDep { .. } => return Ok(dep),
            };
            let Value::Atom { name, ref payload } = res else {
                return Err(KernelError::TypeMismatch { prim }.into());
            };
            if let Some(pos) = tag_specs.iter().position(|(t, _)| *t == name) {
                let item = match payload.len() {
                    0 => Value::atom(name),
                    1 => payload[0].clone(),
                    _ => Value::Tuple(payload.clone()),
                };
                buckets[pos].push((k, item));
            }
        }
        let mut rec = BTreeMap::new();
        for ((_, field_sym), items) in tag_specs.into_iter().zip(buckets) {
            rec.insert(field_sym, self.rebuild_coll(out_kind, items));
        }
        Ok(EvalOutcome::Value(Value::Record(rec)))
    }

    fn eval_cpw_while_span(
        &mut self,
        mode: i64,
        recv: Value,
        p: Value,
    ) -> Result<EvalOutcome, EvalBreak> {
        let two_arg = matches!(mode, TAKE_WHILE_2 | DROP_WHILE_2 | SPAN_2);
        if let Value::Range(ref rng) = recv
            && rng.is_unbounded()
        {
            return self.eval_open_range_while_span(mode, two_arg, rng.start.clone(), p);
        }
        let is_bytes = self.extract_bytes_vec(&recv).is_some();
        let entries = self.extract_cpw_kv(self.detect_coll_kind(&recv), "takeWhile", recv)?;
        let mut split_at = entries.len();
        for (idx, (k, v)) in entries.iter().enumerate() {
            let res = match self.call_cb(&p, two_arg, k, v)? {
                EvalOutcome::Value(val) => val,
                dep @ EvalOutcome::UndefinedDep { .. } => return Ok(dep),
            };
            if res.is_atom() {
                return Ok(EvalOutcome::Value(res));
            }
            let Value::Bool(b) = res else {
                return Err(KernelError::TypeMismatch {
                    prim: Prim::CollPartWin,
                }
                .into());
            };
            if !b {
                split_at = idx;
                break;
            }
        }
        let kind = if is_bytes {
            CollKind::Bytes
        } else {
            CollKind::Array
        };
        let (pref, suff) = entries.split_at(split_at);
        let out = match mode {
            TAKE_WHILE_1 | TAKE_WHILE_2 => self.rebuild_coll(kind, pref.to_vec()),
            DROP_WHILE_1 | DROP_WHILE_2 => self.rebuild_coll(kind, suff.to_vec()),
            _ => Value::Tuple(vec![
                self.rebuild_coll(kind, pref.to_vec()),
                self.rebuild_coll(kind, suff.to_vec()),
            ]),
        };
        Ok(EvalOutcome::Value(out))
    }

    fn eval_open_range_while_span(
        &mut self,
        mode: i64,
        two_arg: bool,
        start: Int,
        p: Value,
    ) -> Result<EvalOutcome, EvalBreak> {
        let mut taken: Vec<Value> = Vec::new();
        let mut cur = start;
        let mut idx = Int::zero();
        loop {
            let v = Value::Int(cur.clone());
            let k = Value::Int(idx.clone());
            let res = match self.call_cb(&p, two_arg, &k, &v)? {
                EvalOutcome::Value(val) => val,
                dep @ EvalOutcome::UndefinedDep { .. } => return Ok(dep),
            };
            if res.is_atom() {
                return Ok(EvalOutcome::Value(res));
            }
            let Value::Bool(b) = res else {
                return Err(KernelError::TypeMismatch {
                    prim: Prim::CollPartWin,
                }
                .into());
            };
            if !b {
                break;
            }
            if !matches!(mode, DROP_WHILE_1 | DROP_WHILE_2) {
                taken.push(v);
            }
            cur = cur.add(&Int::one());
            idx = idx.add(&Int::one());
        }
        let rem = Value::Range(IntRange::open(cur));
        let out = match mode {
            TAKE_WHILE_1 | TAKE_WHILE_2 => self.make_pvec(taken),
            DROP_WHILE_1 | DROP_WHILE_2 => rem,
            _ => Value::Tuple(vec![self.make_pvec(taken), rem]),
        };
        Ok(EvalOutcome::Value(out))
    }

    fn eval_cpw_split_when(
        &mut self,
        two_arg: bool,
        recv: Value,
        p: Value,
    ) -> Result<EvalOutcome, EvalBreak> {
        let is_bytes = self.extract_bytes_vec(&recv).is_some();
        let kind = if is_bytes {
            CollKind::Bytes
        } else {
            CollKind::Array
        };
        let entries = self.extract_cpw_kv(kind, "splitWhen", recv)?;
        let mut parts: Vec<Value> = Vec::new();
        let mut cur: Vec<(Value, Value)> = Vec::new();
        for (k, v) in entries {
            let res = match self.call_cb(&p, two_arg, &k, &v)? {
                EvalOutcome::Value(val) => val,
                dep @ EvalOutcome::UndefinedDep { .. } => return Ok(dep),
            };
            if res.is_atom() {
                return Ok(EvalOutcome::Value(res));
            }
            let Value::Bool(b) = res else {
                return Err(KernelError::TypeMismatch {
                    prim: Prim::CollPartWin,
                }
                .into());
            };
            if b {
                parts.push(self.rebuild_coll(kind, std::mem::take(&mut cur)));
            } else {
                cur.push((k, v));
            }
        }
        parts.push(self.rebuild_coll(kind, cur));
        Ok(EvalOutcome::Value(self.make_pvec(parts)))
    }
}
