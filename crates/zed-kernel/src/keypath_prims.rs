//! Reference kernel evaluation for runtime keypath provenance and origin queries
//! (`Prim::{KeypathShow, KeypathOrigin, KeypathOriginShow, KeypathShard, KeypathEntries}`).

use std::fmt::Write as _;

use zed_hash::{Domain, Hasher};
use zed_intern::Interner;
use zed_num::Int;

use crate::coll_prims::take_n;
use crate::error::KernelError;
use crate::eval::{EvalBreak, EvalSession};
use crate::keypath_hash::{format_value_diag, value_digest_iter};
use crate::term::Prim;
use crate::value::Value;

const STEP_KEY: i64 = 0;
const STEP_RANK: i64 = 1;
const STEP_FIELD: i64 = 2;
const STEP_GEN: i64 = 3;
const STEP_SITE_RANK: i64 = 4;
const STEP_SEQ_KEY: i64 = 5;

impl EvalSession<'_, '_> {
    /// Evaluates `Prim::{KeypathShow, KeypathOrigin, KeypathOriginShow, KeypathShard, KeypathEntries}`.
    pub(crate) fn eval_keypath_prim(
        &mut self,
        prim: Prim,
        args: Vec<Value>,
    ) -> Result<Value, EvalBreak> {
        match prim {
            Prim::KeypathShow => self.eval_keypath_show(args),
            Prim::KeypathOrigin => self.eval_keypath_origin(args),
            Prim::KeypathOriginShow => self.eval_keypath_origin_show(args),
            Prim::KeypathShard => self.eval_keypath_shard(args),
            Prim::KeypathEntries => self.eval_keypath_entries(args),
            _ => Err(KernelError::TypeMismatch { prim }.into()),
        }
    }

    fn eval_keypath_show(&mut self, args: Vec<Value>) -> Result<Value, EvalBreak> {
        if args.is_empty() || !(args.len() - 1).is_multiple_of(2) {
            return Err(KernelError::ArityMismatch {
                expected: 1,
                got: args.len(),
            }
            .into());
        }
        let mut mat_pairs = Vec::with_capacity(args.len() - 1);
        for v in args.into_iter().skip(1) {
            mat_pairs.push(self.materialize_value(v)?);
        }
        let text = self.format_step_pairs(&mat_pairs, Prim::KeypathShow)?;
        Ok(Value::Str(text))
    }

    fn eval_keypath_origin(&mut self, args: Vec<Value>) -> Result<Value, EvalBreak> {
        if args.len() < 3 || !(args.len() - 3).is_multiple_of(2) {
            return Err(KernelError::ArityMismatch {
                expected: 3,
                got: args.len(),
            }
            .into());
        }
        let mut iter = args.into_iter();
        let val = iter.next().unwrap_or(Value::Unit);
        let mut anchor_v = iter.next().unwrap_or(Value::Unit);
        let mut kind_v = iter.next().unwrap_or(Value::Unit);
        let (Value::Str(anchor), Value::Str(kind_raw)) = (&mut anchor_v, &mut kind_v) else {
            return Err(KernelError::TypeMismatch {
                prim: Prim::KeypathOrigin,
            }
            .into());
        };
        let anchor = std::mem::take(anchor);
        let kind_raw = std::mem::take(kind_raw);
        let mut mat_pairs = Vec::with_capacity(iter.len());
        for v in iter {
            mat_pairs.push(self.materialize_value(v)?);
        }
        let kp_str = self.format_step_pairs(&mat_pairs, Prim::KeypathOrigin)?;
        let eff_kind = if val.is_atom() {
            "failure"
        } else {
            kind_raw.as_str()
        };
        let show_str = format!("{anchor}@{kp_str} ({eff_kind})");
        Ok(Value::Tuple(vec![Value::Str(show_str), Value::Str(kp_str)]))
    }

    fn eval_keypath_origin_show(&mut self, args: Vec<Value>) -> Result<Value, EvalBreak> {
        let [mut origin] = take_n::<1>(args, Prim::KeypathOriginShow)?;
        if origin.is_atom() {
            return Ok(origin);
        }
        match &mut origin {
            Value::Tuple(elems) if elems.len() >= 2 => Ok(elems.swap_remove(0)),
            _ => Err(KernelError::TypeMismatch {
                prim: Prim::KeypathOriginShow,
            }
            .into()),
        }
    }

    fn eval_keypath_shard(&mut self, args: Vec<Value>) -> Result<Value, EvalBreak> {
        let [kp_raw, prefix_v, shard_v] = take_n::<3>(args, Prim::KeypathShard)?;
        for v in [&kp_raw, &prefix_v, &shard_v] {
            if v.is_atom() {
                return Ok(v.clone());
            }
        }
        let (Value::Int(plen_i), Value::Int(sc_i)) = (&prefix_v, &shard_v) else {
            return Err(KernelError::TypeMismatch {
                prim: Prim::KeypathShard,
            }
            .into());
        };
        if sc_i.is_negative() || sc_i.is_zero() {
            return Ok(Value::Int(Int::zero()));
        }
        let plen = if plen_i.is_negative() {
            0
        } else {
            plen_i
                .to_u64()
                .and_then(|u| usize::try_from(u).ok())
                .unwrap_or(usize::MAX)
        };
        let mut kp = self.materialize_value(kp_raw)?;
        let steps: Vec<Value> = match &mut kp {
            Value::Tuple(elems) | Value::KeyPath(elems) => std::mem::take(elems),
            _ => vec![kp],
        };
        let keep = plen.min(steps.len());
        let mut h = Hasher::new(Domain::Value);
        h.write_tag(0xA1);
        h.write_u64(keep as u64);
        for step in &steps[..keep] {
            let d = value_digest_iter(step, self.interner);
            h.write_variant(0, |hh| hh.write_digest(d));
        }
        let digest = h.finish();
        let b = digest.as_bytes();
        let raw = u64::from_le_bytes([b[0], b[1], b[2], b[3], b[4], b[5], b[6], b[7]]);
        let idx = match sc_i.to_u64() {
            Some(sc_u64) => raw % sc_u64,
            None => raw,
        };
        Ok(Value::Int(Int::from(idx)))
    }

    fn eval_keypath_entries(&mut self, args: Vec<Value>) -> Result<Value, EvalBreak> {
        let [coll] = take_n::<1>(args, Prim::KeypathEntries)?;
        if coll.is_atom() {
            return Ok(coll);
        }
        let paths = match &coll {
            Value::Tuple(elems) => (0..elems.len())
                .map(|i| Value::Str(format!("[{i}]")))
                .collect(),
            Value::Lazy(fid) if self.families.pvec_root(*fid).is_some() => {
                let root = self
                    .families
                    .pvec_root(*fid)
                    .unwrap_or(crate::pseq::EMPTY_SEQ);
                let len = self.families.pvecs.len(root);
                (0..len).map(|i| Value::Str(format!("[{i}]"))).collect()
            }
            Value::Range(r) => {
                if r.is_unbounded() {
                    return Ok(Value::atom(self.atoms.invalid));
                }
                let Some(last) = r.last() else {
                    return Ok(Value::Tuple(Vec::new()));
                };
                let (Some(start), Some(stop)) = (r.start.to_i64(), last.to_i64()) else {
                    return Ok(Value::atom(self.atoms.invalid));
                };
                (start..=stop)
                    .map(|k| Value::Str(format!("[{k}]")))
                    .collect()
            }
            _ => {
                let mut mat = self.materialize_value(coll)?;
                match &mut mat {
                    Value::Family(map) => self.collect_nested_family_paths(std::mem::take(map)),
                    _ => {
                        return Err(KernelError::TypeMismatch {
                            prim: Prim::KeypathEntries,
                        }
                        .into());
                    }
                }
            }
        };
        Ok(Value::Tuple(paths))
    }

    fn collect_nested_family_paths(
        &self,
        root: std::collections::BTreeMap<Value, Value>,
    ) -> Vec<Value> {
        let fallback = Interner::new();
        let it = self.interner.unwrap_or(&fallback);
        let mut out = Vec::new();
        type NestedEntry = (Vec<Value>, Option<std::collections::BTreeMap<Value, Value>>);
        let mut stack: Vec<NestedEntry> = vec![(Vec::new(), Some(root))];
        while let Some((prefix, maybe_map)) = stack.pop() {
            let Some(map) = maybe_map else {
                out.push(Value::Str(format_val_path(&prefix, it)));
                continue;
            };
            if map.is_empty() {
                if !prefix.is_empty() {
                    out.push(Value::Str(format_val_path(&prefix, it)));
                }
                continue;
            }
            let ordered = self.ordered_map_entries(map);
            for (k, mut v) in ordered.into_iter().rev() {
                let mut next = Vec::with_capacity(prefix.len() + 1);
                next.extend(prefix.iter().cloned());
                next.push(k);
                match &mut v {
                    Value::Family(inner) => stack.push((next, Some(std::mem::take(inner)))),
                    _ => stack.push((next, None)),
                }
            }
        }
        out
    }

    fn format_step_pairs(&self, pairs: &[Value], prim: Prim) -> Result<String, EvalBreak> {
        let fallback = Interner::new();
        let it = self.interner.unwrap_or(&fallback);
        let mut out = String::from("[");
        let mut idx = 0usize;
        while idx < pairs.len() {
            if idx > 0 {
                out.push_str(", ");
            }
            let Value::Int(kind_i) = &pairs[idx] else {
                return Err(KernelError::TypeMismatch { prim }.into());
            };
            let kind = kind_i.to_i64().unwrap_or(STEP_KEY);
            let arg = &pairs[idx + 1];
            match kind {
                STEP_KEY => format_value_diag(&mut out, arg, it),
                STEP_RANK => {
                    let r = match arg {
                        Value::Int(i) => i.to_i64().unwrap_or(0),
                        _ => 0,
                    };
                    let _ = write!(out, "@{r}");
                }
                STEP_FIELD => {
                    out.push('.');
                    if let Value::Str(s) = arg {
                        out.push_str(s);
                    }
                }
                STEP_GEN => {
                    let t = match arg {
                        Value::Int(i) => i.to_i64().unwrap_or(0),
                        _ => 0,
                    };
                    let _ = write!(out, "gen({t})");
                }
                STEP_SITE_RANK => {
                    let r = match arg {
                        Value::Int(i) => i.to_i64().unwrap_or(0),
                        _ => 0,
                    };
                    let _ = write!(out, "site({r})");
                }
                STEP_SEQ_KEY => {
                    let k = match arg {
                        Value::Int(i) => i.to_i64().unwrap_or(0),
                        _ => 0,
                    };
                    let _ = write!(out, "seq({k})");
                }
                _ => format_value_diag(&mut out, arg, it),
            }
            idx += 2;
        }
        out.push(']');
        Ok(out)
    }
}

fn format_val_path(keys: &[Value], interner: &Interner) -> String {
    let mut out = String::from("[");
    for (idx, k) in keys.iter().enumerate() {
        if idx > 0 {
            out.push_str(", ");
        }
        format_value_diag(&mut out, k, interner);
    }
    out.push(']');
    out
}
