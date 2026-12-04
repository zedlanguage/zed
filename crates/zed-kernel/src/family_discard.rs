//! Shallow and iterative top-down `discard` filtering, cached `Drop` offset
//! lookups, and zero-clone entry-body evaluation.

use std::cmp::Ordering;
use std::collections::BTreeMap;

use zed_intern::SymId;
use zed_num::Int;

use crate::coll_prims::take_n;
use crate::diff_eq::{KeySliceBounds, SliceStop};
use crate::error::KernelError;
use crate::eval::{EvalBreak, EvalOutcome, EvalSession};
use crate::family::{DiscardDecision, LazyFamilyNode};
use crate::family_demand::gen_key_to_frame_index;
use crate::port::PureRegionKind;
use crate::term::{DiscardMode, Prim, TermId};
use crate::value::{FamilyId, IntRange, Value, merge_failure_atoms};

struct DiscardSubFrame {
    iter: std::collections::btree_map::IntoIter<Value, Value>,
    prefix: Vec<Value>,
    out: BTreeMap<Value, Value>,
}

#[derive(Clone, Copy)]
enum RangeBoundPred<'a> {
    AscLo(&'a Value),
    AscHi(&'a Value, bool),
    DescHi(&'a Value, bool),
    DescLo(&'a Value),
}

impl RangeBoundPred<'_> {
    fn test(self, session: &EvalSession<'_, '_>, key: &Value) -> bool {
        match self {
            Self::AscLo(lo) => session.cmp_keys(key, lo) == Ordering::Less,
            Self::AscHi(hi, inc) => match session.cmp_keys(key, hi) {
                Ordering::Less => true,
                Ordering::Equal => inc,
                Ordering::Greater => false,
            },
            Self::DescHi(hi, inc) => match session.cmp_keys(key, hi) {
                Ordering::Less => false,
                Ordering::Equal => !inc,
                Ordering::Greater => true,
            },
            Self::DescLo(lo) => session.cmp_keys(key, lo) != Ordering::Less,
        }
    }
}

impl EvalSession<'_, '_> {
    #[expect(
        clippy::too_many_arguments,
        reason = "explicit copyable fields avoid cloning the LazyFamilyNode captures or caches"
    )]
    pub(crate) fn eval_discard_entry(
        &mut self,
        cap_fid: FamilyId,
        key: &Value,
        src_val: &Value,
        key_var: SymId,
        val_var: SymId,
        pred: TermId,
        mode: DiscardMode,
    ) -> Result<DiscardDecision, EvalBreak> {
        let res = self.eval_entry_body(
            PureRegionKind::Discard,
            cap_fid,
            key,
            &[(key_var, key.clone()), (val_var, src_val.clone())],
            pred,
        )?;
        match res {
            Value::Bool(false) => Ok(DiscardDecision::Drop),
            Value::Atom { name, .. } if name == self.atoms.boundary => {
                Ok(DiscardDecision::Boundary(key.clone()))
            }
            Value::Bool(true) => {
                if mode == DiscardMode::TopDown
                    && let Some(sub_id) = self.families.ensure_family_id(src_val.clone())
                {
                    let filtered = self.discard_top_down_subtree(
                        cap_fid,
                        vec![key.clone()],
                        sub_id,
                        key_var,
                        val_var,
                        pred,
                    )?;
                    Ok(DiscardDecision::Keep(Value::Family(filtered)))
                } else {
                    Ok(DiscardDecision::Keep(src_val.clone()))
                }
            }
            Value::Atom { .. } => Ok(DiscardDecision::Keep(res)),
            _ => Err(KernelError::InvalidSelector.into()),
        }
    }

    fn discard_top_down_subtree(
        &mut self,
        cap_fid: FamilyId,
        prefix: Vec<Value>,
        sub_id: FamilyId,
        key_var: SymId,
        val_var: SymId,
        pred: TermId,
    ) -> Result<BTreeMap<Value, Value>, EvalBreak> {
        let entries = self.materialize_family_id(sub_id)?;
        let mut parents: Vec<(Value, DiscardSubFrame)> = Vec::new();
        let mut cur = DiscardSubFrame {
            iter: entries.into_iter(),
            prefix,
            out: BTreeMap::new(),
        };
        loop {
            let Some((k, v)) = cur.iter.next() else {
                let done = cur.out;
                let Some((pk, mut parent)) = parents.pop() else {
                    return Ok(done);
                };
                parent.out.insert(pk, Value::Family(done));
                cur = parent;
                continue;
            };
            let mut full_path = cur.prefix.clone();
            full_path.push(k.clone());
            let kp_val = Value::Tuple(full_path.clone());
            let res = self.eval_entry_body(
                PureRegionKind::Discard,
                cap_fid,
                &kp_val,
                &[(key_var, kp_val.clone()), (val_var, v.clone())],
                pred,
            )?;
            match res {
                Value::Bool(false) => {}
                Value::Atom { name, .. } if name == self.atoms.boundary => {
                    cur.out.insert(k.clone(), k);
                }
                Value::Bool(true) => {
                    if let Some(child_id) = self.families.ensure_family_id(v.clone()) {
                        let child_entries = self.materialize_family_id(child_id)?;
                        parents.push((k, cur));
                        cur = DiscardSubFrame {
                            iter: child_entries.into_iter(),
                            prefix: full_path,
                            out: BTreeMap::new(),
                        };
                    } else {
                        cur.out.insert(k, v);
                    }
                }
                Value::Atom { .. } => {
                    cur.out.insert(k, res);
                }
                _ => return Err(KernelError::InvalidSelector.into()),
            }
        }
    }

    /// Computes and caches the first kept key after skipping `skip` entries of
    /// a `Drop` node so subsequent lookups run in `O(log n)`.
    pub(crate) fn drop_first_kept_key(
        &mut self,
        fid: FamilyId,
    ) -> Result<(FamilyId, Option<Value>), EvalBreak> {
        let Some(LazyFamilyNode::Drop { source, skip }) = self.families.get(fid) else {
            return Ok((fid, None));
        };
        let (source, skip) = (*source, *skip);
        if let Some(cached) = self.families.drop_first_kept.get(&fid) {
            return Ok((source, cached.clone()));
        }
        let mut cursor = self.open_cursor(source)?;
        for _ in 0..skip {
            if self.next_cursor_item(&mut cursor)?.is_none() {
                self.cache_drop_first_kept(fid, None);
                return Ok((source, None));
            }
        }
        let first = self.next_cursor_item(&mut cursor)?.map(|(k, _)| k);
        self.cache_drop_first_kept(fid, first.clone());
        Ok((source, first))
    }

    pub(crate) fn gen_demand_lookup(
        &mut self,
        fid: FamilyId,
        key: &Value,
    ) -> Result<Value, EvalBreak> {
        let Some(target_idx) = gen_key_to_frame_index(key) else {
            return Ok(Value::atom(self.atoms.out_of_bounds));
        };
        match self.ensure_gen_frame(fid, target_idx)? {
            Some(v) => Ok(v),
            None => Ok(Value::atom(self.atoms.out_of_bounds)),
        }
    }

    /// Evaluates an entry body while borrowing `cap_fid`'s captured environment
    /// directly from `self.families` without cloning `captures`.
    pub(crate) fn eval_entry_body(
        &mut self,
        kind: PureRegionKind,
        cap_fid: FamilyId,
        key: &Value,
        binds: &[(SymId, Value)],
        body: TermId,
    ) -> Result<Value, EvalBreak> {
        let mut entry_env = BTreeMap::new();
        for (sym, val) in binds {
            entry_env.insert(*sym, val.clone());
        }
        let saved_env = std::mem::replace(&mut self.env, entry_env);
        let mut kp = self
            .families
            .origin_keypaths
            .get(&cap_fid)
            .cloned()
            .unwrap_or_default();
        kp.push(key.clone());
        self.active_cap_fids.push(Some(cap_fid));
        self.push_pure_ctx(kind, kp, true);
        let outcome = self.eval_term_internal(body);
        self.pop_pure_ctx();
        self.active_cap_fids.pop();
        self.env = saved_env;
        match outcome? {
            EvalOutcome::Value(v) => Ok(v),
            EvalOutcome::UndefinedDep { fix_id, key: dep } => {
                Err(EvalBreak::UndefinedDep { fix_id, key: dep })
            }
        }
    }
}

pub(crate) fn decision_to_value(dec: &DiscardDecision, not_found: SymId) -> Value {
    match dec {
        DiscardDecision::Drop => Value::atom(not_found),
        DiscardDecision::Keep(v) | DiscardDecision::Boundary(v) => v.clone(),
    }
}

pub(crate) fn check_slice_by_key_atoms(
    coll: &Value,
    rest: &[Value],
    atoms: crate::error::BuiltinAtoms,
) -> Option<Value> {
    let mut found: Vec<Value> = rest.iter().filter(|v| v.is_atom()).cloned().collect();
    if coll.is_atom() {
        found.insert(0, coll.clone());
    }
    (!found.is_empty()).then(|| merge_failure_atoms(found, atoms))
}

pub(crate) fn parse_key_slice_args(
    mut rest: Vec<Value>,
    has_key_fn: bool,
    is_range: bool,
    inclusive_hi: bool,
    desc: bool,
    prim: Prim,
) -> Result<(KeySliceBounds, Option<Value>), KernelError> {
    let key_fn = if has_key_fn {
        Some(rest.pop().ok_or(KernelError::TypeMismatch { prim })?)
    } else {
        None
    };
    if is_range {
        let [rng] = take_n::<1>(rest, prim)?;
        let Value::Range(ref r) = rng else {
            return Err(KernelError::TypeMismatch { prim });
        };
        Ok((
            KeySliceBounds {
                lo: Value::Int(r.start.clone()),
                hi: r.end.clone().map(Value::Int),
                inclusive_hi: r.inclusive,
                desc,
            },
            key_fn,
        ))
    } else {
        let [lo, hi] = take_n::<2>(rest, prim)?;
        Ok((
            KeySliceBounds {
                lo,
                hi: Some(hi),
                inclusive_hi,
                desc,
            },
            key_fn,
        ))
    }
}

impl EvalSession<'_, '_> {
    pub(crate) fn as_range_val(&self, coll: &Value) -> Option<IntRange> {
        match coll {
            Value::Range(r) => Some(r.clone()),
            Value::Lazy(fid) => match self.families.get(*fid) {
                Some(LazyFamilyNode::Range(r)) => Some(r.clone()),
                _ => None,
            },
            _ => None,
        }
    }

    pub(crate) fn slice_pvec_by_key(
        &mut self,
        root: u32,
        bounds: &KeySliceBounds,
        key_fn: Option<&Value>,
    ) -> Result<EvalOutcome, EvalBreak> {
        let n = self.families.pvecs.len(root);
        if n == 0 {
            return Ok(EvalOutcome::Value(self.make_pvec(Vec::new())));
        }
        let res = self.bsearch_seq_bounds(n, bounds, key_fn, |s, idx| {
            let v = s
                .families
                .pvecs
                .get(root, idx)
                .cloned()
                .unwrap_or(Value::Unit);
            (
                Value::Int(Int::from(i64::try_from(idx).unwrap_or(i64::MAX))),
                v,
            )
        });
        match res {
            Ok((s, e)) => {
                let sliced = self.families.pvecs.slice(root, s, e);
                Ok(EvalOutcome::Value(Value::Lazy(
                    self.families.alloc_pvec(sliced),
                )))
            }
            Err(SliceStop::Early(o)) => Ok(o),
            Err(SliceStop::Break(b)) => Err(b),
        }
    }

    pub(crate) fn slice_range_by_key(
        &mut self,
        rng: &IntRange,
        bounds: &KeySliceBounds,
        key_fn: Option<&Value>,
    ) -> Result<EvalOutcome, EvalBreak> {
        let Some(ref r_end) = rng.end else {
            return Err(KernelError::UnboundedFamily("sliceByKey").into());
        };
        let r_end_excl = if rng.inclusive {
            r_end.add(&Int::one())
        } else {
            r_end.clone()
        };
        if r_end_excl <= rng.start {
            return Ok(EvalOutcome::Value(self.make_pvec(Vec::new())));
        }
        if !bounds.desc
            && key_fn.is_none()
            && let Value::Int(ref lo_i) = bounds.lo
            && matches!(bounds.hi, None | Some(Value::Int(_)))
        {
            let lo = rng.start.clone().max(lo_i.clone());
            let hi = match &bounds.hi {
                Some(Value::Int(hi_i)) => r_end_excl.min(if bounds.inclusive_hi {
                    hi_i.add(&Int::one())
                } else {
                    hi_i.clone()
                }),
                _ => r_end_excl,
            };
            return Ok(EvalOutcome::Value(self.make_int_range_pvec(lo, hi)));
        }
        match self.bsearch_range_bounds(&rng.start, &r_end_excl, bounds, key_fn) {
            Ok((lo, hi)) => Ok(EvalOutcome::Value(self.make_int_range_pvec(lo, hi))),
            Err(SliceStop::Early(o)) => Ok(o),
            Err(SliceStop::Break(b)) => Err(b),
        }
    }

    fn bsearch_range_bounds(
        &mut self,
        start: &Int,
        end_excl: &Int,
        bounds: &KeySliceBounds,
        key_fn: Option<&Value>,
    ) -> Result<(Int, Int), SliceStop> {
        let two_arg = matches!(key_fn, Some(Value::Closure(c)) if c.params.len() == 2);
        let (s, e) = if !bounds.desc {
            let s = self.bsearch_range_part(
                start,
                end_excl,
                key_fn,
                two_arg,
                RangeBoundPred::AscLo(&bounds.lo),
            )?;
            let e = match &bounds.hi {
                None => end_excl.clone(),
                Some(hi) => self.bsearch_range_part(
                    start,
                    end_excl,
                    key_fn,
                    two_arg,
                    RangeBoundPred::AscHi(hi, bounds.inclusive_hi),
                )?,
            };
            (s, e)
        } else {
            let s = match &bounds.hi {
                None => start.clone(),
                Some(hi) => self.bsearch_range_part(
                    start,
                    end_excl,
                    key_fn,
                    two_arg,
                    RangeBoundPred::DescHi(hi, bounds.inclusive_hi),
                )?,
            };
            let e = self.bsearch_range_part(
                start,
                end_excl,
                key_fn,
                two_arg,
                RangeBoundPred::DescLo(&bounds.lo),
            )?;
            (s, e)
        };
        let e = if e < s { s.clone() } else { e };
        Ok((s, e))
    }

    fn bsearch_range_part(
        &mut self,
        start: &Int,
        end_excl: &Int,
        key_fn: Option<&Value>,
        two_arg: bool,
        pred: RangeBoundPred<'_>,
    ) -> Result<Int, SliceStop> {
        let one = Int::one();
        let two = Int::from(2i64);
        let (mut lo, mut hi) = (start.clone(), end_excl.clone());
        while lo < hi {
            let Ok(half) = hi.sub(&lo).div_floor(&two) else {
                break;
            };
            let mid = lo.add(&half);
            let elem = Value::Int(mid.clone());
            let key = match key_fn {
                Some(kf) => {
                    let args = if two_arg {
                        vec![elem.clone(), elem]
                    } else {
                        vec![elem]
                    };
                    match self.apply_value_call(kf.clone(), args)? {
                        EvalOutcome::Value(v) if v.is_atom() => {
                            return Err(SliceStop::Early(EvalOutcome::Value(v)));
                        }
                        EvalOutcome::Value(v) => self.normalize_key_if_lazy(v)?,
                        dep @ EvalOutcome::UndefinedDep { .. } => {
                            return Err(SliceStop::Early(dep));
                        }
                    }
                }
                None => elem,
            };
            if pred.test(self, &key) {
                lo = mid.add(&one);
            } else {
                hi = mid;
            }
        }
        Ok(lo)
    }

    fn make_int_range_pvec(&mut self, mut cur: Int, hi_excl: Int) -> Value {
        let one = Int::one();
        let mut out = Vec::new();
        while cur < hi_excl {
            out.push(Value::Int(cur.clone()));
            cur = cur.add(&one);
        }
        self.make_pvec(out)
    }
}
