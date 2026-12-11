//! Demand-honest `count` and `last` queries over lazy families.

use zed_num::Int;

use crate::error::KernelError;
use crate::eval::{EvalBreak, EvalSession};
use crate::family::LazyFamilyNode;
use crate::value::{FamilyId, Value};
use crate::value_ord::{canonical_last_entry, value_variant_rank};

enum DomainLenOp {
    Take(usize),
    Drop(usize),
    Slice(usize, usize),
}

enum LenState {
    Finite(Int),
    Infinite,
}

fn fold_domain_len_op(op: DomainLenOp, state: LenState, zero: &Int) -> LenState {
    match (op, state) {
        (DomainLenOp::Take(limit), LenState::Finite(n)) => {
            let lim = Int::from(i64::try_from(limit).unwrap_or(i64::MAX));
            LenState::Finite(if n < lim { n } else { lim })
        }
        (DomainLenOp::Take(limit), LenState::Infinite) => {
            LenState::Finite(Int::from(i64::try_from(limit).unwrap_or(i64::MAX)))
        }
        (DomainLenOp::Drop(skip), LenState::Finite(n)) => {
            let sk = Int::from(i64::try_from(skip).unwrap_or(i64::MAX));
            let diff = n.sub(&sk);
            LenState::Finite(if diff < *zero { zero.clone() } else { diff })
        }
        (DomainLenOp::Drop(_), LenState::Infinite) => LenState::Infinite,
        (DomainLenOp::Slice(start, end), LenState::Finite(n)) => {
            let lo = Int::from(i64::try_from(start).unwrap_or(i64::MAX));
            let hi = Int::from(i64::try_from(end).unwrap_or(i64::MAX));
            let clamped = if n < hi { n } else { hi };
            let diff = clamped.sub(&lo);
            LenState::Finite(if diff < *zero { zero.clone() } else { diff })
        }
        (DomainLenOp::Slice(start, end), LenState::Infinite) => {
            let lo = Int::from(i64::try_from(start).unwrap_or(i64::MAX));
            let hi = Int::from(i64::try_from(end).unwrap_or(i64::MAX));
            LenState::Finite(hi.sub(&lo))
        }
    }
}

impl EvalSession<'_, '_> {
    /// Computes the cardinality of a finite family without forcing `Fam`/`Map`
    /// entry bodies.
    pub(crate) fn count_family_domain(&mut self, fid: FamilyId) -> Result<Int, EvalBreak> {
        if self.families.is_unbounded(fid) {
            return Err(KernelError::UnboundedFamily("count").into());
        }
        if let Some(len) = self.known_domain_len(fid) {
            return Ok(len);
        }
        let mut cursor = self.open_cursor(fid)?;
        let mut count: i64 = 0;
        while self.next_cursor_item(&mut cursor)?.is_some() {
            count = count.saturating_add(1);
        }
        Ok(Int::from(count))
    }

    fn known_domain_len(&self, mut fid: FamilyId) -> Option<Int> {
        let mut ops: Vec<DomainLenOp> = Vec::new();
        let mut state = loop {
            match self.families.get(fid)? {
                LazyFamilyNode::Concrete { entries, .. } => {
                    break LenState::Finite(Int::from(
                        i64::try_from(entries.len()).unwrap_or(i64::MAX),
                    ));
                }
                LazyFamilyNode::PMap { root } => {
                    let n = self.families.pmaps.len(*root);
                    break LenState::Finite(Int::from(i64::try_from(n).unwrap_or(i64::MAX)));
                }
                LazyFamilyNode::Range(r) => match r.len() {
                    Some(n) => break LenState::Finite(n),
                    None if r.is_unbounded() => break LenState::Infinite,
                    None => return None,
                },
                LazyFamilyNode::Fam { domain, .. } => fid = *domain,
                LazyFamilyNode::Map { source, .. } => fid = *source,
                LazyFamilyNode::Take { source, limit } => {
                    ops.push(DomainLenOp::Take(*limit));
                    fid = *source;
                }
                LazyFamilyNode::Drop { source, skip } => {
                    ops.push(DomainLenOp::Drop(*skip));
                    fid = *source;
                }
                LazyFamilyNode::Slice { source, start, end } => {
                    if *end <= *start {
                        break LenState::Finite(Int::from(0_i64));
                    }
                    ops.push(DomainLenOp::Slice(*start, *end));
                    fid = *source;
                }
                _ => return None,
            }
        };

        let zero = Int::from(0_i64);
        while let Some(op) = ops.pop() {
            state = fold_domain_len_op(op, state, &zero);
        }
        match state {
            LenState::Finite(n) => Some(n),
            LenState::Infinite => None,
        }
    }

    /// Evaluates `last(fid)` by demanding ONLY the canonical last key for
    /// `Fam`/`Map`/`Concrete`/`PMap`/`Range` without forcing earlier entries.
    pub(crate) fn last_family_value(&mut self, fid: FamilyId) -> Result<Value, EvalBreak> {
        if self.families.is_unbounded(fid) {
            return Err(KernelError::UnboundedFamily("last").into());
        }
        if let Some(last_key_opt) = self.known_last_key(fid) {
            return match last_key_opt {
                Some(k) => self.demand_lookup(fid, &k),
                None => Ok(Value::atom(self.atoms.none)),
            };
        }
        let mut cursor = self.open_cursor(fid)?;
        let mut last = None;
        while let Some((_, v)) = self.next_cursor_item(&mut cursor)? {
            last = Some(v);
        }
        Ok(last.unwrap_or_else(|| Value::atom(self.atoms.none)))
    }

    fn known_last_key(&self, mut fid: FamilyId) -> Option<Option<Value>> {
        loop {
            match self.families.get(fid)? {
                LazyFamilyNode::Concrete { entries, .. } => {
                    return Some(
                        canonical_last_entry(entries, self.interner).map(|(k, _)| k.clone()),
                    );
                }
                LazyFamilyNode::PMap { root } => {
                    let Some((k, _)) = self.families.pmaps.last(*root) else {
                        return Some(None);
                    };
                    if self.interner.is_none() || value_variant_rank(k) < 7 {
                        return Some(Some(k.clone()));
                    }
                    return None;
                }
                LazyFamilyNode::Range(r) => return Some(r.last().map(Value::Int)),
                LazyFamilyNode::Fam { domain, .. } => fid = *domain,
                LazyFamilyNode::Map { source, .. } => fid = *source,
                _ => return None,
            }
        }
    }
}
