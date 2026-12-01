//! Demand-honest `count` and `last` queries over lazy families.

use zed_num::Int;

use crate::error::KernelError;
use crate::eval::{EvalBreak, EvalSession};
use crate::family::LazyFamilyNode;
use crate::value::{FamilyId, Value};
use crate::value_ord::{canonical_last_entry, value_variant_rank};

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
        loop {
            match self.families.get(fid)? {
                LazyFamilyNode::Concrete { entries, .. } => {
                    return Some(Int::from(i64::try_from(entries.len()).unwrap_or(i64::MAX)));
                }
                LazyFamilyNode::PMap { root } => {
                    let n = self.families.pmaps.len(*root);
                    return Some(Int::from(i64::try_from(n).unwrap_or(i64::MAX)));
                }
                LazyFamilyNode::Range(r) => return r.len(),
                LazyFamilyNode::Fam { domain, .. } => fid = *domain,
                LazyFamilyNode::Map { source, .. } => fid = *source,
                LazyFamilyNode::Take { source, limit } => {
                    let lim = Int::from(i64::try_from(*limit).unwrap_or(i64::MAX));
                    if let Some(n) = self.known_domain_len(*source) {
                        return Some(if n < lim { n } else { lim });
                    }
                    return self.is_infinite_interval_like(*source).then_some(lim);
                }
                LazyFamilyNode::Drop { source, skip } => {
                    let n = self.known_domain_len(*source)?;
                    let sk = Int::from(i64::try_from(*skip).unwrap_or(i64::MAX));
                    let zero = Int::from(0_i64);
                    let diff = n.sub(&sk);
                    return Some(if diff < zero { zero } else { diff });
                }
                LazyFamilyNode::Slice { source, start, end } => {
                    if *end <= *start {
                        return Some(Int::from(0_i64));
                    }
                    let lo = Int::from(i64::try_from(*start).unwrap_or(i64::MAX));
                    let hi = Int::from(i64::try_from(*end).unwrap_or(i64::MAX));
                    if let Some(n) = self.known_domain_len(*source) {
                        let clamped = if n < hi { n } else { hi };
                        let diff = clamped.sub(&lo);
                        let zero = Int::from(0_i64);
                        return Some(if diff < zero { zero } else { diff });
                    }
                    return self.is_infinite_interval_like(*source).then(|| hi.sub(&lo));
                }
                _ => return None,
            }
        }
    }

    fn is_infinite_interval_like(&self, mut fid: FamilyId) -> bool {
        loop {
            match self.families.get(fid) {
                Some(LazyFamilyNode::Range(r)) => return r.is_unbounded(),
                Some(
                    LazyFamilyNode::Fam { domain: next, .. }
                    | LazyFamilyNode::Map { source: next, .. }
                    | LazyFamilyNode::Drop { source: next, .. },
                ) => fid = *next,
                _ => return false,
            }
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
