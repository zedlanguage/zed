//! Live Naiad frontier antichain of minimal incomparable active [`WaveStamp`]s
//! under `<=p` with `O(log |active|)` per-epoch minimum queries and incremental
//! suffix-bounded frontier maintenance (`design/03-05 §§5.1–5.2`).

#![forbid(unsafe_code)]

use std::cmp::Ordering;
use std::collections::BTreeMap;
use std::ops::Bound;

use crate::dbsp::DbspError;
use crate::dbsp_wave::WaveStamp;

/// Live frontier antichain of minimal incomparable active [`WaveStamp`]s under `<=p`.
#[derive(Clone, Debug, Default)]
pub struct FrontierAntichain {
    active: BTreeMap<WaveStamp, u64>,
    frontier: Vec<WaveStamp>,
}

impl FrontierAntichain {
    /// Creates an empty frontier with no active in-flight stamps.
    #[inline]
    #[must_use]
    pub const fn new() -> Self {
        Self {
            active: BTreeMap::new(),
            frontier: Vec::new(),
        }
    }

    /// Returns the number of distinct active in-flight stamps.
    #[inline]
    #[must_use]
    pub fn active_len(&self) -> usize {
        self.active.len()
    }

    /// Borrows the sorted minimal incomparable frontier stamps under `<=p`.
    #[inline]
    #[must_use]
    pub fn frontier(&self) -> &[WaveStamp] {
        &self.frontier
    }

    /// Records one in-flight occurrence of `stamp` with checked counter arithmetic.
    pub fn add_inflight(&mut self, stamp: WaveStamp) -> Result<(), DbspError> {
        if let Some(count) = self.active.get_mut(&stamp) {
            *count = count.checked_add(1).ok_or(DbspError::InvalidWaveOrder {
                reason: "in-flight wave stamp refcount overflowed u64",
            })?;
            return Ok(());
        }
        self.active.insert(stamp.clone(), 1);
        if !self.frontier.iter().any(|f| f.le_product(&stamp)) {
            self.frontier.retain(|f| !stamp.le_product(f));
            self.frontier.push(stamp);
            self.frontier.sort_unstable();
        }
        Ok(())
    }

    /// Completes one in-flight occurrence of `stamp` with strong exception safety.
    pub fn complete_inflight(&mut self, stamp: &WaveStamp) -> Result<(), DbspError> {
        if let Some(mut first) = self.active.first_entry()
            && first.key() == stamp
        {
            let count = first.get_mut();
            if *count > 1 {
                *count -= 1;
                return Ok(());
            }
            let _ = first.remove();
            if self.frontier.iter().any(|f| f == stamp) {
                self.rebuild_after_remove(stamp);
            }
            return Ok(());
        }
        let Some(count) = self.active.get_mut(stamp) else {
            return Err(DbspError::InvalidWaveOrder {
                reason: "attempted to complete wave stamp that is not active",
            });
        };
        if *count > 1 {
            *count -= 1;
            return Ok(());
        }
        let _ = self.active.remove(stamp);
        if self.frontier.iter().any(|f| f == stamp) {
            self.rebuild_after_remove(stamp);
        }
        Ok(())
    }

    /// Returns `true` iff no active stamp `s` satisfies `s <=p target`.
    #[must_use]
    pub fn is_complete_product(&self, target: &WaveStamp) -> bool {
        !self.frontier.iter().any(|f| f.le_product(target))
    }

    /// Returns `true` iff no active stamp `s` satisfies `s <=lex target` (`O(1)`).
    #[must_use]
    pub fn is_complete_lex(&self, target: &WaveStamp) -> bool {
        self.active
            .first_key_value()
            .is_none_or(|(min_s, _)| min_s.cmp_lex(target) == Ordering::Greater)
    }

    /// Returns the lexicographically smallest active stamp whose outermost `epoch`
    /// equals `epoch`, or `None` if no active stamp exists in that epoch (`O(log |active|)`).
    #[must_use]
    pub fn min_active_in_epoch(&self, epoch: u64) -> Option<&WaveStamp> {
        self.active
            .range(WaveStamp::root(epoch)..)
            .next()
            .map(|(stamp, _)| stamp)
            .filter(|stamp| stamp.epoch == epoch)
    }

    /// Incrementally repairs `self.frontier` after removing frontier element `removed`.
    ///
    /// Only active stamps strictly after `removed` in `<=lex` that satisfied
    /// `removed <=p cand` can lose their dominator. As soon as a candidate has
    /// `cand.coords == removed.coords` (necessarily with `cand.epoch > removed.epoch`),
    /// `cand` (or whatever existing frontier element dominates `cand`) dominates every
    /// subsequent `x >lex cand` with `removed <=p x`, terminating the scan early.
    fn rebuild_after_remove(&mut self, removed: &WaveStamp) {
        self.frontier.retain(|f| f != removed);
        if self.frontier.is_empty()
            && let Some((first, _)) = self.active.first_key_value()
            && first.coords == removed.coords
        {
            self.frontier.push(first.clone());
            return;
        }
        for (cand, _) in self
            .active
            .range((Bound::Excluded(removed), Bound::Unbounded))
        {
            if !removed.le_product(cand) {
                continue;
            }
            if !self.frontier.iter().any(|f| f.le_product(cand)) {
                self.frontier.push(cand.clone());
            }
            if cand.coords == removed.coords {
                break;
            }
        }
        self.frontier.sort_unstable();
    }
}
