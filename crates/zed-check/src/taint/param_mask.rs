//! Exact growable parameter bitset (`ParamMask`) and unbounded multi-owner
//! outer-capture map (`OuterCaptures`) with zero heap allocation in the common
//! `<= 64`-parameter / empty-capture cases (`R6-R9-U4`).

#![forbid(unsafe_code)]

/// Exact bitset of callable parameter indices with zero heap allocation for
/// indices `0..64` and exact precision for arbitrary indices `>= 64` (no
/// precision change at bit 63).
#[derive(Clone, Debug, Default, PartialEq, Eq, Hash)]
pub(super) struct ParamMask {
    lo: u64,
    hi: Option<Box<[u64]>>,
}

impl ParamMask {
    pub(super) const EMPTY: Self = Self { lo: 0, hi: None };

    #[inline]
    #[must_use]
    pub(super) fn is_empty(&self) -> bool {
        self.lo == 0 && self.hi.is_none()
    }

    #[inline]
    #[must_use]
    pub(super) fn single(idx: usize) -> Self {
        if idx < 64 {
            Self {
                lo: 1u64 << idx,
                hi: None,
            }
        } else {
            let word = (idx - 64) / 64;
            let bit = (idx - 64) % 64;
            let mut words = vec![0u64; word + 1];
            words[word] = 1u64 << bit;
            Self {
                lo: 0,
                hi: Some(words.into_boxed_slice()),
            }
        }
    }

    #[inline]
    #[must_use]
    pub(super) fn contains(&self, idx: usize) -> bool {
        if idx < 64 {
            (self.lo >> idx) & 1 != 0
        } else if let Some(hi) = &self.hi {
            let word = (idx - 64) / 64;
            let bit = (idx - 64) % 64;
            hi.get(word).is_some_and(|w| (w >> bit) & 1 != 0)
        } else {
            false
        }
    }

    #[inline]
    pub(super) fn union_assign(&mut self, other: &Self) -> bool {
        if other.is_empty() {
            return false;
        }
        let mut changed = false;
        let next_lo = self.lo | other.lo;
        if next_lo != self.lo {
            self.lo = next_lo;
            changed = true;
        }
        if let Some(ohi) = &other.hi {
            match &self.hi {
                None => {
                    self.hi = Some(ohi.clone());
                    changed = true;
                }
                Some(shi) => {
                    let len = shi.len().max(ohi.len());
                    let mut merged = vec![0u64; len];
                    let mut hi_changed = false;
                    for (i, slot) in merged.iter_mut().enumerate() {
                        let a = shi.get(i).copied().unwrap_or(0);
                        let b = ohi.get(i).copied().unwrap_or(0);
                        *slot = a | b;
                        if *slot != a {
                            hi_changed = true;
                        }
                    }
                    if hi_changed {
                        self.hi = Some(merged.into_boxed_slice());
                        changed = true;
                    }
                }
            }
        }
        changed
    }

    #[inline]
    #[must_use]
    pub(super) fn union(&self, other: &Self) -> Self {
        if self.is_empty() {
            return other.clone();
        }
        if other.is_empty() {
            return self.clone();
        }
        if self.hi.is_none() && other.hi.is_none() {
            return Self {
                lo: self.lo | other.lo,
                hi: None,
            };
        }
        let mut out = self.clone();
        out.union_assign(other);
        out
    }

    /// Visits every set parameter index in ascending order in `O(popcount + words)`.
    #[inline]
    pub(super) fn for_each_bit(&self, mut f: impl FnMut(usize)) {
        let mut w = self.lo;
        while w != 0 {
            let tz = w.trailing_zeros() as usize;
            f(tz);
            w &= w - 1;
        }
        if let Some(hi) = &self.hi {
            for (wi, &word) in hi.iter().enumerate() {
                let mut cur = word;
                let base = 64 + wi * 64;
                while cur != 0 {
                    let tz = cur.trailing_zeros() as usize;
                    f(base + tz);
                    cur &= cur - 1;
                }
            }
        }
    }

    /// Converts to the legacy `u64` public summary bitmask (saturating bits
    /// `>= 63` onto bit 63 strictly for public [`super::TaintSummary`] fields).
    #[inline]
    #[must_use]
    pub(super) fn to_u64_saturated(&self) -> u64 {
        if self.hi.is_some() {
            self.lo | (1u64 << 63)
        } else {
            self.lo
        }
    }
}

/// Unbounded canonical multi-owner captured-parameter map (`owner_nid -> ParamMask`),
/// stored sorted by `owner_nid` with zero allocation when empty (`R6-R9-U4`).
#[derive(Clone, Debug, Default, PartialEq, Eq, Hash)]
pub(super) struct OuterCaptures {
    entries: Option<Box<[(u32, ParamMask)]>>,
}

impl OuterCaptures {
    pub(super) const EMPTY: Self = Self { entries: None };

    #[inline]
    #[must_use]
    pub(super) fn is_empty(&self) -> bool {
        self.entries.is_none()
    }

    #[inline]
    #[must_use]
    pub(super) fn entries(&self) -> &[(u32, ParamMask)] {
        self.entries.as_deref().unwrap_or(&[])
    }

    #[inline]
    #[must_use]
    pub(super) fn single(owner: u32, mask: ParamMask) -> Self {
        if mask.is_empty() {
            Self::EMPTY
        } else {
            Self {
                entries: Some(Box::new([(owner, mask)])),
            }
        }
    }

    #[must_use]
    pub(super) fn mask_for_owner(&self, owner: u32) -> Option<&ParamMask> {
        let slice = self.entries();
        let idx = slice.binary_search_by_key(&owner, |&(o, _)| o).ok()?;
        Some(&slice[idx].1)
    }

    #[must_use]
    pub(super) fn add_owner(&self, owner: u32, mask: &ParamMask) -> Self {
        if mask.is_empty() {
            return self.clone();
        }
        let slice = self.entries();
        match slice.binary_search_by_key(&owner, |&(o, _)| o) {
            Ok(idx) => {
                let merged = slice[idx].1.union(mask);
                if merged == slice[idx].1 {
                    return self.clone();
                }
                let mut vec = slice.to_vec();
                vec[idx].1 = merged;
                Self {
                    entries: Some(vec.into_boxed_slice()),
                }
            }
            Err(idx) => {
                let mut vec = Vec::with_capacity(slice.len() + 1);
                vec.extend_from_slice(&slice[..idx]);
                vec.push((owner, mask.clone()));
                vec.extend_from_slice(&slice[idx..]);
                Self {
                    entries: Some(vec.into_boxed_slice()),
                }
            }
        }
    }

    #[must_use]
    pub(super) fn join(&self, other: &Self) -> Self {
        if self.is_empty() {
            return other.clone();
        }
        if other.is_empty() {
            return self.clone();
        }
        let a = self.entries();
        let b = other.entries();
        let mut out = Vec::with_capacity(a.len() + b.len());
        let (mut i, mut j) = (0usize, 0usize);
        while i < a.len() && j < b.len() {
            match a[i].0.cmp(&b[j].0) {
                std::cmp::Ordering::Less => {
                    out.push(a[i].clone());
                    i += 1;
                }
                std::cmp::Ordering::Greater => {
                    out.push(b[j].clone());
                    j += 1;
                }
                std::cmp::Ordering::Equal => {
                    out.push((a[i].0, a[i].1.union(&b[j].1)));
                    i += 1;
                    j += 1;
                }
            }
        }
        out.extend_from_slice(&a[i..]);
        out.extend_from_slice(&b[j..]);
        Self {
            entries: Some(out.into_boxed_slice()),
        }
    }

    /// Splits captured entries belonging to `caller` into a local [`ParamMask`]
    /// while preserving all remaining outer owners.
    #[must_use]
    pub(super) fn split_for_caller(&self, caller: Option<u32>) -> (ParamMask, Self) {
        let Some(c) = caller else {
            return (ParamMask::EMPTY, self.clone());
        };
        let slice = self.entries();
        let Ok(idx) = slice.binary_search_by_key(&c, |&(o, _)| o) else {
            return (ParamMask::EMPTY, self.clone());
        };
        let matched = slice[idx].1.clone();
        let rem = if slice.len() == 1 {
            Self::EMPTY
        } else {
            let mut vec = Vec::with_capacity(slice.len() - 1);
            vec.extend_from_slice(&slice[..idx]);
            vec.extend_from_slice(&slice[idx + 1..]);
            Self {
                entries: Some(vec.into_boxed_slice()),
            }
        };
        (matched, rem)
    }

    #[must_use]
    pub(super) fn without_owner(&self, owner: u32) -> Self {
        self.split_for_caller(Some(owner)).1
    }
}

#[cfg(test)]
mod tests {
    use super::{OuterCaptures, ParamMask};

    #[test]
    fn param_mask_exact_across_word_boundaries() {
        let mut m = ParamMask::EMPTY;
        assert!(m.is_empty());
        assert!(!m.contains(0));
        assert!(!m.contains(64));

        let b0 = ParamMask::single(0);
        let b63 = ParamMask::single(63);
        let b64 = ParamMask::single(64);
        let b130 = ParamMask::single(130);
        assert!(m.union_assign(&b0));
        assert!(!m.union_assign(&b0));
        assert!(m.union_assign(&b63));
        assert!(m.union_assign(&b64));
        assert!(!m.union_assign(&b64));
        assert!(m.union_assign(&b130));
        assert!(m.contains(0) && m.contains(63) && m.contains(64) && m.contains(130));
        assert!(!m.contains(62) && !m.contains(65) && !m.contains(129));
        assert_eq!(m.to_u64_saturated(), 1u64 | (1u64 << 63));

        let mut bits = Vec::new();
        m.for_each_bit(|b| bits.push(b));
        assert_eq!(bits, vec![0, 63, 64, 130]);

        let u = b0.union(&b63);
        assert_eq!(u.to_u64_saturated(), 1u64 | (1u64 << 63));
        assert_eq!(ParamMask::EMPTY.union(&b64), b64);
        assert_eq!(b64.union(&ParamMask::EMPTY), b64);
        let u2 = b64.union(&b130);
        assert!(u2.contains(64) && u2.contains(130) && !u2.contains(0));
    }

    #[test]
    fn outer_captures_unbounded_owners_and_split() {
        let mut cap = OuterCaptures::EMPTY;
        assert!(cap.is_empty());
        assert_eq!(
            OuterCaptures::single(1, ParamMask::EMPTY),
            OuterCaptures::EMPTY
        );
        for owner in [5u32, 1, 9, 3, 7, 2] {
            cap = cap.add_owner(owner, &ParamMask::single(owner as usize));
        }
        assert_eq!(cap.entries().len(), 6);
        assert_eq!(cap.add_owner(3, &ParamMask::EMPTY), cap);
        assert_eq!(cap.add_owner(3, &ParamMask::single(3)), cap);
        let cap2 = cap.add_owner(3, &ParamMask::single(70));
        assert!(cap2.mask_for_owner(3).is_some_and(|m| m.contains(70)));
        assert_eq!(cap2.join(&cap2), cap2);
        assert_eq!(OuterCaptures::EMPTY.join(&cap2), cap2);
        assert_eq!(cap2.join(&OuterCaptures::EMPTY), cap2);

        let other =
            OuterCaptures::single(4, ParamMask::single(4)).add_owner(9, &ParamMask::single(90));
        let merged = cap2.join(&other);
        assert_eq!(merged.entries().len(), 7);
        assert!(
            merged
                .mask_for_owner(9)
                .is_some_and(|m| m.contains(9) && m.contains(90))
        );

        let (m, rem) = merged.split_for_caller(Some(3));
        assert!(m.contains(3) && m.contains(70));
        assert!(rem.mask_for_owner(3).is_none());
        assert_eq!(rem.entries().len(), 6);
        assert_eq!(merged.without_owner(3), rem);
        assert_eq!(
            merged.split_for_caller(None),
            (ParamMask::EMPTY, merged.clone())
        );
        assert_eq!(
            merged.split_for_caller(Some(99)),
            (ParamMask::EMPTY, merged.clone())
        );
        let single = OuterCaptures::single(11, ParamMask::single(0));
        assert_eq!(single.without_owner(11), OuterCaptures::EMPTY);
    }
}
