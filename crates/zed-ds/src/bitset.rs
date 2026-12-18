//! Dense word-parallel [`BitSet`] with deterministic ascending iteration.
//!
//! Stores 64 membership bits per `u64` word, giving `O(1)` point operations and
//! `O(words)` (`n / 64`) bulk union, intersection, difference, and subset checks.

/// Dense bit set backed by `Vec<u64>`.
#[derive(Clone, Debug, Default)]
pub struct BitSet {
    words: Vec<u64>,
}

impl PartialEq for BitSet {
    fn eq(&self, other: &Self) -> bool {
        self.trimmed_words() == other.trimmed_words()
    }
}

impl Eq for BitSet {}

impl BitSet {
    /// Creates an empty bit set.
    #[must_use]
    pub const fn new() -> Self {
        Self { words: Vec::new() }
    }

    /// Creates an empty bit set pre-allocated to hold bit indices `0..bits`.
    #[must_use]
    pub fn with_capacity(bits: usize) -> Self {
        Self {
            words: Vec::with_capacity(bits.div_ceil(64)),
        }
    }

    /// Inserts `bit`, returning `true` if it was not previously present.
    pub fn insert(&mut self, bit: usize) -> bool {
        let word_idx = bit >> 6;
        let mask = 1u64 << (bit & 63);
        if word_idx >= self.words.len() {
            self.words.resize(word_idx + 1, 0);
        }
        let word = &mut self.words[word_idx];
        let fresh = (*word & mask) == 0;
        *word |= mask;
        fresh
    }

    /// Removes `bit`, returning `true` if it was previously present.
    pub fn remove(&mut self, bit: usize) -> bool {
        let word_idx = bit >> 6;
        let Some(word) = self.words.get_mut(word_idx) else {
            return false;
        };
        let mask = 1u64 << (bit & 63);
        let existed = (*word & mask) != 0;
        *word &= !mask;
        existed
    }

    /// Returns `true` when `bit` is present in the set.
    #[must_use]
    pub fn contains(&self, bit: usize) -> bool {
        let word_idx = bit >> 6;
        self.words
            .get(word_idx)
            .is_some_and(|&w| (w & (1u64 << (bit & 63))) != 0)
    }

    /// Clears all bits in `O(1)` while retaining allocated word capacity.
    pub fn clear(&mut self) {
        self.words.clear();
    }

    /// Returns the number of set bits (`O(words)` hardware `popcnt`).
    #[must_use]
    pub fn count_ones(&self) -> usize {
        self.words.iter().map(|w| w.count_ones() as usize).sum()
    }

    /// Returns `true` when no bits are set.
    #[must_use]
    pub fn is_empty(&self) -> bool {
        self.words.iter().all(|&w| w == 0)
    }

    /// Computes `self |= other` word-by-word, returning `true` if any bit changed.
    #[inline]
    pub fn union_with(&mut self, other: &Self) -> bool {
        let rhs = other.trimmed_words();
        if rhs.len() > self.words.len() {
            self.words.resize(rhs.len(), 0);
        }
        let mut diff = 0u64;
        for (dst, &src) in self.words.iter_mut().zip(rhs.iter()) {
            let prev = *dst;
            let next = prev | src;
            diff |= prev ^ next;
            *dst = next;
        }
        diff != 0
    }

    /// Computes `self &= other` word-by-word, returning `true` if any bit changed.
    #[inline]
    pub fn intersect_with(&mut self, other: &Self) -> bool {
        let common = self.words.len().min(other.words.len());
        let mut diff = 0u64;
        for (dst, &src) in self.words[..common]
            .iter_mut()
            .zip(other.words[..common].iter())
        {
            let prev = *dst;
            let next = prev & src;
            diff |= prev ^ next;
            *dst = next;
        }
        if self.words.len() > common {
            for &tail in &self.words[common..] {
                diff |= tail;
            }
            self.words.truncate(common);
        }
        diff != 0
    }

    /// Computes `self &= !other` word-by-word, returning `true` if any bit changed.
    #[inline]
    pub fn difference_with(&mut self, other: &Self) -> bool {
        let mut diff = 0u64;
        for (dst, &src) in self.words.iter_mut().zip(other.words.iter()) {
            let prev = *dst;
            let next = prev & !src;
            diff |= prev ^ next;
            *dst = next;
        }
        diff != 0
    }

    /// Returns `true` when every set bit in `self` is also set in `other`.
    #[must_use]
    #[inline]
    pub fn is_subset(&self, other: &Self) -> bool {
        let lhs = self.trimmed_words();
        if lhs.len() > other.words.len() {
            return false;
        }
        lhs.iter()
            .zip(other.words.iter())
            .all(|(&a, &b)| (a & !b) == 0)
    }

    /// Returns `true` when `self` and `other` share no set bits.
    #[must_use]
    pub fn is_disjoint(&self, other: &Self) -> bool {
        self.words
            .iter()
            .zip(other.words.iter())
            .all(|(&a, &b)| (a & b) == 0)
    }

    /// Iterates over all set bit indices in deterministic ascending order.
    #[must_use]
    pub fn ones(&self) -> BitSetOnes<'_> {
        let first_word = self.words.first().copied().unwrap_or(0);
        BitSetOnes {
            words: &self.words,
            word_idx: 0,
            current: first_word,
        }
    }

    fn trimmed_words(&self) -> &[u64] {
        let mut end = self.words.len();
        while end > 0 && self.words[end - 1] == 0 {
            end -= 1;
        }
        &self.words[..end]
    }
}

/// Deterministic ascending iterator over set bit indices of a [`BitSet`].
#[derive(Clone, Debug)]
pub struct BitSetOnes<'a> {
    words: &'a [u64],
    word_idx: usize,
    current: u64,
}

impl Iterator for BitSetOnes<'_> {
    type Item = usize;

    #[inline]
    fn next(&mut self) -> Option<usize> {
        while self.current == 0 {
            self.word_idx += 1;
            if self.word_idx >= self.words.len() {
                return None;
            }
            self.current = self.words[self.word_idx];
        }
        let tz = self.current.trailing_zeros() as usize;
        self.current &= self.current - 1;
        Some((self.word_idx << 6) | tz)
    }
}
