//! `O(L)` Mersenne-prime rolling prefix hashes and single-slip edit checks.
//!
//! Computes exact polynomial hashes modulo `2^61 - 1` so every single-character
//! deletion hash and adjacent-character transposition hash is derived in `O(1)`
//! arithmetic per index after one `O(L)` pass over a string's Unicode scalars.

const MOD: u64 = (1u64 << 61) - 1;
const BASE: u64 = 0x0003_a7f5_9c2b_4d13;
const STACK_CAP: usize = 65;

const fn add_mod(a: u64, b: u64) -> u64 {
    let sum = a + b;
    if sum >= MOD { sum - MOD } else { sum }
}

const fn sub_mod(a: u64, b: u64) -> u64 {
    if a >= b { a - b } else { a + MOD - b }
}

const fn mul_mod(a: u64, b: u64) -> u64 {
    let prod = (a as u128) * (b as u128);
    let hi = (prod >> 61) as u64;
    let lo = (prod & (MOD as u128)) as u64;
    let res = hi + lo;
    if res >= MOD { res - MOD } else { res }
}

const fn build_pow_table() -> [u64; STACK_CAP] {
    let mut table = [1u64; STACK_CAP];
    let mut i = 1;
    while i < STACK_CAP {
        table[i] = mul_mod(table[i - 1], BASE);
        i += 1;
    }
    table
}

const POW_TABLE: [u64; STACK_CAP] = build_pow_table();

#[inline]
const fn char_val(c: char) -> u64 {
    (c as u64) + 1
}

struct HashBuf {
    len: usize,
    stack: [u64; STACK_CAP],
    heap: Vec<u64>,
}

impl HashBuf {
    fn from_stack(len: usize, stack: [u64; STACK_CAP]) -> Self {
        Self {
            len,
            stack,
            heap: Vec::new(),
        }
    }

    fn from_heap(heap: Vec<u64>) -> Self {
        Self {
            len: heap.len(),
            stack: [0u64; STACK_CAP],
            heap,
        }
    }

    fn as_slice(&self) -> &[u64] {
        if self.heap.is_empty() {
            &self.stack[..self.len]
        } else {
            self.heap.as_slice()
        }
    }
}

/// Precomputed rolling prefix hashes over a string's Unicode scalars.
///
/// Identifiers up to 64 scalars use stack storage with zero heap allocations;
/// longer strings fall back to `O(L)` heap vectors.
pub(crate) struct PrefixHash {
    len: usize,
    pref: HashBuf,
    vals: HashBuf,
    extra_pow: Vec<u64>,
}

impl PrefixHash {
    /// Builds prefix hashes in a single `O(L)` pass over `text.chars()`.
    pub(crate) fn new(text: &str) -> Self {
        let mut pref_stack = [0u64; STACK_CAP];
        let mut vals_stack = [0u64; STACK_CAP];
        let mut count = 0usize;
        let mut chars = text.chars();

        while let Some(c) = chars.next() {
            let v = char_val(c);
            if count < STACK_CAP - 1 {
                vals_stack[count] = v;
                pref_stack[count + 1] = add_mod(mul_mod(pref_stack[count], BASE), v);
                count += 1;
            } else {
                return Self::build_heap(pref_stack, vals_stack, count, v, chars);
            }
        }

        Self {
            len: count,
            pref: HashBuf::from_stack(count + 1, pref_stack),
            vals: HashBuf::from_stack(count, vals_stack),
            extra_pow: Vec::new(),
        }
    }

    fn build_heap(
        pref_stack: [u64; STACK_CAP],
        vals_stack: [u64; STACK_CAP],
        initial_count: usize,
        first_extra: u64,
        rest: std::str::Chars<'_>,
    ) -> Self {
        let est = initial_count + 1 + rest.as_str().len();
        let mut pref = Vec::with_capacity(est + 1);
        pref.extend_from_slice(&pref_stack[..=initial_count]);
        let mut vals = Vec::with_capacity(est);
        vals.extend_from_slice(&vals_stack[..initial_count]);

        let mut prev = pref_stack[initial_count];
        vals.push(first_extra);
        prev = add_mod(mul_mod(prev, BASE), first_extra);
        pref.push(prev);

        for c in rest {
            let v = char_val(c);
            vals.push(v);
            prev = add_mod(mul_mod(prev, BASE), v);
            pref.push(prev);
        }

        let len = vals.len();
        let mut extra_pow = Vec::with_capacity(len + 1);
        extra_pow.extend_from_slice(&POW_TABLE);
        let mut p = POW_TABLE[STACK_CAP - 1];
        while extra_pow.len() <= len {
            p = mul_mod(p, BASE);
            extra_pow.push(p);
        }

        Self {
            len,
            pref: HashBuf::from_heap(pref),
            vals: HashBuf::from_heap(vals),
            extra_pow,
        }
    }

    #[inline]
    pub(crate) fn char_len(&self) -> usize {
        self.len
    }

    #[inline]
    pub(crate) fn char_val_at(&self, index: usize) -> u64 {
        self.vals.as_slice()[index]
    }

    #[inline]
    pub(crate) fn full_hash(&self) -> u64 {
        self.pref.as_slice()[self.len]
    }

    /// Hash of the string with the scalar at `index` removed (`0 <= index < len`).
    #[inline]
    pub(crate) fn delete_at(&self, index: usize) -> u64 {
        let pref = self.pref.as_slice();
        let rlen = self.len - 1 - index;
        let p_right = self.pow(rlen);
        let right = sub_mod(pref[self.len], mul_mod(pref[index + 1], p_right));
        add_mod(mul_mod(pref[index], p_right), right)
    }

    /// Hash of the string with adjacent scalars `(index, index + 1)` swapped.
    #[inline]
    pub(crate) fn swap_adjacent(&self, index: usize) -> u64 {
        let vals = self.vals.as_slice();
        let v0 = vals[index];
        let v1 = vals[index + 1];
        if v0 == v1 {
            return self.full_hash();
        }
        let p_hi = self.pow(self.len - 1 - index);
        let p_lo = self.pow(self.len - 2 - index);
        let delta_v = sub_mod(v1, v0);
        let delta_p = sub_mod(p_hi, p_lo);
        add_mod(self.full_hash(), mul_mod(delta_v, delta_p))
    }

    #[inline]
    fn pow(&self, exp: usize) -> u64 {
        if exp < STACK_CAP {
            POW_TABLE[exp]
        } else {
            self.extra_pow[exp]
        }
    }
}

/// Computes `(folded_char_len, hash)` after dropping `'_'` and Unicode lowercasing.
pub(crate) fn hash_folded(text: &str) -> (u32, u64) {
    let mut hash = 0u64;
    let mut count = 0u32;
    for c in text
        .chars()
        .filter(|&c| c != '_')
        .flat_map(char::to_lowercase)
    {
        hash = add_mod(mul_mod(hash, BASE), char_val(c));
        count = count.saturating_add(1);
    }
    (count, hash)
}

/// Returns `Some(0)` if `a == b`, `Some(1)` if `a` and `b` differ by a single
/// insertion, deletion, substitution, or adjacent transposition of Unicode
/// scalars, or `None` if their OSA edit distance exceeds `1`.
#[must_use]
pub fn osa_distance_le_one(a: &str, b: &str) -> Option<u8> {
    if a == b {
        return Some(0);
    }
    let mut ia = a.chars();
    let mut ib = b.chars();
    loop {
        match (ia.next(), ib.next()) {
            (Some(ca), Some(cb)) if ca == cb => continue,
            (Some(ca), Some(cb)) => {
                let rem_a = ia.as_str();
                let rem_b = ib.as_str();
                if rem_a == rem_b {
                    return Some(1);
                }
                if rem_a.strip_prefix(cb).is_some_and(|tail| tail == rem_b) {
                    return Some(1);
                }
                if rem_b.strip_prefix(ca).is_some_and(|tail| tail == rem_a) {
                    return Some(1);
                }
                if let (Some(tail_a), Some(tail_b)) =
                    (rem_a.strip_prefix(cb), rem_b.strip_prefix(ca))
                    && tail_a == tail_b
                {
                    return Some(1);
                }
                return None;
            }
            (Some(_), None) => return ia.next().is_none().then_some(1),
            (None, Some(_)) => return ib.next().is_none().then_some(1),
            (None, None) => return Some(0),
        }
    }
}

/// Returns `true` when `a` and `b` match after dropping `'_'` and lowercasing
/// every Unicode scalar.
#[must_use]
pub fn matches_folded(a: &str, b: &str) -> bool {
    let ia = a.chars().filter(|&c| c != '_').flat_map(char::to_lowercase);
    let ib = b.chars().filter(|&c| c != '_').flat_map(char::to_lowercase);
    ia.eq(ib)
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn prefix_hash_deletions_and_swaps_match_direct_hashes_short_and_long() {
        let samples = [
            "a".to_owned(),
            "ab".to_owned(),
            "hello_world".to_owned(),
            "café_αβγ_🦀".to_owned(),
            (0..120)
                .map(|i| char::from(b'a' + (i % 26) as u8))
                .collect::<String>(),
        ];

        for sample in &samples {
            let ph = PrefixHash::new(sample);
            let chars: Vec<char> = sample.chars().collect();
            assert_eq!(ph.char_len(), chars.len());

            for i in 0..chars.len() {
                let mut deleted = String::new();
                for (j, &c) in chars.iter().enumerate() {
                    if j != i {
                        deleted.push(c);
                    }
                }
                assert_eq!(ph.delete_at(i), PrefixHash::new(&deleted).full_hash());
            }

            for i in 0..chars.len().saturating_sub(1) {
                let mut swapped = chars.clone();
                swapped.swap(i, i + 1);
                let s: String = swapped.into_iter().collect();
                assert_eq!(ph.swap_adjacent(i), PrefixHash::new(&s).full_hash());
            }
        }
    }

    #[test]
    fn prefix_hash_swap_equal_adjacent_chars_is_identity() {
        let ph = PrefixHash::new("aabb");
        assert_eq!(ph.swap_adjacent(0), ph.full_hash());
        assert_eq!(ph.swap_adjacent(2), ph.full_hash());
    }

    #[test]
    fn osa_distance_le_one_and_matches_folded_cover_all_edit_kinds() {
        assert_eq!(osa_distance_le_one("", ""), Some(0));
        assert_eq!(osa_distance_le_one("abc", "abc"), Some(0));
        assert_eq!(osa_distance_le_one("", "a"), Some(1));
        assert_eq!(osa_distance_le_one("a", ""), Some(1));
        assert_eq!(osa_distance_le_one("", "ab"), None);
        assert_eq!(osa_distance_le_one("ab", ""), None);
        assert_eq!(osa_distance_le_one("cat", "bat"), Some(1));
        assert_eq!(osa_distance_le_one("cat", "cart"), Some(1));
        assert_eq!(osa_distance_le_one("cart", "cat"), Some(1));
        assert_eq!(osa_distance_le_one("form", "from"), Some(1));
        assert_eq!(osa_distance_le_one("café", "cafe"), Some(1));
        assert_eq!(osa_distance_le_one("αβγ", "αγβ"), Some(1));
        assert_eq!(osa_distance_le_one("abc", "cba"), None);
        assert_eq!(osa_distance_le_one("abcd", "badc"), None);

        assert!(matches_folded("myVar", "my_var"));
        assert!(matches_folded("HTTP_Status", "httpstatus"));
        assert!(!matches_folded("myVar", "my_var2"));
        assert_eq!(hash_folded("myVar"), hash_folded("my_var"));
    }
}
