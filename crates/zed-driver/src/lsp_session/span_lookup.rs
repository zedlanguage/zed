//! Strictly `O(M log M)` sweep-line elementary-interval index with exact,
//! cutoff-free `O(log M)` zero-allocation span lookup (`super::features`).

#![forbid(unsafe_code)]

use std::cmp::Reverse;
use std::collections::BTreeSet;

use super::features::SpanFactEntry;

/// Precomputed elementary-interval index over [`SpanFactEntry`] records.
///
/// Built once per unit compilation in `O(M log M)` time and queried in
/// strictly `O(log M)` worst-case time with zero heap allocations and zero
/// arbitrary nesting cutoffs. Matches [`super::features::lookup_span_at`]
/// identically for every `byte_offset: u32`.
#[derive(Clone, Debug, Default, PartialEq, Eq)]
pub struct SpanLookupIndex {
    entries: Vec<SpanFactEntry>,
    segments: Vec<(u64, Option<usize>)>,
}

impl SpanLookupIndex {
    /// Builds a [`SpanLookupIndex`] from `entries` in `O(M log M)` time.
    #[must_use]
    pub fn build(entries: Vec<SpanFactEntry>) -> Self {
        let mut events: Vec<(u64, bool, usize)> = Vec::with_capacity(entries.len() * 2);
        for (idx, e) in entries.iter().enumerate() {
            if e.start_byte <= e.end_byte {
                events.push((u64::from(e.start_byte), true, idx));
                events.push((u64::from(e.end_byte) + 1, false, idx));
            }
        }
        events.sort_unstable_by_key(|&(pos, _, _)| pos);

        let mut active: BTreeSet<(u32, bool, Reverse<usize>)> = BTreeSet::new();
        let mut segments: Vec<(u64, Option<usize>)> = Vec::new();
        let mut i = 0usize;
        while i < events.len() {
            let pos = events[i].0;
            while i < events.len() && events[i].0 == pos {
                let (_, is_add, idx) = events[i];
                let e = &entries[idx];
                let key = (
                    e.end_byte.saturating_sub(e.start_byte),
                    e.is_def,
                    Reverse(idx),
                );
                if is_add {
                    active.insert(key);
                } else {
                    active.remove(&key);
                }
                i += 1;
            }
            let winner = active.first().map(|&(_, _, Reverse(idx))| idx);
            if segments.last().is_none_or(|&(_, prev)| prev != winner) {
                segments.push((pos, winner));
            }
        }
        Self { entries, segments }
    }

    /// Locates the narrowest [`SpanFactEntry`] covering `byte_offset` in
    /// strictly `O(log M)` worst-case time with zero heap allocations.
    #[must_use]
    pub fn lookup(&self, byte_offset: u32) -> Option<&SpanFactEntry> {
        let off = u64::from(byte_offset);
        let pos = self.segments.partition_point(|&(start, _)| start <= off);
        let idx = pos.checked_sub(1).and_then(|i| self.segments[i].1)?;
        self.entries.get(idx)
    }

    /// Borrows the underlying sorted [`SpanFactEntry`] slice.
    #[must_use]
    pub fn entries(&self) -> &[SpanFactEntry] {
        &self.entries
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::lsp_session::features::lookup_span_at;

    fn mk_entry(start: u32, end: u32, name: &str, is_def: bool) -> SpanFactEntry {
        SpanFactEntry {
            start_byte: start,
            end_byte: end,
            line: 0,
            col: start as usize,
            name: name.to_owned(),
            kind: "local",
            inferred_type: Some("int".to_owned()),
            failure_atoms: Vec::new(),
            def_line: 0,
            def_col: 0,
            def_start_byte: start,
            def_end_byte: end,
            is_def,
            foreign_abi: None,
        }
    }

    #[test]
    fn span_lookup_index_handles_deep_nesting_beyond_16_and_matches_exact_scan() {
        let mut entries = vec![mk_entry(0, 500, "outer_decl", true)];
        for i in 0u32..40 {
            let s = 10 + i * 10;
            entries.push(mk_entry(s, s + 4, &format!("inner_{i}"), false));
        }
        // Tie-break checks: same span ref beats def; equal-len equal-is_def picks higher index.
        entries.push(mk_entry(420, 424, "tie_def", true));
        entries.push(mk_entry(420, 424, "tie_ref_a", false));
        entries.push(mk_entry(420, 424, "tie_ref_b", false));
        // u32::MAX endpoint safety.
        entries.push(mk_entry(u32::MAX - 1, u32::MAX, "max_end", false));

        let idx = SpanLookupIndex::build(entries.clone());
        assert_eq!(idx.entries().len(), entries.len());

        // Offset 450 is inside `outer_decl` AFTER 40 narrower inner spans (> 16 cutoff!).
        let got_outer = idx.lookup(450).expect("outer_decl");
        assert_eq!(got_outer.name, "outer_decl");
        assert_eq!(
            lookup_span_at(&entries, 450).map(|e| e.name.as_str()),
            Some("outer_decl")
        );

        // Tie-break verification at 422.
        assert_eq!(idx.lookup(422).map(|e| e.name.as_str()), Some("tie_ref_b"));
        assert_eq!(
            idx.lookup(u32::MAX).map(|e| e.name.as_str()),
            Some("max_end")
        );
        assert!(idx.lookup(600).is_none());

        // Exhaustive differential parity across all offsets 0..=520.
        for off in 0u32..=520 {
            assert_eq!(
                idx.lookup(off).map(|e| e.name.as_str()),
                lookup_span_at(&entries, off).map(|e| e.name.as_str()),
                "mismatch at byte_offset={off}"
            );
        }
    }
}
