//! Multi-attribute Worst-Case Optimal Leapfrog Triejoin over sorted [`Seq`]
//! tuple relations (100% iterative, 100% safe Rust).
//!
//! Supports arbitrary multi-way equi-joins (including cyclic triangle queries
//! `R(a, b) ⋈ S(b, c) ⋈ T(a, c)`, star joins, and chain joins) using `O(log n)`
//! prefix-bounded binary search over persistent `WB(3, 2)` [`Seq`] relations.

use std::cmp::Ordering;

use thiserror::Error;

use crate::pam_monoid::SizeOnly;
use crate::pam_node::{node_ref, node_size};
use crate::seq::Seq;
use crate::seq_order::{OrderTag, SeqError};

/// Errors returned by [`TrieRelation`] construction and [`leapfrog_triejoin`].
#[derive(Clone, Debug, PartialEq, Eq, Error)]
pub enum TrieJoinError {
    /// Underlying [`Seq`] construction or ordering error.
    #[error("triejoin sequence error: {0}")]
    Seq(#[from] SeqError),
    /// A relation schema was empty, unsorted, contained duplicate variables, or
    /// referenced a variable `>= num_vars`.
    #[error("invalid triejoin relation schema")]
    InvalidSchema,
    /// A tuple's arity did not match its relation's schema length.
    #[error("tuple arity {found} does not match relation arity {expected}")]
    ArityMismatch {
        /// Expected number of attributes.
        expected: usize,
        /// Actual tuple length.
        found: usize,
    },
    /// Query declared `num_vars == 0` or zero relations, or left a variable uncovered.
    #[error("triejoin query must cover every variable 0..num_vars with at least one relation")]
    UncoveredVariable {
        /// Uncovered variable index.
        var: usize,
    },
}

/// One sorted multi-attribute relation participating in a [`leapfrog_triejoin`].
///
/// Attributes are listed in strictly ascending global variable order (`vars[0] < vars[1] < ...`),
/// and tuples are stored lexicographically deduplicated in a strictly ascending [`Seq`].
#[derive(Debug)]
pub struct TrieRelation<K> {
    vars: Vec<usize>,
    tuples: Seq<Vec<K>, SizeOnly>,
}

impl<K: Ord + Clone> TrieRelation<K> {
    /// Builds a deduplicated, lexicographically sorted [`TrieRelation`] from
    /// raw tuples matching `vars`.
    ///
    /// `vars` MUST be non-empty and strictly ascending in global variable order.
    pub fn from_tuples(vars: Vec<usize>, mut rows: Vec<Vec<K>>) -> Result<Self, TrieJoinError> {
        if vars.is_empty() || vars.windows(2).any(|w| w[0] >= w[1]) {
            return Err(TrieJoinError::InvalidSchema);
        }
        let arity = vars.len();
        for row in &rows {
            if row.len() != arity {
                return Err(TrieJoinError::ArityMismatch {
                    expected: arity,
                    found: row.len(),
                });
            }
        }
        rows.sort();
        rows.dedup();
        let tuples = Seq::from_vec_with_trusted_order(rows, OrderTag::StrictlyAscending)?;
        Ok(Self { vars, tuples })
    }

    /// Returns the strictly ascending variable schema of this relation.
    #[must_use]
    pub fn vars(&self) -> &[usize] {
        &self.vars
    }

    /// Returns the number of distinct tuples stored in this relation.
    #[must_use]
    pub fn len(&self) -> u64 {
        self.tuples.len()
    }

    /// Returns `true` iff this relation contains zero tuples.
    #[must_use]
    pub fn is_empty(&self) -> bool {
        self.tuples.is_empty()
    }

    /// Returns the column position of `var` in this relation's schema, if present.
    #[must_use]
    pub fn col_of(&self, var: usize) -> Option<usize> {
        self.vars.binary_search(&var).ok()
    }
}

/// Per-relation active prefix slice `[lo, hi)` at a given trie level.
#[derive(Clone, Copy, Debug)]
struct PrefixSpan {
    lo: u64,
    hi: u64,
}

/// One active cursor participating in a single variable level's leapfrog loop.
#[derive(Clone, Copy, Debug)]
struct LevelCursor {
    rel_idx: usize,
    col: usize,
    pos: u64,
    hi: u64,
}

/// Explicit stack frame for one variable depth `var` in [`leapfrog_triejoin`].
struct TrieFrame {
    var: usize,
    cursors: Vec<LevelCursor>,
    pivot: usize,
    initialized: bool,
    saved_spans: Vec<(usize, PrefixSpan)>,
}

/// Executes an iterative Worst-Case Optimal multi-attribute Leapfrog Triejoin
/// across `relations` over variables `0..num_vars`.
///
/// Emits all satisfying assignments `[x_0, x_1, ..., x_{num_vars - 1}]` in
/// exact lexicographic order with zero native recursion.
pub fn leapfrog_triejoin<K: Ord + Clone>(
    num_vars: usize,
    relations: &[&TrieRelation<K>],
) -> Result<Vec<Vec<K>>, TrieJoinError> {
    validate_query(num_vars, relations)?;
    if relations.iter().any(|r| r.is_empty()) {
        return Ok(Vec::new());
    }
    let var_rels: Vec<Vec<(usize, usize)>> = (0..num_vars)
        .map(|v| {
            relations
                .iter()
                .enumerate()
                .filter_map(|(r_idx, r)| r.col_of(v).map(|col| (r_idx, col)))
                .collect()
        })
        .collect();
    let mut spans: Vec<PrefixSpan> = relations
        .iter()
        .map(|r| PrefixSpan { lo: 0, hi: r.len() })
        .collect();
    let mut binding: Vec<Option<K>> = vec![None; num_vars];
    let mut out: Vec<Vec<K>> = Vec::new();
    let mut stack: Vec<TrieFrame> = vec![open_level(0, &var_rels[0], &spans)];

    while let Some(frame) = stack.last_mut() {
        restore_saved_spans(&mut spans, &mut frame.saved_spans);
        let Some(matched_key) = advance_level(frame, relations) else {
            let var = frame.var;
            binding[var] = None;
            stack.pop();
            continue;
        };
        let var = frame.var;
        binding[var] = Some(matched_key.clone());
        if var + 1 == num_vars {
            let tuple: Vec<K> = binding.iter().filter_map(Clone::clone).collect();
            out.push(tuple);
            continue;
        }
        narrow_spans_for_match(frame, relations, &matched_key, &mut spans);
        let next_frame = open_level(var + 1, &var_rels[var + 1], &spans);
        stack.push(next_frame);
    }
    Ok(out)
}

fn validate_query<K: Ord + Clone>(
    num_vars: usize,
    relations: &[&TrieRelation<K>],
) -> Result<(), TrieJoinError> {
    if num_vars == 0 || relations.is_empty() {
        return Err(TrieJoinError::UncoveredVariable { var: 0 });
    }
    for rel in relations {
        if rel.vars.iter().any(|&v| v >= num_vars) {
            return Err(TrieJoinError::InvalidSchema);
        }
    }
    for v in 0..num_vars {
        if !relations.iter().any(|r| r.col_of(v).is_some()) {
            return Err(TrieJoinError::UncoveredVariable { var: v });
        }
    }
    Ok(())
}

fn open_level(var: usize, rel_cols: &[(usize, usize)], spans: &[PrefixSpan]) -> TrieFrame {
    let cursors = rel_cols
        .iter()
        .map(|&(rel_idx, col)| LevelCursor {
            rel_idx,
            col,
            pos: spans[rel_idx].lo,
            hi: spans[rel_idx].hi,
        })
        .collect();
    TrieFrame {
        var,
        cursors,
        pivot: 0,
        initialized: false,
        saved_spans: Vec::new(),
    }
}

fn restore_saved_spans(spans: &mut [PrefixSpan], saved: &mut Vec<(usize, PrefixSpan)>) {
    for (rel_idx, prev) in saved.drain(..) {
        spans[rel_idx] = prev;
    }
}

/// Finds the next common key across all cursors at `frame`'s variable level
/// using `O(log n)` binary search on each relation's active `[lo, hi)` slice.
fn advance_level<K: Ord + Clone>(
    frame: &mut TrieFrame,
    relations: &[&TrieRelation<K>],
) -> Option<K> {
    let k = frame.cursors.len();
    if !frame.initialized {
        sort_level_cursors(&mut frame.cursors, relations);
        frame.pivot = 0;
        frame.initialized = true;
    } else {
        let p = frame.pivot;
        let cur_key = cursor_key(&frame.cursors[p], relations)?.clone();
        let next_pos = upper_bound_col(
            &relations[frame.cursors[p].rel_idx].tuples,
            frame.cursors[p].pos,
            frame.cursors[p].hi,
            frame.cursors[p].col,
            &cur_key,
        );
        frame.cursors[p].pos = next_pos;
        if next_pos >= frame.cursors[p].hi {
            return None;
        }
        frame.pivot = (p + 1) % k;
    }
    let mut p = frame.pivot;
    let max_idx = (p + k - 1) % k;
    let mut max_key = cursor_key(&frame.cursors[max_idx], relations)?.clone();
    loop {
        let min_key = cursor_key(&frame.cursors[p], relations)?;
        if *min_key == max_key {
            frame.pivot = p;
            return Some(max_key);
        }
        let next_pos = lower_bound_col(
            &relations[frame.cursors[p].rel_idx].tuples,
            frame.cursors[p].pos,
            frame.cursors[p].hi,
            frame.cursors[p].col,
            &max_key,
        );
        frame.cursors[p].pos = next_pos;
        if next_pos >= frame.cursors[p].hi {
            return None;
        }
        max_key = cursor_key(&frame.cursors[p], relations)?.clone();
        p = (p + 1) % k;
    }
}

fn narrow_spans_for_match<K: Ord + Clone>(
    frame: &mut TrieFrame,
    relations: &[&TrieRelation<K>],
    matched_key: &K,
    spans: &mut [PrefixSpan],
) {
    frame.saved_spans.clear();
    for c in &frame.cursors {
        let hi_eq = upper_bound_col(
            &relations[c.rel_idx].tuples,
            c.pos,
            c.hi,
            c.col,
            matched_key,
        );
        frame.saved_spans.push((c.rel_idx, spans[c.rel_idx]));
        spans[c.rel_idx] = PrefixSpan {
            lo: c.pos,
            hi: hi_eq,
        };
    }
}

fn cursor_key<'a, K: Ord + Clone>(
    c: &LevelCursor,
    relations: &'a [&TrieRelation<K>],
) -> Option<&'a K> {
    let mut rem = c.pos;
    let mut cur = relations[c.rel_idx].tuples.tree.root;
    while let Some(ptr) = cur {
        let n = node_ref(ptr);
        let left_sz = node_size(n.left);
        match rem.cmp(&left_sz) {
            Ordering::Less => cur = n.left,
            Ordering::Equal => return n.val.get(c.col),
            Ordering::Greater => {
                rem -= left_sz + 1;
                cur = n.right;
            }
        }
    }
    None
}

fn sort_level_cursors<K: Ord + Clone>(cursors: &mut [LevelCursor], relations: &[&TrieRelation<K>]) {
    for i in 1..cursors.len() {
        let mut j = i;
        while j > 0 {
            let Some(ka) = cursor_key(&cursors[j - 1], relations) else {
                break;
            };
            let Some(kb) = cursor_key(&cursors[j], relations) else {
                break;
            };
            if ka > kb {
                cursors.swap(j - 1, j);
                j -= 1;
            } else {
                break;
            }
        }
    }
}

/// First rank in `[lo, hi)` where `seq[r][col] >= target` in `O(log(hi - lo))`
/// using direct `WB(3, 2)` subtree-size descent.
fn lower_bound_col<K: Ord>(
    seq: &Seq<Vec<K>, SizeOnly>,
    lo: u64,
    hi: u64,
    col: usize,
    target: &K,
) -> u64 {
    bound_col_in_slice(seq, lo, hi, col, target, false)
}

/// First rank in `[lo, hi)` where `seq[r][col] > target` in `O(log(hi - lo))`.
fn upper_bound_col<K: Ord>(
    seq: &Seq<Vec<K>, SizeOnly>,
    lo: u64,
    hi: u64,
    col: usize,
    target: &K,
) -> u64 {
    bound_col_in_slice(seq, lo, hi, col, target, true)
}

/// Binary searches `[lo, hi)` directly on the `WB(3, 2)` PAM tree in `O(log n)`
/// total node visits (without calling `nth` per step!).
fn bound_col_in_slice<K: Ord>(
    seq: &Seq<Vec<K>, SizeOnly>,
    lo: u64,
    hi: u64,
    col: usize,
    target: &K,
    include_eq: bool,
) -> u64 {
    if lo >= hi {
        return lo;
    }
    let mut base = 0u64;
    let mut cur = seq.tree.root;
    let mut ans = hi;
    while let Some(ptr) = cur {
        let n = node_ref(ptr);
        let left_sz = node_size(n.left);
        let rank = base + left_sz;
        if rank < lo {
            base = rank + 1;
            cur = n.right;
            continue;
        }
        if rank >= hi {
            cur = n.left;
            continue;
        }
        let cmp = match n.val.get(col) {
            Some(v) => v.cmp(target),
            None => Ordering::Less,
        };
        let go_right = cmp == Ordering::Less || (include_eq && cmp == Ordering::Equal);
        if go_right {
            base = rank + 1;
            cur = n.right;
        } else {
            ans = rank;
            cur = n.left;
        }
    }
    ans
}
