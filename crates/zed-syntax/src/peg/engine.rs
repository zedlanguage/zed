//! Packrat PEG execution engine with the Squirrel O(1) cycle-closing
//! left-recursion trick (left-recursion only; zero error recovery).
//!
//! Each `(rule, pos)` memo entry stores its best match, `in_rec_path`,
//! `found_left_rec`, and `memo_version` against a per-position version counter
//! `memo_version_for_pos[pos]`. Re-entering an active `(rule, pos)` closes the
//! cycle in `O(1)` by seeding a mismatch and signaling the ancestral frame to
//! expand bottom-up until match length stops strictly increasing.

use super::compile::{ClauseId, CompiledClause, CompiledPeg, PegExecError, RuleId};
use super::memo::SparseMemo;

/// Maximum rule recursion depth before returning [`PegExecError::NestingTooDeep`].
const MAX_PEG_DEPTH: u32 = 512;

/// Compact `Copy` handle for a matched rule node in [`PegTree`].
#[derive(Clone, Copy, Debug, PartialEq, Eq, PartialOrd, Ord, Hash)]
pub struct MatchId(pub u32);

/// Single matched rule node stored inside [`PegTree`].
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct MatchNode {
    /// Rule that matched.
    pub rule: RuleId,
    /// Starting byte offset in the input string.
    pub start: u32,
    /// Matched byte length.
    pub len: u32,
    children_start: u32,
    children_len: u32,
}

/// Flat arena parse DAG produced by [`PegParseResult`].
///
/// Taller left-recursive matches share shorter matches by [`MatchId`] without
/// subtree cloning or recursive `Drop` stack frames.
#[derive(Clone, Debug, Default)]
pub struct PegTree {
    nodes: Vec<MatchNode>,
    child_pool: Vec<MatchId>,
}

impl PegTree {
    /// Borrows a [`MatchNode`] by handle.
    #[must_use]
    pub fn node(&self, id: MatchId) -> Option<MatchNode> {
        self.nodes.get(id.0 as usize).copied()
    }

    /// Returns the direct child rule matches of `id` in source order.
    #[must_use]
    pub fn children(&self, id: MatchId) -> &[MatchId] {
        let Some(node) = self.node(id) else {
            return &[];
        };
        let start = node.children_start as usize;
        let end = start + node.children_len as usize;
        self.child_pool.get(start..end).unwrap_or(&[])
    }

    /// Returns the total number of allocated match nodes.
    #[must_use]
    pub fn node_count(&self) -> usize {
        self.nodes.len()
    }

    fn alloc(&mut self, rule: RuleId, start: usize, len: usize, children: &[MatchId]) -> MatchId {
        let c_start = u32::try_from(self.child_pool.len()).unwrap_or(u32::MAX);
        let c_len = u32::try_from(children.len()).unwrap_or(u32::MAX);
        self.child_pool.extend_from_slice(children);
        let id = MatchId(u32::try_from(self.nodes.len()).unwrap_or(u32::MAX));
        self.nodes.push(MatchNode {
            rule,
            start: u32::try_from(start).unwrap_or(u32::MAX),
            len: u32::try_from(len).unwrap_or(u32::MAX),
            children_start: c_start,
            children_len: c_len,
        });
        id
    }
}

/// Execution telemetry recorded during a [`CompiledPeg::parse`] run.
#[derive(Clone, Copy, Debug, Default, PartialEq, Eq)]
pub struct PegParseStats {
    /// Number of rule-body evaluations (packrat "work").
    pub rule_evals: u64,
    /// Number of `O(1)` memo cache hits (including active cycle re-entries).
    pub cache_hits: u64,
    /// Number of `O(1)` cycle-closing fixed-point seeds (`in_rec_path && unset`).
    pub cycles_closed: u64,
    /// Number of bottom-up left-recursive expansion iterations.
    pub lr_expansions: u64,
}

/// Output of executing a [`CompiledPeg`] against an input string.
#[derive(Clone, Debug)]
pub struct PegParseResult {
    /// Root match handle if the top rule matched starting at byte 0.
    pub root: Option<MatchId>,
    /// Number of input bytes consumed by `root` (`0` on mismatch).
    pub matched_len: usize,
    /// True iff `root` matched the entire input (`matched_len == input.len()`).
    pub full_match: bool,
    /// Flat arena parse DAG owning all matched nodes.
    pub tree: PegTree,
    /// Execution statistics.
    pub stats: PegParseStats,
}

const MATCH_UNSET: i32 = -2;
const MATCH_MISMATCH: i32 = -1;

/// Per-`(rule, pos)` memo entry implementing the Squirrel O(1) cycle-closing trick.
#[derive(Clone, Copy, Debug)]
pub(super) struct MemoEntry {
    /// `-2` = unset, `-1` = mismatch, `>= 0` = longest matched byte length so far.
    match_len: i32,
    /// Match node handle when `match_len >= 0`.
    node: MatchId,
    /// True while `(rule, pos)` is on the active recursion stack.
    in_rec_path: bool,
    /// Sticky flag set by a descendant frame when a left-recursive cycle closes.
    found_left_rec: bool,
    /// Value of `memo_version_for_pos[pos]` when this entry was last updated.
    memo_version: u32,
}

impl Default for MemoEntry {
    fn default() -> Self {
        Self {
            match_len: MATCH_UNSET,
            node: MatchId(0),
            in_rec_path: false,
            found_left_rec: false,
            memo_version: 0,
        }
    }
}

impl MemoEntry {
    const fn has_result(self) -> bool {
        self.match_len != MATCH_UNSET
    }

    const fn to_outcome(self) -> RuleOutcome {
        if self.match_len < 0 {
            RuleOutcome::Mismatch
        } else {
            RuleOutcome::Matched {
                len: self.match_len as usize,
                node: self.node,
            }
        }
    }

    fn set_outcome(&mut self, outcome: RuleOutcome) {
        match outcome {
            RuleOutcome::Mismatch => self.match_len = MATCH_MISMATCH,
            RuleOutcome::Matched { len, node } => {
                self.match_len = i32::try_from(len).unwrap_or(i32::MAX);
                self.node = node;
            }
        }
    }
}

#[derive(Clone, Copy, Debug)]
enum RuleOutcome {
    Mismatch,
    Matched { len: usize, node: MatchId },
}

impl RuleOutcome {
    const fn signed_len(self) -> i32 {
        match self {
            Self::Mismatch => MATCH_MISMATCH,
            Self::Matched { len, .. } => {
                if len > i32::MAX as usize {
                    i32::MAX
                } else {
                    len as i32
                }
            }
        }
    }
}

impl CompiledPeg {
    /// Parses `input` starting from `top_rule` at byte 0 using sparse rule-granularity
    /// packrat memoization with the Squirrel O(1) cycle-closing left-recursion trick.
    pub fn parse(&self, top_rule: &str, input: &str) -> Result<PegParseResult, PegExecError> {
        let Some(top_id) = self.rule_id(top_rule) else {
            return Err(PegExecError::UnknownTopRule {
                name: top_rule.to_owned(),
            });
        };
        if input.len() >= u32::MAX as usize {
            return Err(PegExecError::TableOverflow {
                rules: self.rule_count(),
                input_len: input.len(),
            });
        }

        let mut engine = PegEngine {
            grammar: self,
            input,
            bytes: input.as_bytes(),
            memo: SparseMemo::new(),
            tree: PegTree::default(),
            child_stack: Vec::new(),
            stats: PegParseStats::default(),
            depth: 0,
            depth_exceeded: false,
        };

        let outcome = engine.match_rule(top_id, 0);
        if engine.depth_exceeded {
            return Err(PegExecError::NestingTooDeep {
                limit: MAX_PEG_DEPTH,
            });
        }
        let (root, matched_len) = match outcome {
            RuleOutcome::Mismatch => (None, 0),
            RuleOutcome::Matched { len, node } => (Some(node), len),
        };
        Ok(PegParseResult {
            root,
            matched_len,
            full_match: root.is_some() && matched_len == input.len(),
            tree: engine.tree,
            stats: engine.stats,
        })
    }
}

struct PegEngine<'a> {
    grammar: &'a CompiledPeg,
    input: &'a str,
    bytes: &'a [u8],
    memo: SparseMemo,
    tree: PegTree,
    child_stack: Vec<MatchId>,
    stats: PegParseStats,
    depth: u32,
    depth_exceeded: bool,
}

impl PegEngine<'_> {
    fn match_rule(&mut self, rule: RuleId, pos: usize) -> RuleOutcome {
        if self.depth_exceeded || pos > self.bytes.len() {
            return RuleOutcome::Mismatch;
        }
        let cur_ver = self.memo.version(pos);
        if let Some(entry) = self.memo.get(pos, rule) {
            // Fast path 1 (O(1)): fresh memo hit, or cycle re-entry with a known seed.
            if entry.has_result() && (entry.in_rec_path || entry.memo_version == cur_ver) {
                self.stats.cache_hits += 1;
                return entry.to_outcome();
            }
            // Fast path 2 (O(1) cycle closing): first re-entry on active recursion path.
            if entry.in_rec_path {
                let slot = self.memo.entry_mut(pos, rule);
                slot.found_left_rec = true;
                slot.match_len = MATCH_MISMATCH;
                self.stats.cycles_closed += 1;
                return RuleOutcome::Mismatch;
            }
        }
        if self.depth >= MAX_PEG_DEPTH {
            self.depth_exceeded = true;
            return RuleOutcome::Mismatch;
        }

        self.depth += 1;
        let out = self.eval_rule_body(rule, pos);
        self.depth -= 1;
        out
    }

    fn eval_rule_body(&mut self, rule: RuleId, pos: usize) -> RuleOutcome {
        {
            // Reset any stale result from an earlier `memo_version` before evaluating.
            let slot = self.memo.entry_mut(pos, rule);
            slot.match_len = MATCH_UNSET;
            slot.found_left_rec = false;
            slot.in_rec_path = true;
        }
        let clause = self.grammar.rule_clauses[rule.0 as usize];
        loop {
            self.stats.rule_evals += 1;
            let stack_base = self.child_stack.len();
            let outcome = match self.eval_clause(clause, pos) {
                Some(end_pos) if !self.depth_exceeded => {
                    let len = end_pos - pos;
                    let node = self
                        .tree
                        .alloc(rule, pos, len, &self.child_stack[stack_base..]);
                    RuleOutcome::Matched { len, node }
                }
                _ => RuleOutcome::Mismatch,
            };
            self.child_stack.truncate(stack_base);
            if self.depth_exceeded {
                break;
            }

            let prev = *self.memo.entry_mut(pos, rule);
            if prev.has_result() && outcome.signed_len() <= prev.match_len {
                break;
            }
            let found_lr = {
                let slot = self.memo.entry_mut(pos, rule);
                slot.set_outcome(outcome);
                slot.found_left_rec
            };
            if !found_lr {
                break;
            }
            self.stats.lr_expansions += 1;
            let next_ver = self.memo.bump_version(pos);
            self.memo.entry_mut(pos, rule).memo_version = next_ver;
        }
        let was_lr = self.memo.entry_mut(pos, rule).found_left_rec;
        // Evict intermediate cycle/lookahead memo entries at `pos` once LR settles.
        let final_ver = if was_lr {
            self.memo.bump_version(pos)
        } else {
            self.memo.version(pos)
        };
        let slot = self.memo.entry_mut(pos, rule);
        slot.in_rec_path = false;
        slot.memo_version = final_ver;
        slot.to_outcome()
    }

    fn eval_clause(&mut self, clause: ClauseId, pos: usize) -> Option<usize> {
        if self.depth_exceeded {
            return None;
        }
        match self.grammar.clauses[clause.0 as usize] {
            CompiledClause::Choice { start, len } => self.eval_choice(start, len, pos),
            CompiledClause::Seq { start, len } => self.eval_seq(start, len, pos),
            CompiledClause::SepList { item, sep } => self.eval_sep_list(item, sep, pos),
            CompiledClause::ZeroOrMore(inner) => Some(self.eval_repeat(inner, pos)),
            CompiledClause::OneOrMore(inner) => {
                let first_end = self.eval_clause(inner, pos)?;
                if first_end == pos {
                    return Some(first_end);
                }
                Some(self.eval_repeat(inner, first_end))
            }
            CompiledClause::Optional(inner) => {
                let base = self.child_stack.len();
                if let Some(end) = self.eval_clause(inner, pos) {
                    Some(end)
                } else {
                    self.child_stack.truncate(base);
                    Some(pos)
                }
            }
            CompiledClause::AndPred(inner) => {
                let base = self.child_stack.len();
                let ok = self.eval_clause(inner, pos).is_some();
                self.child_stack.truncate(base);
                ok.then_some(pos)
            }
            CompiledClause::NotPred(inner) => {
                let base = self.child_stack.len();
                let ok = self.eval_clause(inner, pos).is_none();
                self.child_stack.truncate(base);
                ok.then_some(pos)
            }
            CompiledClause::RuleRef { rule, transparent } => match self.match_rule(rule, pos) {
                RuleOutcome::Mismatch => None,
                RuleOutcome::Matched { len, node } => {
                    if transparent {
                        let start = self.tree.nodes[node.0 as usize].children_start as usize;
                        let count = self.tree.nodes[node.0 as usize].children_len as usize;
                        self.child_stack
                            .extend_from_slice(&self.tree.child_pool[start..start + count]);
                    } else {
                        self.child_stack.push(node);
                    }
                    Some(pos + len)
                }
            },
            CompiledClause::Literal { start, len } => {
                let lit = &self.grammar.lit_bytes[start as usize..(start + len) as usize];
                self.bytes
                    .get(pos..pos + lit.len())
                    .is_some_and(|s| s == lit)
                    .then_some(pos + lit.len())
            }
            CompiledClause::CharClass { start, len } => {
                let ch = self.input.get(pos..)?.chars().next()?;
                let ranges = &self.grammar.char_ranges[start as usize..(start + len) as usize];
                ranges
                    .iter()
                    .any(|&(lo, hi)| ch >= lo && ch <= hi)
                    .then_some(pos + ch.len_utf8())
            }
            CompiledClause::Any => {
                let ch = self.input.get(pos..)?.chars().next()?;
                Some(pos + ch.len_utf8())
            }
        }
    }

    fn eval_choice(&mut self, start: u32, len: u32, pos: usize) -> Option<usize> {
        let base = self.child_stack.len();
        for i in start as usize..(start + len) as usize {
            let child = self.grammar.children[i];
            if let Some(end) = self.eval_clause(child, pos) {
                return Some(end);
            }
            self.child_stack.truncate(base);
        }
        None
    }

    fn eval_seq(&mut self, start: u32, len: u32, pos: usize) -> Option<usize> {
        let base = self.child_stack.len();
        let mut cur = pos;
        for i in start as usize..(start + len) as usize {
            let child = self.grammar.children[i];
            let Some(next) = self.eval_clause(child, cur) else {
                self.child_stack.truncate(base);
                return None;
            };
            cur = next;
        }
        Some(cur)
    }

    fn eval_sep_list(&mut self, item: ClauseId, sep: ClauseId, pos: usize) -> Option<usize> {
        let mut cur = self.eval_clause(item, pos)?;
        loop {
            let base = self.child_stack.len();
            let Some(after_sep) = self.eval_clause(sep, cur) else {
                self.child_stack.truncate(base);
                break;
            };
            let Some(after_item) = self.eval_clause(item, after_sep) else {
                self.child_stack.truncate(base);
                break;
            };
            if after_item == cur {
                self.child_stack.truncate(base);
                break;
            }
            cur = after_item;
        }
        Some(cur)
    }

    fn eval_repeat(&mut self, inner: ClauseId, mut cur: usize) -> usize {
        loop {
            let base = self.child_stack.len();
            let Some(next) = self.eval_clause(inner, cur) else {
                self.child_stack.truncate(base);
                break;
            };
            // Guard against zero-length loops (paper §3).
            if next == cur {
                self.child_stack.truncate(base);
                break;
            }
            cur = next;
        }
        cur
    }
}
