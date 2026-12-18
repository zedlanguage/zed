//! Compile-time staging bridge compiling a user [`UserGrammarSpec`] under
//! explicit [`StageLimits`] (`W`, `M`) into specialized parser & printer
//! [`ZirModule`] plans, verified [`CompiledUserGrammar`] tables, and canonical
//! α-invariant / declaration-order-invariant BLAKE3 digests.

#![forbid(unsafe_code)]

mod digest;
mod lower;
mod lower_emit;
mod lower_scan;
mod lower_scan_bin;
mod lower_scan_leaf;
mod lower_scan_loop;
pub mod project;
mod project_emit;

use std::collections::{BTreeMap, BTreeSet, BinaryHeap, VecDeque};

use thiserror::Error;
use zed_hash::{Digest, FastHashMap};
use zed_intern::Interner;
use zed_syntax::user_grammar::{
    CompiledUserGrammar, GrammarExecError, GrammarMode, GrammarParseError, GrammarVerifyError,
    GrammarVerifyReport, RelationalConstraint, RuleKind, UserGrammarSpec, parse_user_grammar_spec,
    verify_user_grammar,
};
use zed_zir::{FuncId, ZirError, ZirModule, alpha_hash_module, validate_module};

use crate::StageLimits;

pub use digest::{compute_combined_plan_digest, compute_spec_digest};
pub use project::{
    GrammarFieldProjection, ProjectedFieldLayout, ProjectedGrammarPlan,
    stage_user_grammar_projected, stage_user_grammar_source_projected,
};

/// Domain separation tag for staged user-grammar plan BLAKE3 digests.
pub const DOM_USER_GRAMMAR_PLAN: u8 = 0x7A;

/// Errors produced when staging a user grammar into specialized parser/printer ZIR plans.
#[derive(Clone, Debug, PartialEq, Eq, Error)]
pub enum GrammarMixError {
    /// Failed to parse user grammar source declarations.
    #[error("grammar source parse error: {0}")]
    Parse(#[from] GrammarParseError),
    /// Static bijectivity, termination, or wire-layout verification failed.
    #[error("grammar verification failed: {0}")]
    Verify(#[from] GrammarVerifyError),
    /// Runtime execution or mode error.
    #[error("grammar execution error: {0}")]
    Exec(#[from] GrammarExecError),
    /// Generated ZIR failed structural validation or hashing.
    #[error("staged grammar ZIR validation failed: {0}")]
    Zir(#[from] ZirError),
    /// Staging exceeded configured work budget `W`.
    #[error("grammar staging exceeded work limit ({used} > {limit} steps)")]
    WorkLimitExceeded {
        /// Configured work step ceiling `W`.
        limit: u64,
        /// Consumed steps when refused.
        used: u64,
    },
    /// Staging exceeded configured memory budget `M`.
    #[error("grammar staging exceeded memory limit ({used} > {limit} bytes)")]
    MemoryLimitExceeded {
        /// Configured memory byte ceiling `M`.
        limit: usize,
        /// Accounted bytes when refused.
        used: usize,
    },
}

/// Resource accounting recorded while staging a user grammar under [`StageLimits`].
#[derive(Clone, Copy, Debug, Default, PartialEq, Eq)]
pub struct GrammarStageBudget {
    /// Total abstract staging work units consumed (`<= StageLimits::work_limit`).
    pub work_used: u64,
    /// Total accounted staging bytes (`<= StageLimits::mem_limit_bytes`).
    pub mem_used_bytes: usize,
}

impl GrammarStageBudget {
    pub(crate) fn charge_work(
        &mut self,
        steps: u64,
        limits: StageLimits,
    ) -> Result<(), GrammarMixError> {
        self.work_used = self.work_used.saturating_add(steps);
        if self.work_used > limits.work_limit {
            return Err(GrammarMixError::WorkLimitExceeded {
                limit: limits.work_limit,
                used: self.work_used,
            });
        }
        Ok(())
    }

    pub(crate) fn charge_mem(
        &mut self,
        bytes: usize,
        limits: StageLimits,
    ) -> Result<(), GrammarMixError> {
        self.mem_used_bytes = self.mem_used_bytes.saturating_add(bytes);
        if self.mem_used_bytes > limits.mem_limit_bytes {
            return Err(GrammarMixError::MemoryLimitExceeded {
                limit: limits.mem_limit_bytes,
                used: self.mem_used_bytes,
            });
        }
        Ok(())
    }
}

/// Per-rule specialized staging metadata inside a [`StagedGrammarPlan`].
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct RuleStagePlan {
    /// Canonical rule name.
    pub rule_name: String,
    /// Verified rule kind.
    pub kind: RuleKind,
    /// Strict operating mode (`Text` or `Binary`).
    pub mode: GrammarMode,
    /// Specialized parser function handle inside [`StagedGrammarPlan::parser_zir`].
    pub parse_func: FuncId,
    /// Specialized canonical printer function handle inside [`StagedGrammarPlan::printer_zir`].
    pub serialize_func: FuncId,
    /// True when the rule belongs to a guarded left-recursive SCC.
    pub is_left_recursive: bool,
    /// Static fixed bit width (binary mode), if constant.
    pub fixed_bit_width: Option<u64>,
    /// Number of ASCII bytes in the rule's precomputed `first_set`.
    pub first_byte_count: u32,
}

/// Lightweight cacheable digest & plan summary stored in [`GrammarMixCache`].
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct StagedGrammarSummary {
    /// Strict mode of the grammar (`Text` or `Binary`).
    pub mode: GrammarMode,
    /// Declaration-order-invariant BLAKE3 digest of the input grammar spec.
    pub spec_digest: Digest,
    /// α-invariant BLAKE3 digest of the specialized parser `ZirModule`.
    pub parser_zir_digest: Digest,
    /// α-invariant BLAKE3 digest of the specialized printer `ZirModule`.
    pub printer_zir_digest: Digest,
    /// Combined plan digest binding mode, spec, parser ZIR, and printer ZIR.
    pub combined_digest: Digest,
    /// Number of compiled rules.
    pub rule_count: usize,
    /// Number of parser ZIR nodes emitted.
    pub parser_node_count: usize,
    /// Number of printer ZIR nodes emitted.
    pub printer_node_count: usize,
    /// Consumed staging budget.
    pub budget: GrammarStageBudget,
}

/// Full output of [`stage_user_grammar`]: verified executable grammar, validated
/// specialized parser/printer `ZirModule`s, relational constraints, and digests.
#[derive(Clone, Debug)]
pub struct StagedGrammarPlan {
    /// Strict mode (`Text` or `Binary`).
    pub mode: GrammarMode,
    /// Executable compiled grammar (text Squirrel-LR or binary wire engine).
    pub compiled: CompiledUserGrammar,
    /// Static verification report.
    pub report: GrammarVerifyReport,
    /// Interner backing symbol IDs inside `parser_zir` and `printer_zir`.
    pub zir_interner: Interner,
    /// Validated specialized parser RVSDG ZIR module.
    pub parser_zir: ZirModule,
    /// Validated specialized canonical printer RVSDG ZIR module.
    pub printer_zir: ZirModule,
    /// Per-rule plan entries in canonical sorted rule-name order.
    pub rule_plans: Vec<RuleStagePlan>,
    /// Derived relational domain constraints (`length(f)`, `tagged(f, ...)`).
    pub constraints: Vec<RelationalConstraint>,
    /// Summary digests and budget telemetry.
    pub summary: StagedGrammarSummary,
}

/// Content-addressed `O(1)` staging cache keyed by canonical `spec_digest`.
#[derive(Clone, Debug, Default)]
pub struct GrammarMixCache {
    entries: FastHashMap<Digest, StagedGrammarSummary>,
    hits: u64,
    misses: u64,
}

impl GrammarMixCache {
    /// Creates an empty staging cache.
    #[must_use]
    pub fn new() -> Self {
        Self::default()
    }

    /// Looks up a previously staged grammar summary by `spec_digest` in `O(1)` (zero allocation).
    #[must_use]
    pub fn get(&self, spec_digest: &Digest) -> Option<&StagedGrammarSummary> {
        self.entries.get(spec_digest)
    }

    /// Inserts a staged grammar summary into the cache.
    pub fn insert(&mut self, summary: StagedGrammarSummary) {
        self.entries.insert(summary.spec_digest, summary);
    }

    /// Returns total cache hits recorded by [`stage_user_grammar_cached`].
    #[must_use]
    pub const fn hits(&self) -> u64 {
        self.hits
    }

    /// Returns total cache misses recorded by [`stage_user_grammar_cached`].
    #[must_use]
    pub const fn misses(&self) -> u64 {
        self.misses
    }

    /// Returns the number of cached grammar plans.
    #[must_use]
    pub fn len(&self) -> usize {
        self.entries.len()
    }

    /// Returns `true` when the cache holds zero entries.
    #[must_use]
    pub fn is_empty(&self) -> bool {
        self.entries.is_empty()
    }
}

/// Verifies, compiles, and stages a [`UserGrammarSpec`] under [`StageLimits`] (`W`, `M`)
/// into validated parser & printer [`ZirModule`] plans and BLAKE3 digests.
pub fn stage_user_grammar(
    spec: &UserGrammarSpec,
    limits: StageLimits,
) -> Result<StagedGrammarPlan, GrammarMixError> {
    let report = verify_user_grammar(spec)?;
    let spec_digest = compute_spec_digest(spec, report.mode);
    stage_user_grammar_verified(spec, report, spec_digest, limits)
}

fn stage_user_grammar_verified(
    spec: &UserGrammarSpec,
    report: GrammarVerifyReport,
    spec_digest: Digest,
    limits: StageLimits,
) -> Result<StagedGrammarPlan, GrammarMixError> {
    let mut budget = GrammarStageBudget::default();
    let base_work = (spec.rules.len() as u64)
        .saturating_add(spec.exprs.len() as u64)
        .saturating_add(spec.facets.len() as u64)
        .max(1);
    budget.charge_work(base_work, limits)?;
    let base_mem = spec
        .rules
        .len()
        .saturating_mul(64)
        .saturating_add(spec.exprs.len().saturating_mul(48))
        .saturating_add(spec.facets.len().saturating_mul(32));
    budget.charge_mem(base_mem, limits)?;

    let compiled = CompiledUserGrammar::compile_with_report(spec, &report)?;

    let (zir_interner, parser_zir, printer_zir, rule_plans) =
        lower::lower_grammar_zir_plans(spec, &report, limits, &mut budget)?;

    validate_module(&parser_zir)?;
    validate_module(&printer_zir)?;

    let parser_zir_digest = alpha_hash_module(&parser_zir, &zir_interner)?;
    let printer_zir_digest = alpha_hash_module(&printer_zir, &zir_interner)?;
    let combined_digest = compute_combined_plan_digest(
        report.mode,
        spec_digest,
        parser_zir_digest,
        printer_zir_digest,
    );

    let summary = StagedGrammarSummary {
        mode: report.mode,
        spec_digest,
        parser_zir_digest,
        printer_zir_digest,
        combined_digest,
        rule_count: rule_plans.len(),
        parser_node_count: parser_zir.nodes.len(),
        printer_node_count: printer_zir.nodes.len(),
        budget,
    };

    Ok(StagedGrammarPlan {
        mode: report.mode,
        compiled,
        constraints: report.constraints.clone(),
        report,
        zir_interner,
        parser_zir,
        printer_zir,
        rule_plans,
        summary,
    })
}

/// Parses Zed grammar source text and stages it under [`StageLimits`].
pub fn stage_user_grammar_source(
    source: &str,
    limits: StageLimits,
) -> Result<StagedGrammarPlan, GrammarMixError> {
    let spec = parse_user_grammar_spec(source)?;
    stage_user_grammar(&spec, limits)
}

/// Stages `spec` with `O(1)` content-addressed caching via [`GrammarMixCache`].
///
/// On a cache hit, returns the cached [`StagedGrammarSummary`] without rebuilding ZIR.
pub fn stage_user_grammar_cached(
    spec: &UserGrammarSpec,
    limits: StageLimits,
    cache: &mut GrammarMixCache,
) -> Result<StagedGrammarSummary, GrammarMixError> {
    let report = verify_user_grammar(spec)?;
    let spec_digest = compute_spec_digest(spec, report.mode);
    if let Some(hit) = cache.entries.get(&spec_digest).cloned() {
        cache.hits = cache.hits.saturating_add(1);
        return Ok(hit);
    }
    cache.misses = cache.misses.saturating_add(1);
    let plan = stage_user_grammar_verified(spec, report, spec_digest, limits)?;
    let summary = plan.summary;
    cache.entries.insert(spec_digest, summary.clone());
    Ok(summary)
}

type SccHeadKey = (u8, u8, usize, u8, usize);

struct SccHeadState {
    adj: Vec<BTreeSet<usize>>,
    rev: Vec<Vec<usize>>,
    has_self: Vec<u8>,
    is_ch: Vec<u8>,
    union_b: Vec<u8>,
    out_deg: Vec<usize>,
    in_deg: Vec<usize>,
    alive: Vec<bool>,
    zero_q: VecDeque<usize>,
    heap: BinaryHeap<(SccHeadKey, usize)>,
}

impl SccHeadState {
    fn key(&self, u: usize) -> SccHeadKey {
        (
            self.has_self[u],
            self.is_ch[u],
            self.out_deg[u] + self.in_deg[u],
            self.union_b[u],
            self.alive.len() - u,
        )
    }

    fn remove(&mut self, u: usize) {
        if !self.alive[u] {
            return;
        }
        self.alive[u] = false;
        let outs: Vec<usize> = self.adj[u].iter().copied().collect();
        for v in outs {
            if self.alive[v] {
                self.in_deg[v] -= 1;
                if self.has_self[v] == 0 && self.in_deg[v] == 0 {
                    self.zero_q.push_back(v);
                } else {
                    self.heap.push((self.key(v), v));
                }
            }
        }
        let ins = std::mem::take(&mut self.rev[u]);
        for p in ins {
            if self.alive[p] {
                self.out_deg[p] -= 1;
                if self.has_self[p] == 0 && self.out_deg[p] == 0 {
                    self.zero_q.push_back(p);
                } else {
                    self.heap.push((self.key(p), p));
                }
            }
        }
    }
}

fn build_scc_head_state(
    spec: &UserGrammarSpec,
    report: &GrammarVerifyReport,
    members: &[usize],
) -> SccHeadState {
    use zed_syntax::user_grammar::GExpr;
    let m = members.len();
    let idx: BTreeMap<&str, usize> = members
        .iter()
        .enumerate()
        .map(|(j, &ri)| (spec.sym_str(spec.rules[ri].name), j))
        .collect();
    let (mut adj, mut rev) = (vec![BTreeSet::new(); m], vec![Vec::new(); m]);
    for (u, &ri) in members.iter().enumerate() {
        let mut stack = vec![spec.rules[ri].body];
        while let Some(id) = stack.pop() {
            match spec.exprs[id.0 as usize] {
                GExpr::Choice { start, len } => {
                    stack.extend_from_slice(spec.child_slice(start, len));
                }
                GExpr::Seq { start, len } => {
                    for &c in spec.child_slice(start, len) {
                        stack.push(c);
                        if !report.expr_nullable[c.0 as usize] {
                            break;
                        }
                    }
                }
                GExpr::Item { primary, .. } => stack.push(primary),
                GExpr::RuleRef(sym) => {
                    if let Some(&v) = idx.get(spec.sym_str(sym))
                        && adj[u].insert(v)
                    {
                        rev[v].push(u);
                    }
                }
                _ => {}
            }
        }
    }
    let has_self: Vec<u8> = (0..m).map(|u| u8::from(adj[u].contains(&u))).collect();
    let is_ch: Vec<u8> = (0..m)
        .map(|u| {
            u8::from(matches!(
                spec.exprs[spec.rules[members[u]].body.0 as usize],
                GExpr::Choice { len, .. } if len >= 2
            ))
        })
        .collect();
    let union_b: Vec<u8> = (0..m)
        .map(|u| u8::from(report.rules[members[u]].kind == RuleKind::Union))
        .collect();
    let (out_deg, in_deg) = (
        (0..m).map(|u| adj[u].len()).collect(),
        (0..m).map(|u| rev[u].len()).collect(),
    );
    let mut st = SccHeadState {
        adj,
        rev,
        has_self,
        is_ch,
        union_b,
        out_deg,
        in_deg,
        alive: vec![true; m],
        zero_q: VecDeque::new(),
        heap: BinaryHeap::with_capacity(m),
    };
    for u in 0..m {
        if st.has_self[u] == 0 && (st.out_deg[u] == 0 || st.in_deg[u] == 0) {
            st.zero_q.push_back(u);
        } else {
            st.heap.push((st.key(u), u));
        }
    }
    st
}

/// Computes minimal feedback-vertex head slots for a left-recursive SCC in
/// `O((V + E) log V)` time via incremental degree pruning and a lazy max-heap.
pub(crate) fn compute_scc_heads(
    spec: &UserGrammarSpec,
    report: &GrammarVerifyReport,
    members: &[usize],
) -> (Vec<Option<usize>>, usize) {
    let mut st = build_scc_head_state(spec, report, members);
    let (mut slots, mut hc) = (vec![None; members.len()], 0usize);
    loop {
        while let Some(u) = st.zero_q.pop_front() {
            st.remove(u);
        }
        let Some(pick) = std::iter::from_fn(|| st.heap.pop())
            .find(|&((_, _, d, _, _), u)| st.alive[u] && d == st.out_deg[u] + st.in_deg[u])
            .map(|(_, u)| u)
        else {
            break;
        };
        slots[pick] = Some(hc);
        hc += 1;
        st.remove(pick);
    }
    (slots, hc)
}
