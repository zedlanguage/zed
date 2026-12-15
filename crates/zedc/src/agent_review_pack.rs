//! Token-budgeted `O(V + E)` BFS context packing, authority-escalation diffing,
//! and `--dry-run` effect-plan preview (`R9-04c/agent-review-surface`).

#![forbid(unsafe_code)]

use std::collections::{BTreeSet, VecDeque};

use zed_driver::CompiledUnit;
use zed_hash::FastHashMap;
use zed_intern::Interner;
use zed_syntax::ast::{Annot, AstArena, CallArg, PushTarget};

use crate::agent_review_extract::{
    FnSpecSurface, ModuleSpecSurface, extract_module_spec_from_unit,
};

/// One admitted dependency-graph function in a token-budgeted context pack.
#[derive(Clone, Debug, PartialEq, Eq)]
pub(crate) struct ContextItem {
    pub(crate) name: String,
    pub(crate) depth: usize,
    pub(crate) tokens: usize,
    pub(crate) signature: String,
    pub(crate) effects: Vec<String>,
    pub(crate) capabilities: Vec<String>,
    pub(crate) contracts: Vec<String>,
}

/// Deterministic `O(V + E)` BFS context digest bounded strictly by `max_tokens`.
#[derive(Clone, Debug, PartialEq, Eq)]
pub(crate) struct ContextDigest {
    pub(crate) file: String,
    pub(crate) entry: String,
    pub(crate) max_tokens: usize,
    pub(crate) tokens_used: usize,
    pub(crate) truncated: bool,
    pub(crate) items: Vec<ContextItem>,
    pub(crate) omitted: Vec<String>,
}

/// Authority-escalation diff comparing an old vs. new [`ModuleSpecSurface`].
#[derive(Clone, Debug, Default, PartialEq, Eq)]
pub(crate) struct AuthorityDiffSummary {
    pub(crate) capability_escalation: bool,
    pub(crate) widened_capabilities: Vec<String>,
    pub(crate) narrowed_capabilities: Vec<String>,
    pub(crate) widened_effects: Vec<String>,
    pub(crate) added_foreign: Vec<String>,
    pub(crate) added_assume: Vec<String>,
    pub(crate) added_bug: Vec<String>,
}

/// One statically planned external effect step for `--dry-run` preview.
#[derive(Clone, Debug, PartialEq, Eq)]
pub(crate) struct DryRunEffectStep {
    pub(crate) seq: usize,
    pub(crate) function: String,
    pub(crate) capability: String,
    pub(crate) writes_external: bool,
    pub(crate) idempotent: bool,
}

/// Estimates deterministic token cost of one [`FnSpecSurface`] entry (`>= 1`).
#[must_use]
pub(crate) fn estimate_fn_tokens(f: &FnSpecSurface) -> usize {
    let base = (f.name.len() + f.signature.len()) / 4 + 6;
    let extra = (f.effects.len() + f.capabilities.len() + f.contracts.len()) * 4;
    (base + extra).max(1)
}

/// Performs an iterative `O(V + E)` BFS over function call edges from `entry`
/// and deterministically packs signatures, effects, capabilities, and contracts
/// strictly within `max_tokens`.
#[must_use]
pub(crate) fn pack_context_bfs(
    spec: &ModuleSpecSurface,
    entry: Option<&str>,
    max_tokens: usize,
) -> ContextDigest {
    let n = spec.functions.len();
    if n == 0 {
        return ContextDigest {
            file: spec.file.clone(),
            entry: entry.unwrap_or("").to_owned(),
            max_tokens,
            tokens_used: 0,
            truncated: false,
            items: Vec::new(),
            omitted: Vec::new(),
        };
    }
    let mut name_to_idx: FastHashMap<&str, usize> = FastHashMap::default();
    name_to_idx.reserve(n);
    for (idx, f) in spec.functions.iter().enumerate() {
        name_to_idx.entry(f.name.as_str()).or_insert(idx);
    }
    let start_idx = entry
        .and_then(|e| name_to_idx.get(e).copied())
        .or_else(|| name_to_idx.get("main").copied())
        .unwrap_or(0);
    let entry_name = spec.functions[start_idx].name.clone();

    let mut visited = vec![false; n];
    let mut queue = VecDeque::with_capacity(n);
    visited[start_idx] = true;
    queue.push_back((start_idx, 0usize));

    let mut items = Vec::with_capacity(n);
    let mut omitted = Vec::new();
    let mut tokens_used = 0usize;
    let mut truncated = false;

    while let Some((idx, depth)) = queue.pop_front() {
        let f = &spec.functions[idx];
        let cost = estimate_fn_tokens(f);
        if tokens_used.saturating_add(cost) <= max_tokens {
            tokens_used += cost;
            items.push(ContextItem {
                name: f.name.clone(),
                depth,
                tokens: cost,
                signature: f.signature.clone(),
                effects: f.effects.clone(),
                capabilities: f.capabilities.clone(),
                contracts: f.contracts.clone(),
            });
        } else {
            truncated = true;
            omitted.push(f.name.clone());
        }
        for callee in &f.callees {
            if let Some(&dst) = name_to_idx.get(callee.as_str())
                && !visited[dst]
            {
                visited[dst] = true;
                queue.push_back((dst, depth + 1));
            }
        }
    }

    ContextDigest {
        file: spec.file.clone(),
        entry: entry_name,
        max_tokens,
        tokens_used,
        truncated,
        items,
        omitted,
    }
}

/// Computes authority escalation between `old` and `new` in `O(N)` over sorted sets.
#[must_use]
pub(crate) fn compute_authority_diff(
    old: &ModuleSpecSurface,
    new: &ModuleSpecSurface,
) -> AuthorityDiffSummary {
    let widened_capabilities = sorted_diff(&new.capabilities, &old.capabilities);
    let narrowed_capabilities = sorted_diff(&old.capabilities, &new.capabilities);
    let widened_effects = sorted_diff(&new.effects, &old.effects);
    let added_foreign = sorted_diff(&new.foreign_calls, &old.foreign_calls);
    let added_assume = sorted_diff(&new.assumptions, &old.assumptions);
    let added_bug = sorted_diff(&new.bug_markers, &old.bug_markers);
    let capability_escalation = !widened_capabilities.is_empty()
        || !widened_effects.is_empty()
        || !added_foreign.is_empty()
        || !added_assume.is_empty()
        || !added_bug.is_empty();
    AuthorityDiffSummary {
        capability_escalation,
        widened_capabilities,
        narrowed_capabilities,
        widened_effects,
        added_foreign,
        added_assume,
        added_bug,
    }
}

/// Builds a deterministic `--dry-run` external effect plan preview from `spec`.
#[must_use]
pub(crate) fn preview_dry_run_effects(spec: &ModuleSpecSurface) -> Vec<DryRunEffectStep> {
    let mut steps = Vec::new();
    for f in &spec.functions {
        let writes = f.effects.iter().any(|e| e == "writesExternal");
        for cap in &f.capabilities {
            steps.push(DryRunEffectStep {
                seq: steps.len(),
                function: f.name.clone(),
                capability: cap.clone(),
                writes_external: writes || cap.ends_with(":push"),
                idempotent: f.idempotent_write,
            });
        }
    }
    steps
}

fn sorted_diff(a: &[String], b: &[String]) -> Vec<String> {
    let mut out = Vec::new();
    let (mut ia, mut ib) = (0usize, 0usize);
    while ia < a.len() {
        if ib >= b.len() {
            out.push(a[ia].clone());
            ia += 1;
        } else {
            match a[ia].cmp(&b[ib]) {
                std::cmp::Ordering::Less => {
                    out.push(a[ia].clone());
                    ia += 1;
                }
                std::cmp::Ordering::Equal => {
                    ia += 1;
                    ib += 1;
                }
                std::cmp::Ordering::Greater => {
                    ib += 1;
                }
            }
        }
    }
    out
}

/// Benchmark helper for `r9_agent_review_cli_scaling`: runs spec extraction +
/// BFS context packing over an already-compiled unit, returning owned outputs so
/// `zed-benchkit` drops them after stopping the PMU counter.
#[doc(hidden)]
pub fn bench_extract_spec_and_context_owned(
    unit: &CompiledUnit,
    source_len: usize,
    budget: usize,
) -> (usize, usize, Box<dyn std::any::Any>) {
    let spec = extract_module_spec_from_unit("bench.zed", source_len, "0", unit);
    let ctx = pack_context_bfs(&spec, Some("main"), budget);
    let counts = (spec.functions.len(), ctx.items.len());
    (counts.0, counts.1, Box::new((spec, ctx)))
}

/// Runs spec extraction + BFS context packing over an already-compiled unit and
/// returns `(function_count, context_item_count)`.
#[doc(hidden)]
pub fn bench_extract_spec_and_context(
    unit: &CompiledUnit,
    source_len: usize,
    budget: usize,
) -> (usize, usize) {
    let (fn_cnt, ctx_cnt, _owned) = bench_extract_spec_and_context_owned(unit, source_len, budget);
    (fn_cnt, ctx_cnt)
}

pub(crate) fn format_annot(arena: &AstArena, interner: &Interner, annot: &Annot) -> String {
    let name = interner.resolve_or_empty(annot.name);
    if !annot.has_parens && annot.args.is_empty() {
        return format!("@{name}");
    }
    let args: Vec<String> = annot
        .args
        .iter()
        .map(|a| format_call_arg(arena, interner, a))
        .collect();
    format!("@{name}({})", args.join(", "))
}

fn format_call_arg(arena: &AstArena, interner: &Interner, arg: &CallArg) -> String {
    match (arg.label, arg.value) {
        (Some(lbl), Some(v)) => format!(
            "{}: {}",
            interner.resolve_or_empty(lbl),
            zed_syntax::format::format_expr(arena, interner, v)
        ),
        (Some(lbl), None) => format!("{}:", interner.resolve_or_empty(lbl)),
        (None, Some(v)) => zed_syntax::format::format_expr(arena, interner, v),
        (None, None) => "..".to_owned(),
    }
}

pub(crate) fn classify_annots(
    arena: &AstArena,
    interner: &Interner,
    annots: &[&Annot],
) -> (BTreeSet<String>, BTreeSet<String>, BTreeSet<String>) {
    let mut contracts = BTreeSet::new();
    let mut foreign_calls = BTreeSet::new();
    let mut assumptions = BTreeSet::new();
    for a in annots {
        let name = interner.resolve_or_empty(a.name);
        let formatted = format_annot(arena, interner, a);
        match name {
            "ensure" | "invariant" | "fuel" | "preallocated" | "cryptosafe" | "total" | "cost"
            | "noalloc" | "nonblocking" | "idempotentWrite" | "measure" | "decreases" => {
                contracts.insert(formatted);
            }
            "foreign" => {
                foreign_calls.insert(formatted);
            }
            "assume" => {
                assumptions.insert(formatted);
            }
            _ => {}
        }
    }
    (contracts, foreign_calls, assumptions)
}

pub(crate) fn record_push_target(
    target: &PushTarget,
    interner: &Interner,
    ports: &mut BTreeSet<String>,
) {
    let mut last = target
        .path
        .last()
        .map(|s| interner.resolve_or_empty(*s))
        .unwrap_or("");
    if let Some(p) = target.port {
        last = interner.resolve_or_empty(p);
    }
    if is_known_port_name(last) {
        ports.insert(format!("{last}:push"));
    }
}

pub(crate) fn is_known_port_name(name: &str) -> bool {
    matches!(
        name,
        "stdout" | "stderr" | "stdin" | "files" | "clock" | "net" | "env" | "proc" | "pmu" | "log"
    )
}
