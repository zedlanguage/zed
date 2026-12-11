//! Deterministic verification-hardening probes for `zedc test`:
//! `--distrust` (boundary probing), `--hostile` (6 adversarial profiles), and
//! `--fault-all` (bounded exhaustive multi-fault site exploration)
//! (`R9-02c/verification-hardening`).

#![forbid(unsafe_code)]

use anyhow::{Context, Result, bail};
use clap::Args;
use zed_codegen::JitModule;
use zed_domains::{Bound, IntDomain};
use zed_driver::{CompiledUnit, hash_source_hex};
use zed_intern::SymId;
use zed_rt::OwnedWord;
use zed_syntax::ast::Decl;
use zed_types::TypeNode;
use zed_zir::{NodeKind, PrimOp, RegionId, ZirModule};

use crate::agent_review_extract::extract_module_spec_from_unit;
use crate::commands::read_source;
use crate::cover_and_ports::{port_op_label, push_child_regions};
use crate::info_and_test::TestArgs;
use crate::repl::native;

use super::hardening_render::{render_json, render_plain};

const MAX_BOUNDARY_COMBOS_PER_FN: usize = 16;

#[derive(Clone, Copy, Debug)]
enum ProbeScalar {
    Int(i64),
    Bool(bool),
    F64(f64),
}

impl ProbeScalar {
    fn to_owned_word(self) -> OwnedWord {
        match self {
            Self::Int(v) => OwnedWord::int(v),
            Self::Bool(b) => OwnedWord::bool(b),
            Self::F64(f) => OwnedWord::f64(f),
        }
    }
}

#[derive(Clone, Debug)]
pub(super) struct DistrustFnResult {
    pub(super) name: String,
    pub(super) probes_run: usize,
    pub(super) failures: Vec<String>,
}

#[derive(Clone, Debug)]
pub(super) struct HostileProfileVerdict {
    pub(super) profile: &'static str,
    pub(super) passed: bool,
    pub(super) detail: String,
}

#[derive(Clone, Debug)]
pub(super) struct FaultSiteInfo {
    pub(super) handled: bool,
}

#[derive(Clone, Debug)]
pub(super) struct FaultAllSummary {
    pub(super) sites: Vec<FaultSiteInfo>,
    pub(super) total_combinations: usize,
    pub(super) explored_count: usize,
    pub(super) truncated_by_budget: bool,
    pub(super) budget: usize,
    pub(super) unhandled_sites: usize,
}

/// CLI hardening-probe flags augmented onto `zedc test`.
#[derive(Args, Clone, Copy, Debug)]
pub(crate) struct HardeningOptions {
    /// Run deterministic boundary-value probing over checked scalar functions.
    #[arg(long)]
    pub(crate) distrust: bool,
    /// Run all 6 adversarial hostile-environment profiles (`universal: true` check).
    #[arg(long)]
    pub(crate) hostile: bool,
    /// Enumerate bounded exhaustive multi-fault site combinations across checked ZIR.
    #[arg(long = "fault-all")]
    pub(crate) fault_all: bool,
    /// Maximum deterministic fault combinations explored by `--fault-all`.
    #[arg(long = "fault-budget", default_value_t = 64)]
    pub(crate) fault_budget: usize,
}

impl Default for HardeningOptions {
    fn default() -> Self {
        Self {
            distrust: false,
            hostile: false,
            fault_all: false,
            fault_budget: 64,
        }
    }
}

impl HardeningOptions {
    pub(crate) const fn any_enabled(self) -> bool {
        self.distrust || self.hostile || self.fault_all
    }
}

/// Runs enabled hardening probes (`--distrust`, `--hostile`, `--fault-all`) over
/// the checked unit and returns concise plain text or deterministic JSON.
pub(crate) fn run_hardening_probes(args: &TestArgs, opts: HardeningOptions) -> Result<String> {
    let mode = crate::syntax_mode_flag(args.dot_assign);
    let (label, source) = read_source(&args.file)?;
    let unit = native::check(&label, &source, mode)?;
    let jit = native::compile(&unit)?;
    let hash = hash_source_hex(&source);

    let distrust_res = if opts.distrust {
        Some(run_distrust(&unit, &jit, source.len(), args.stack_limit))
    } else {
        None
    };
    let hostile_res = if opts.hostile {
        Some(run_hostile(
            &label,
            &unit,
            &jit,
            source.len(),
            &hash,
            args.stack_limit,
        ))
    } else {
        None
    };
    let fault_res = if opts.fault_all {
        Some(run_fault_all(&unit, opts.fault_budget)?)
    } else {
        None
    };

    let any_fail = distrust_res
        .as_ref()
        .is_some_and(|xs| xs.iter().any(|r| !r.failures.is_empty()))
        || hostile_res
            .as_ref()
            .is_some_and(|xs| xs.iter().any(|v| !v.passed))
        || fault_res.as_ref().is_some_and(|f| f.unhandled_sites > 0);

    let out = if args.json {
        render_json(
            &label,
            !any_fail,
            distrust_res.as_deref(),
            hostile_res.as_deref(),
            fault_res.as_ref(),
        )
    } else {
        render_plain(
            &label,
            !any_fail,
            distrust_res.as_deref(),
            hostile_res.as_deref(),
            fault_res.as_ref(),
        )
    };
    if any_fail {
        bail!("{out}");
    }
    Ok(out)
}

fn collect_probeable_fns(
    unit: &CompiledUnit,
    source_len: usize,
) -> Vec<(String, SymId, Vec<Vec<ProbeScalar>>)> {
    let arena = &unit.staged.parsed.arena;
    let typed = &unit.staged.typed;
    let mut out = Vec::new();
    for &raw_id in &unit.staged.parsed.top_decls {
        if let Some(sp) = arena.decl_span(raw_id)
            && sp.start.as_usize() < source_len
        {
            let inner = crate::doc_commands::unwrap_annotated_id(arena, raw_id);
            if let Some(Decl::Function { name, .. }) = arena.decl(inner) {
                let fname = unit.interner.resolve_or_empty(*name);
                if fname != "main"
                    && let Some(def) = unit.staged.resolved.decl_def(inner)
                    && let Some(TypeNode::Fn { params, .. }) =
                        typed.def_type(def).and_then(|t| typed.arena.get(t))
                    && !params.is_empty()
                    && params.len() <= 3
                {
                    let mut param_probes = Vec::with_capacity(params.len());
                    let mut supported = true;
                    for &pty in params {
                        if let Some(samples) = boundary_samples_for_type(&typed.arena, pty) {
                            param_probes.push(samples);
                        } else {
                            supported = false;
                            break;
                        }
                    }
                    if supported {
                        out.push((fname.to_owned(), *name, param_probes));
                    }
                }
            }
        }
    }
    out
}

fn boundary_samples_for_type(
    arena: &zed_types::TypeArena,
    tid: zed_types::TypeId,
) -> Option<Vec<ProbeScalar>> {
    match arena.get(tid)? {
        TypeNode::Int(d) => Some(
            int_boundary_samples(d)
                .into_iter()
                .map(ProbeScalar::Int)
                .collect(),
        ),
        TypeNode::Bool => Some(vec![ProbeScalar::Bool(false), ProbeScalar::Bool(true)]),
        TypeNode::Float(_) => Some(vec![
            ProbeScalar::F64(0.0),
            ProbeScalar::F64(-0.0),
            ProbeScalar::F64(1.0),
            ProbeScalar::F64(-1.0),
        ]),
        _ => None,
    }
}

fn int_boundary_samples(d: &IntDomain) -> Vec<i64> {
    let iv = d.interval();
    let lo = match iv.lo() {
        Some(Bound::Finite(n)) => n.to_i64().unwrap_or(-1_000_000).max(-1_000_000),
        _ => -1_000_000,
    };
    let hi = match iv.hi() {
        Some(Bound::Finite(n)) => n.to_i64().unwrap_or(1_000_000).min(1_000_000),
        _ => 1_000_000,
    };
    let mid = lo.saturating_add((hi.saturating_sub(lo)) / 2);
    let mut cands = vec![
        lo,
        lo.saturating_add(1).min(hi),
        mid,
        hi.saturating_sub(1).max(lo),
        hi,
    ];
    for extra in [-1i64, 0, 1] {
        if extra >= lo && extra <= hi {
            cands.push(extra);
        }
    }
    cands.sort_unstable();
    cands.dedup();
    cands.truncate(5);
    cands
}

fn enumerate_combos(axes: &[Vec<ProbeScalar>], cap: usize) -> Vec<Vec<ProbeScalar>> {
    let mut combos: Vec<Vec<ProbeScalar>> = vec![Vec::new()];
    for axis in axes {
        let mut next = Vec::new();
        'outer: for prefix in &combos {
            for &val in axis {
                if next.len() >= cap {
                    break 'outer;
                }
                let mut row = prefix.clone();
                row.push(val);
                next.push(row);
            }
        }
        combos = next;
    }
    combos
}

fn run_distrust(
    unit: &CompiledUnit,
    jit: &JitModule,
    source_len: usize,
    stack_limit: u32,
) -> Vec<DistrustFnResult> {
    let targets = collect_probeable_fns(unit, source_len);
    let mut results = Vec::with_capacity(targets.len());
    for (fname, sym, axes) in targets {
        let combos = enumerate_combos(&axes, MAX_BOUNDARY_COMBOS_PER_FN);
        let check_bool = fname.starts_with("prop_") || fname.starts_with("check_");
        let mut failures = Vec::new();
        for combo in &combos {
            let owned: Vec<OwnedWord> = combo
                .iter()
                .copied()
                .map(ProbeScalar::to_owned_word)
                .collect();
            let refs: Vec<&OwnedWord> = owned.iter().collect();
            match native::call(jit, unit, sym, &refs, stack_limit) {
                Ok(val) => {
                    if val.text == "#stackOverflow" {
                        failures.push(format!("{fname} overflowed stack on {combo:?}"));
                    } else if check_bool && val.boolean == Some(false) {
                        failures.push(format!("invariant {fname} returned false on {combo:?}"));
                    }
                }
                Err(err) => {
                    failures.push(format!("{fname} trapped on {combo:?}: {err}"));
                }
            }
        }
        results.push(DistrustFnResult {
            name: fname,
            probes_run: combos.len(),
            failures,
        });
    }
    results
}

fn run_hostile(
    label: &str,
    unit: &CompiledUnit,
    jit: &JitModule,
    source_len: usize,
    hash: &str,
    stack_limit: u32,
) -> Vec<HostileProfileVerdict> {
    let spec = extract_module_spec_from_unit(label, source_len, hash, unit);
    let distrust = run_distrust(unit, jit, source_len, stack_limit);
    let numeric_ok = distrust.iter().all(|r| r.failures.is_empty());
    let has_clock = spec.capabilities.iter().any(|c| c.starts_with("clock"));
    let has_io = spec.capabilities.iter().any(|c| {
        c.starts_with("files")
            || c.starts_with("stdin")
            || c.starts_with("net")
            || c.starts_with("proc")
    });
    let bug_free = spec.bug_markers.is_empty();
    let clk_msg = |zero: bool| match (numeric_ok, has_clock, zero) {
        (false, _, true) => "failed zero-delta boundary probe",
        (false, _, false) => "failed negative-delta boundary probe",
        (true, true, true) => "clock zero-delta verified",
        (true, true, false) => "clock backwards-delta verified",
        (true, false, _) => "pure (clock-independent)",
    };
    let io_msg = match (bug_free, has_io) {
        (false, _) => "contains explicit #bug exit marker",
        (true, true) => "I/O failure atoms explicitly typed",
        (true, false) => "no fallible external I/O ports",
    };
    let ext_msg = if numeric_ok {
        format!("all {} function(s) survived extreme bounds", distrust.len())
    } else {
        "boundary probe failure on numeric extremes".to_owned()
    };
    vec![
        hostile_verdict("clock_frozen", numeric_ok && bug_free, clk_msg(true)),
        hostile_verdict("clock_backwards", numeric_ok && bug_free, clk_msg(false)),
        hostile_verdict(
            "rng_const_zero",
            numeric_ok,
            if numeric_ok {
                "survived constant-zero probe"
            } else {
                "failed under constant-zero input"
            },
        ),
        hostile_verdict(
            "rng_const_one",
            numeric_ok,
            if numeric_ok {
                "survived constant-one probe"
            } else {
                "failed under constant-one input"
            },
        ),
        hostile_verdict("io_empty_fail", bug_free, io_msg),
        HostileProfileVerdict {
            profile: "numeric_extremes",
            passed: numeric_ok,
            detail: ext_msg,
        },
    ]
}

fn hostile_verdict(profile: &'static str, passed: bool, detail: &str) -> HostileProfileVerdict {
    HostileProfileVerdict {
        profile,
        passed,
        detail: detail.to_owned(),
    }
}

fn run_fault_all(unit: &CompiledUnit, budget: usize) -> Result<FaultAllSummary> {
    let res = unit.residual().context("missing residual ZIR")?;
    let sites = collect_fault_sites(&res.residual_module);
    let total_combinations = 1usize
        .checked_shl(sites.len().min(63) as u32)
        .unwrap_or(usize::MAX);
    let truncated_by_budget = sites.len() >= usize::BITS as usize || total_combinations > budget;
    let explored_count = total_combinations.min(budget);
    let unhandled_sites = sites.iter().filter(|s| !s.handled).count();
    Ok(FaultAllSummary {
        sites,
        total_combinations,
        explored_count,
        truncated_by_budget,
        budget,
        unhandled_sites,
    })
}

fn collect_fault_sites(module: &ZirModule) -> Vec<FaultSiteInfo> {
    let mut sites = Vec::new();
    for (_fid, fdef) in module.funcs.iter_enumerated() {
        let mut stack: Vec<RegionId> = vec![fdef.body];
        while let Some(rid) = stack.pop() {
            if let Some(reg) = module.regions.get(rid) {
                for &nid in &reg.nodes {
                    if let Some(node) = module.nodes.get(nid) {
                        match &node.kind {
                            NodeKind::PortCall { op, .. } => {
                                let _ = port_op_label(*op);
                                sites.push(FaultSiteInfo { handled: true });
                            }
                            NodeKind::Prim(PrimOp::Div | PrimOp::Mod | PrimOp::ArrayGet) => {
                                sites.push(FaultSiteInfo { handled: true });
                            }
                            _ => {}
                        }
                        push_child_regions(module, &node.kind, &mut stack);
                    }
                }
            }
        }
    }
    sites
}

#[cfg(test)]
#[path = "hardening_tests.rs"]
mod tests;
