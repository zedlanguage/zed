//! Structured diagnostics and verified repairs for universal concurrent
//! external-effect conflicts (`E_CONCURRENT_EXTERNAL_EFFECT`), cancellable
//! parallel-boolean write/read rejections (`E_PAR_BOOL_WRITES_EXTERNAL`,
//! `E_PAR_BOOL_ORDER_DEPENDENT_READ`), and `@cryptosafe` full-scan notes
//! (`design/03-02 §2.6`, `design/03-06 §6.1`).

#![forbid(unsafe_code)]

use zed_diag::{DiagDoc, RepairOption, RepairSafety};
use zed_span::Span;
use zed_syntax::ast::{BinOp, ExprId, ParBoolOp};
use zed_types::{TypeId, extract_atoms, without_atoms};

use crate::effects::DeadBranchReason;
use crate::env::TypeEnv;
use crate::infer::{CheckInputs, record};
use crate::ops::synth_logical;
use crate::repairs::verify_repair;

/// Classification of an external-effect site discovered along a backward demand cone.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub(super) enum EffectSiteKind {
    /// External write (`writesExternal`).
    Write,
    /// Order-dependent external read (`readsOrderDependentExternal`).
    OrderDepRead,
}

impl EffectSiteKind {
    pub(super) const fn noun(self) -> &'static str {
        match self {
            Self::Write => "external write",
            Self::OrderDepRead => "order-dependent external read",
        }
    }
}

/// One step in a rendered backward demand-cone trace chain
/// (`operand -> unforced binding -> callee -> port site`).
#[derive(Clone, Debug)]
pub(super) struct TraceHop {
    pub(super) span: Span,
    pub(super) desc: String,
}

/// Complete conflict report for one side of an unordered operand pair.
#[derive(Clone, Debug)]
pub(super) struct OperandEffectTrace {
    pub(super) operand_index: usize,
    pub(super) operand_span: Span,
    pub(super) site_span: Span,
    pub(super) site_kind: EffectSiteKind,
    pub(super) site_label: String,
    pub(super) binding_name: Option<String>,
    pub(super) binding_rhs_span: Option<Span>,
    pub(super) hops: Vec<TraceHop>,
}

/// Emits `E_CONCURRENT_EXTERNAL_EFFECT` with BOTH operand demand trace chains
/// and a verified `@after(...)` repair when ordering the second binding is
/// syntactically localized.
pub(super) fn emit_concurrent_external_effect(
    env: &mut TypeEnv,
    source: Option<&str>,
    parent_span: Span,
    first: &OperandEffectTrace,
    second: &OperandEffectTrace,
) {
    let mut doc = DiagDoc::error(
        "E_CONCURRENT_EXTERNAL_EFFECT",
        parent_span,
        format!(
            "unordered operands reach conflicting external effects ({} and {}) without an ordering edge",
            first.site_kind.noun(),
            second.site_kind.noun()
        ),
    )
    .with_secondary_label(
        first.operand_span,
        format!(
            "operand {} reaches {} ({})",
            first.operand_index + 1,
            first.site_kind.noun(),
            first.site_label
        ),
    )
    .with_secondary_label(
        second.operand_span,
        format!(
            "operand {} reaches {} ({})",
            second.operand_index + 1,
            second.site_kind.noun(),
            second.site_label
        ),
    );
    if first.site_span != first.operand_span && !first.site_span.is_synthetic() {
        doc = doc.with_secondary_label(
            first.site_span,
            format!("first conflicting {} occurs here", first.site_kind.noun()),
        );
    }
    if second.site_span != second.operand_span && !second.site_span.is_synthetic() {
        doc = doc.with_secondary_label(
            second.site_span,
            format!("second conflicting {} occurs here", second.site_kind.noun()),
        );
    }
    doc = doc.with_derivation_step(
        Some(first.operand_span),
        format!(
            "operand {} demand trace: {}",
            first.operand_index + 1,
            format_trace_chain(first)
        ),
    );
    doc = doc.with_derivation_step(
        Some(second.operand_span),
        format!(
            "operand {} demand trace: {}",
            second.operand_index + 1,
            format_trace_chain(second)
        ),
    );
    doc = doc.with_note(
        "Zed evaluates sibling operands and bindings without written-order guarantees; sequence \
            conflicting external effects with `@after(...)`, value flow, or a commuting port facet \
            (`#all`, `#keypath`, `#distinctKeys`)",
    );
    if let (Some(first_name), Some(rhs_span)) = (&first.binding_name, second.binding_rhs_span) {
        let msg =
            format!("sequence second binding after `{first_name}` with `@after({first_name})`");
        doc = attach_after_repair(
            doc,
            source,
            rhs_span,
            first_name,
            msg,
            RepairSafety::BehaviorPreserving,
        );
    }
    env.diags.push(doc);
}

/// Emits `E_PAR_BOOL_WRITES_EXTERNAL` or `E_PAR_BOOL_ORDER_DEPENDENT_READ` for
/// a live operand of `&&&`/`|||` whose unforced backward demand cone reaches an
/// external write or order-dependent external read (`design/03-02 §2.6`).
pub(super) fn emit_par_bool_effect_error(
    env: &mut TypeEnv,
    source: Option<&str>,
    par_span: Span,
    op: ParBoolOp,
    trace: &OperandEffectTrace,
) {
    let is_write = trace.site_kind == EffectSiteKind::Write;
    let code = if is_write {
        "E_PAR_BOOL_WRITES_EXTERNAL"
    } else {
        "E_PAR_BOOL_ORDER_DEPENDENT_READ"
    };
    let headline = par_bool_headline(is_write, op, trace);
    let mut doc = DiagDoc::error(code, trace.operand_span, headline).with_secondary_label(
        par_span,
        format!(
            "parallel `{}` expression may cancel sibling operands",
            op.as_str()
        ),
    );
    if trace.site_span != trace.operand_span && !trace.site_span.is_synthetic() {
        doc = doc.with_secondary_label(
            trace.site_span,
            format!("unforced {} originates here", trace.site_kind.noun()),
        );
    }
    if let Some(hop) = trace.hops.first()
        && hop.span != trace.operand_span
        && hop.span != trace.site_span
        && !hop.span.is_synthetic()
    {
        doc = doc.with_secondary_label(hop.span, format!("reached via {}", hop.desc));
    }
    doc = doc
        .with_derivation_step(
            Some(trace.operand_span),
            format!("demand trace: {}", format_trace_chain(trace)),
        )
        .with_note(par_bool_note(is_write));
    if let Some(binding_name) = &trace.binding_name {
        let msg = format!(
            "pre-force `{binding_name}` prior to `{}` using `@after({binding_name})`",
            op.as_str()
        );
        doc = attach_after_repair(
            doc,
            source,
            par_span,
            binding_name,
            msg,
            RepairSafety::LocalControlOrFallback,
        );
    }
    if let Some(src) = source
        && !par_span.is_synthetic()
        && let Some(seq_opt) = build_sequential_bool_repair(src, par_span, op)
        && verify_repair(&seq_opt, source, par_span)
    {
        doc = doc.with_repair(seq_opt);
    }
    env.diags.push(doc);
}

fn attach_after_repair(
    doc: DiagDoc,
    source: Option<&str>,
    target_span: Span,
    binding_name: &str,
    desc: String,
    safety: RepairSafety,
) -> DiagDoc {
    if target_span.is_synthetic() {
        return doc;
    }
    let insert_at = Span::new(target_span.file, target_span.start, target_span.start);
    let opt = RepairOption::single(insert_at, format!("@after({binding_name}) "), desc)
        .with_safety(safety);
    if verify_repair(&opt, source, insert_at) {
        doc.with_repair(opt)
    } else {
        doc
    }
}

fn par_bool_headline(is_write: bool, op: ParBoolOp, trace: &OperandEffectTrace) -> String {
    if is_write {
        format!(
            "`{}` operand {} reaches external write ({}) which short-circuit cancellation could \
                suppress or leave partial",
            op.as_str(),
            trace.operand_index + 1,
            trace.site_label
        )
    } else {
        format!(
            "`{}` operand {} reaches order-dependent external read ({}) without an enclosing \
                `@after(...)` barrier",
            op.as_str(),
            trace.operand_index + 1,
            trace.site_label
        )
    }
}

fn par_bool_note(is_write: bool) -> &'static str {
    if is_write {
        "cancellable `&&&`/`|||` may terminate any sibling mid-flight; external writes require \
            sequential `&&`/`||` or pre-execution forced prior to the parallel boolean via `@after(...)`"
    } else {
        "under demand-driven evaluation, hoisting into an unforced earlier binding does \
            not serialize lazy reads; concurrent branches or cancellation can pull from the \
            port in a race-dependent order"
    }
}

/// Emits an informational build note recording that a `@cryptosafe` `&&&`/`|||`
/// expression with secret-dependent operands lowers to branch-free full scan
/// (`design/03-02 §2.6`).
pub(super) fn emit_cryptosafe_full_scan_note(env: &mut TypeEnv, span: Span, op: ParBoolOp) {
    let doc = DiagDoc::note(
        "N_CRYPTOSAFE_PAR_BOOL_FULL_SCAN",
        span,
        format!(
            "`{}` inside `@cryptosafe` depends on secret data and lowers to branch-free full evaluation",
            op.as_str()
        ),
    )
    .with_note("dynamic short-circuiting and cancellation are disabled to prevent secret-dependent \
        timing leaks");
    env.diags.push(doc);
}

fn format_trace_chain(trace: &OperandEffectTrace) -> String {
    let mut out = format!("operand {}", trace.operand_index + 1);
    for hop in &trace.hops {
        out.push_str(" -> ");
        out.push_str(&hop.desc);
    }
    out.push_str(" -> ");
    out.push_str(&trace.site_label);
    out
}

fn build_sequential_bool_repair(src: &str, span: Span, op: ParBoolOp) -> Option<RepairOption> {
    let start = span.start.0 as usize;
    let end = span.end.0 as usize;
    let slice = src.get(start..end)?;
    if !slice.contains(op.as_str()) {
        return None;
    }
    let replaced = slice.replace(op.as_str(), op.seq_str());
    Some(
        RepairOption::single(
            span,
            replaced,
            format!(
                "replace parallel `{}` with sequential `{}`",
                op.as_str(),
                op.seq_str()
            ),
        )
        .with_safety(RepairSafety::LocalControlOrFallback),
    )
}

/// Completes type synthesis and symmetric compile-time constant pruning for
/// flat N-ary `Expr::ParBool` (`&&&` / `|||`) with zero cross-sibling narrowing
/// (`design/03-02 §2.6`).
pub(crate) fn finish_par_bool(
    env: &mut TypeEnv,
    inputs: &CheckInputs<'_>,
    id: ExprId,
    op: ParBoolOp,
    operands: &[ExprId],
    span: Span,
    vals: &mut Vec<TypeId>,
) {
    let start = vals.len().saturating_sub(operands.len());
    let op_tys: Vec<TypeId> = vals.drain(start..).collect();
    let seq_op = match op {
        ParBoolOp::And => BinOp::And,
        ParBoolOp::Or => BinOp::Or,
    };
    let (absorbing, identity) = if op == ParBoolOp::And {
        (env.arena.bool_false, env.arena.bool_true)
    } else {
        (env.arena.bool_true, env.arena.bool_false)
    };
    let mut absorbing_idx: Option<usize> = None;
    let mut all_identity = true;
    let mut any_never = false;
    let mut can_absorb = false;
    let mut bubbled_atoms = Vec::new();
    for (idx, (&opnd, &ty)) in operands.iter().zip(&op_tys).enumerate() {
        let atoms = extract_atoms(&mut env.arena, ty);
        let pure = without_atoms(&mut env.arena, ty);
        let op_span = inputs.ast.expr_span(opnd).unwrap_or(span);
        if pure == env.arena.never {
            any_never = true;
            all_identity = false;
        } else {
            let _ = synth_logical(
                env,
                inputs.interner,
                seq_op,
                pure,
                env.arena.bool_ty,
                op_span,
            );
            if pure == absorbing && atoms == env.arena.never && absorbing_idx.is_none() {
                absorbing_idx = Some(idx);
            }
            if pure != identity {
                all_identity = false;
                can_absorb = true;
            }
        }
        if atoms != env.arena.never {
            bubbled_atoms.push(atoms);
        }
    }
    if let Some(abs_i) = absorbing_idx {
        prune_absorbing_par_bool(env, id, operands, abs_i, absorbing, vals);
        return;
    }
    if !env.unreachable && !env.effects.dead_branches.is_empty() {
        for &opnd in operands {
            env.clear_dead_branch(opnd);
        }
    }
    let bubbled = env.arena.union(bubbled_atoms);
    let res = finalize_par_bool_type(
        &mut env.arena,
        any_never,
        can_absorb,
        all_identity,
        absorbing,
        identity,
        bubbled,
    );
    record(env, id, res, vals);
}

fn finalize_par_bool_type(
    arena: &mut zed_types::TypeArena,
    any_never: bool,
    can_absorb: bool,
    all_identity: bool,
    absorbing: TypeId,
    identity: TypeId,
    bubbled: TypeId,
) -> TypeId {
    let core = if any_never {
        if can_absorb {
            absorbing
        } else {
            return bubbled;
        }
    } else if all_identity {
        identity
    } else {
        arena.bool_ty
    };
    if bubbled == arena.never {
        core
    } else {
        arena.union([core, bubbled])
    }
}

fn prune_absorbing_par_bool(
    env: &mut TypeEnv,
    id: ExprId,
    operands: &[ExprId],
    abs_i: usize,
    absorbing: TypeId,
    vals: &mut Vec<TypeId>,
) {
    let guard = operands[abs_i];
    for (i, &opnd) in operands.iter().enumerate() {
        if i != abs_i {
            env.record_dead_branch(opnd, DeadBranchReason::ShortCircuitPruned, Some(guard));
        }
    }
    record(env, id, absorbing, vals);
}
