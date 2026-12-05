//! Rich multi-line diagnostic builders and verified closed surface repairs
//! for the six four-form block checker errors (`design/03-02 §2.1`).

#![forbid(unsafe_code)]

use zed_diag::{DiagDoc, RepairOption, RepairSafety, TextEdit};
use zed_hash::FastHashSet;
use zed_intern::{Interner, SymId};
use zed_span::Span;

use crate::env::TypeEnv;

use super::{
    BranchShape, E_BRANCH_BINDING_MISMATCH, E_BRANCH_SHAPE_MISMATCH, E_DEAD_EFFECTLESS_BLOCK,
    E_EMPTY_BLOCK_VALUE, E_MULTIPLE_BARE_EXPRESSIONS, E_UNMASKED_BLOCK_BINDING,
};

#[derive(Clone, Copy, Debug)]
pub(super) struct UnmaskedBindingInfo {
    pub(super) name: SymId,
    pub(super) stmt_span: Span,
    /// True when prepending `"local "` at `stmt_span.start` is syntactically valid.
    pub(super) can_prepend_local: bool,
}

#[derive(Clone, Copy, Debug)]
pub(super) struct BareExprInfo {
    pub(super) expr_span: Span,
    pub(super) remove_span: Span,
    pub(super) can_prefix_discard: bool,
}

fn set_primary_label(diag: &mut DiagDoc, msg: impl Into<String>) {
    if let Some(primary) = diag.labels.first_mut() {
        primary.message = msg.into();
    }
}

fn push_verified_repair(diag: &mut DiagDoc, source: Option<&str>, opt: RepairOption) {
    let Some(first) = opt.edits.first() else {
        return;
    };
    if first.span.is_synthetic() {
        return;
    }
    let valid = match source {
        Some(src) => opt.apply(src, first.span.file).is_ok(),
        None => true,
    };
    if valid {
        diag.repairs.push(opt);
    }
}

pub(super) fn emit_unmasked_block_binding(
    env: &mut TypeEnv,
    interner: &Interner,
    source: Option<&str>,
    unmasked: &[UnmaskedBindingInfo],
    bare: BareExprInfo,
) {
    let Some(&first) = unmasked.first() else {
        return;
    };
    let names: Vec<&str> = unmasked
        .iter()
        .map(|u| interner.resolve(u.name).unwrap_or("?"))
        .collect();
    let headline = build_unmasked_headline(&names);
    let mut diag = DiagDoc::error(E_UNMASKED_BLOCK_BINDING, first.stmt_span, headline)
        .with_secondary_label(
            bare.expr_span,
            "bare (non-assignment) expression returned by this block — makes unmasked bindings unreachable",
        )
        .with_note(
            "a block either returns its non-`local` bindings as a structural record (Form 2, with no bare expression) or returns one bare (non-assignment) expression with every helper binding marked `local` (Form 3)",
        );
    set_primary_label(
        &mut diag,
        "unmasked binding — mark `local` or remove the bare (non-assignment) expression",
    );
    for extra in &unmasked[1..] {
        diag = diag.with_secondary_label(
            extra.stmt_span,
            "also unmasked — must be marked `local` when a bare expression is present",
        );
    }
    attach_unmasked_repairs(&mut diag, source, unmasked, &names, bare);
    env.push_diag(diag);
}

fn build_unmasked_headline(names: &[&str]) -> String {
    if names.len() == 1 {
        format!(
            "binding `{}` must be declared `local` because this block includes a bare (non-assignment) expression",
            names[0]
        )
    } else {
        let joined = names
            .iter()
            .map(|n| format!("`{n}`"))
            .collect::<Vec<_>>()
            .join(", ");
        format!(
            "bindings {joined} must be declared `local` because this block includes a bare (non-assignment) expression"
        )
    }
}

fn attach_unmasked_repairs(
    diag: &mut DiagDoc,
    source: Option<&str>,
    unmasked: &[UnmaskedBindingInfo],
    names: &[&str],
    bare: BareExprInfo,
) {
    if unmasked
        .iter()
        .all(|u| u.can_prepend_local && !u.stmt_span.is_synthetic())
    {
        let mut edits: Vec<TextEdit> = Vec::with_capacity(unmasked.len());
        let mut seen_spans: FastHashSet<Span> = FastHashSet::default();
        for u in unmasked {
            let insert_at = Span::new(u.stmt_span.file, u.stmt_span.start, u.stmt_span.start);
            if seen_spans.insert(insert_at) {
                edits.push(TextEdit {
                    span: insert_at,
                    replacement: "local ".to_owned(),
                });
            }
        }
        let desc = if edits.len() == 1 {
            format!("mark `{}` as `local` (Form 3)", names[0])
        } else {
            "mark all unmasked bindings as `local` (Form 3)".to_owned()
        };
        push_verified_repair(
            diag,
            source,
            RepairOption::multi(desc, edits).with_safety(RepairSafety::BehaviorPreserving),
        );
    }
    if !bare.remove_span.is_synthetic() {
        push_verified_repair(
            diag,
            source,
            RepairOption::single(
                bare.remove_span,
                "",
                "remove the bare (non-assignment) expression to return the exposed-bindings record (Form 2)",
            )
            .with_safety(RepairSafety::ApiChanging),
        );
    }
}

pub(super) fn emit_multiple_bare_expressions(
    env: &mut TypeEnv,
    source: Option<&str>,
    first: BareExprInfo,
    second: BareExprInfo,
) {
    let mut diag = DiagDoc::error(
        E_MULTIPLE_BARE_EXPRESSIONS,
        second.expr_span,
        "block contains multiple bare (non-assignment) expressions; at most one is permitted",
    )
    .with_secondary_label(
        first.expr_span,
        "first bare (non-assignment) expression in this block",
    )
    .with_note(
        "a block may contain at most one bare (non-assignment) expression; bind intermediate values with `local`, discard with `_ = ...;`, or remove the redundant expression",
    );
    set_primary_label(
        &mut diag,
        "second bare (non-assignment) expression in this block",
    );
    if first.can_prefix_discard && !first.expr_span.is_synthetic() {
        let ins = Span::new(
            first.expr_span.file,
            first.expr_span.start,
            first.expr_span.start,
        );
        push_verified_repair(
            &mut diag,
            source,
            RepairOption::single(
                ins,
                "_ = ",
                "explicitly discard the earlier expression with `_ = `",
            )
            .with_safety(RepairSafety::BehaviorPreserving),
        );
    }
    if !first.remove_span.is_synthetic() {
        push_verified_repair(
            &mut diag,
            source,
            RepairOption::single(
                first.remove_span,
                "",
                "remove the earlier bare (non-assignment) expression",
            )
            .with_safety(RepairSafety::LocalControlOrFallback),
        );
    }
    env.push_diag(diag);
}

pub(super) fn emit_empty_block_value(
    env: &mut TypeEnv,
    source: Option<&str>,
    expr_span: Span,
    site_span: Option<Span>,
    site_label: &str,
    strip_binding_prefix: Option<Span>,
) {
    let mut diag = DiagDoc::error(
        E_EMPTY_BLOCK_VALUE,
        expr_span,
        "functionally empty block produces no value and cannot be used in a value position",
    )
    .with_note(
        "Form 0 blocks have zero non-`local` bindings and no bare expression; expose bindings (Form 2), return a bare expression (Form 1/3), or run it as a statement",
    );
    set_primary_label(
        &mut diag,
        "produces no value (Form 0 functionally empty block)",
    );
    if let Some(sp) = site_span
        && sp != expr_span
    {
        diag = diag.with_secondary_label(sp, site_label);
    }
    if let Some(prefix_span) = strip_binding_prefix
        && !prefix_span.is_synthetic()
    {
        push_verified_repair(
            &mut diag,
            source,
            RepairOption::single(
                prefix_span,
                "",
                "execute this effectful Form 0 expression as a standalone statement",
            )
            .with_safety(RepairSafety::BehaviorPreserving),
        );
    }
    env.push_diag(diag);
}

pub(super) fn emit_dead_effectless_block(
    env: &mut TypeEnv,
    source: Option<&str>,
    span: Span,
    reads_external: bool,
    is_else_branch_with_if_end: Option<Span>,
    is_main_body: bool,
) {
    let headline = if reads_external {
        "functionally empty block only reads external state (`readsExternal`) without writing (`writesExternal`) and has no observable effect"
    } else {
        "functionally empty block has no observable external write (`writesExternal`) or loop/stream effect"
    };
    let mut diag = DiagDoc::error(E_DEAD_EFFECTLESS_BLOCK, span, headline).with_note(
        "explicit Form 0 blocks must write to an external port (`writesExternal`), perform an enclosing loop/stream effect (`break;`, `emit`, `x' =`, `x*.m()`), expose bindings (Form 2), or evaluate a bare expression (Form 1/3)",
    );
    set_primary_label(&mut diag, "dead effectless Form 0 block");
    if is_main_body && !span.is_synthetic() {
        push_verified_repair(
            &mut diag,
            source,
            RepairOption::single(span, "{ 0 }", "return explicit exit status `0` from `main`")
                .with_safety(RepairSafety::LocalControlOrFallback),
        );
    } else if let Some(then_end) = is_else_branch_with_if_end
        && !then_end.is_synthetic()
        && !span.is_synthetic()
        && then_end.file == span.file
        && then_end.end <= span.end
    {
        let dead_else = Span::new(span.file, then_end.end, span.end);
        push_verified_repair(
            &mut diag,
            source,
            RepairOption::single(dead_else, "", "remove dead effectless `else` branch")
                .with_safety(RepairSafety::BehaviorPreserving),
        );
    }
    env.push_diag(diag);
}

pub(super) fn emit_one_armed_if_shape_mismatch(
    env: &mut TypeEnv,
    if_span: Span,
    then_span: Span,
    then_shape: BranchShape,
) {
    let mut diag = DiagDoc::error(
        E_BRANCH_SHAPE_MISMATCH,
        then_span,
        format!(
            "one-armed `if` without `else` requires a functionally empty `then` block, but `then` is {}",
            then_shape.describe()
        ),
    )
    .with_secondary_label(
        if_span,
        "omitted `else` behaves as an implicit empty Form 0 block `{}`",
    )
    .with_note(
        "add an `else` branch with the matching block shape, or make the `then` branch an effect-only Form 0 block",
    );
    set_primary_label(
        &mut diag,
        format!("`then` branch is {}", then_shape.describe()),
    );
    env.push_diag(diag);
}

pub(super) fn emit_branch_shape_mismatch(
    env: &mut TypeEnv,
    ref_span: Span,
    ref_shape: BranchShape,
    other_span: Span,
    other_shape: BranchShape,
    kind: &str,
) {
    let mut diag = DiagDoc::error(
        E_BRANCH_SHAPE_MISMATCH,
        other_span,
        format!(
            "{kind} branches disagree on block shape: expected {}, found {}",
            ref_shape.describe(),
            other_shape.describe()
        ),
    )
    .with_secondary_label(ref_span, format!("earlier branch is {}", ref_shape.describe()))
    .with_note(
        "every reachable branch of an `if`/`else` or `match` must agree on its external block shape: all Form 0 (empty), all Form 1/3 (bare expression), or all Form 2 (exposed-bindings record)",
    );
    set_primary_label(
        &mut diag,
        format!("this branch is {}", other_shape.describe()),
    );
    env.push_diag(diag);
}

#[expect(
    clippy::too_many_arguments,
    reason = "binding mismatch diagnostic threads env, interner, source, spans, missing/extra names, and extra binding spans"
)]
pub(super) fn emit_branch_binding_mismatch(
    env: &mut TypeEnv,
    interner: &Interner,
    source: Option<&str>,
    ref_span: Span,
    other_span: Span,
    missing: &[SymId],
    extra: &[SymId],
    extra_bind_spans: &[Span],
    kind: &str,
) {
    let fmt_syms = |syms: &[SymId]| -> String {
        syms.iter()
            .map(|&s| format!("`{}`", interner.resolve(s).unwrap_or("?")))
            .collect::<Vec<_>>()
            .join(", ")
    };
    let detail = if !missing.is_empty() && !extra.is_empty() {
        format!("missing {}; extra {}", fmt_syms(missing), fmt_syms(extra))
    } else if !missing.is_empty() {
        format!("missing {}", fmt_syms(missing))
    } else {
        format!("extra {}", fmt_syms(extra))
    };
    let mut diag = DiagDoc::error(
        E_BRANCH_BINDING_MISMATCH,
        other_span,
        format!("{kind} Form 2 branches disagree on exposed bindings ({detail})"),
    )
    .with_secondary_label(ref_span, "reference branch exposes a different binding set")
    .with_note(
        "every reachable Form 2 exposed-bindings branch must bind the exact same set of non-`local` names; mark branch-private helpers `local`",
    );
    set_primary_label(&mut diag, format!("exposed bindings mismatch: {detail}"));
    if missing.is_empty()
        && !extra.is_empty()
        && !extra_bind_spans.is_empty()
        && extra_bind_spans.iter().all(|sp| !sp.is_synthetic())
    {
        let mut edits = Vec::with_capacity(extra_bind_spans.len());
        let mut seen_spans: FastHashSet<Span> = FastHashSet::default();
        for &sp in extra_bind_spans {
            let ins = Span::new(sp.file, sp.start, sp.start);
            if seen_spans.insert(ins) {
                edits.push(TextEdit {
                    span: ins,
                    replacement: "local ".to_owned(),
                });
            }
        }
        push_verified_repair(
            &mut diag,
            source,
            RepairOption::multi(
                format!("mark extra binding(s) {} as `local`", fmt_syms(extra)),
                edits,
            )
            .with_safety(RepairSafety::BehaviorPreserving),
        );
    }
    env.push_diag(diag);
}
