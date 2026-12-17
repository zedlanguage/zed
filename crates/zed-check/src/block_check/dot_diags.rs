//! Rich diagnostics and verified closed repairs for default-local /
//! dot-exposed (`R9-04`) block errors: `E_BLOCK_BARE_WITH_EXPOSED`,
//! `E_BRANCH_EXPOSED_MISMATCH`, and `E_DOT_EXPOSED_UNBOUND_BLOCK`.

#![forbid(unsafe_code)]

use zed_diag::{
    DiagDoc, E_BLOCK_BARE_WITH_EXPOSED, E_BRANCH_EXPOSED_MISMATCH, E_DOT_EXPOSED_UNBOUND_BLOCK,
    RepairOption, RepairSafety, TextEdit,
};
use zed_intern::{Interner, SymId};
use zed_span::{BytePos, Span};

use crate::env::TypeEnv;
use crate::infer::CheckInputs;

use super::diags::{
    BareExprInfo, UnmaskedBindingInfo, emit_unmasked_block_binding, push_verified_repair,
    set_primary_label,
};
use super::dot_assign_active;

/// Computes zero-width-safe deletions of every binder-exposure `.` in the
/// left-hand side of the binding statement spanning `stmt_span`.
///
/// A `.` is an exposure marker iff it is followed by an identifier start,
/// `(`, or `{`, and preceded (ignoring whitespace) by the statement start,
/// `initial`, `(`, `{`, `,`, or `:`.
pub(super) fn strip_dot_edits(source: &str, stmt_span: Span) -> Vec<TextEdit> {
    let start = stmt_span.start.as_usize();
    let end = stmt_span.end.as_usize().min(source.len());
    let Some(text) = source.get(start..end) else {
        return Vec::new();
    };
    let bytes = text.as_bytes();
    let lhs_end = lhs_eq_offset(bytes).unwrap_or(bytes.len());
    let mut edits = Vec::new();
    for i in 0..lhs_end {
        if bytes[i] != b'.' || !dot_follows_binder_start(bytes, i) {
            continue;
        }
        let next = bytes.get(i + 1).copied().unwrap_or(b' ');
        if next == b'_' && !bytes.get(i + 2).is_some_and(|c| c.is_ascii_alphanumeric()) {
            continue;
        }
        if !(next.is_ascii_alphabetic() || next == b'_' || next == b'(' || next == b'{') {
            continue;
        }
        let pos = u32::try_from(start + i).unwrap_or(u32::MAX);
        edits.push(TextEdit {
            span: Span::new(stmt_span.file, BytePos(pos), BytePos(pos.saturating_add(1))),
            replacement: String::new(),
        });
    }
    edits
}

fn lhs_eq_offset(bytes: &[u8]) -> Option<usize> {
    let mut depth = 0i32;
    for (i, &b) in bytes.iter().enumerate() {
        match b {
            b'(' | b'[' | b'{' => depth += 1,
            b')' | b']' | b'}' => depth -= 1,
            b'=' if depth <= 0 => {
                let prev = if i == 0 { b' ' } else { bytes[i - 1] };
                let next = bytes.get(i + 1).copied().unwrap_or(b' ');
                if !matches!(prev, b'=' | b'!' | b'<' | b'>') && !matches!(next, b'=' | b'>') {
                    return Some(i);
                }
            }
            _ => {}
        }
    }
    None
}

fn dot_follows_binder_start(bytes: &[u8], dot: usize) -> bool {
    let mut j = dot;
    while j > 0 && bytes[j - 1].is_ascii_whitespace() {
        j -= 1;
    }
    if j == 0 {
        return true;
    }
    if matches!(bytes[j - 1], b'(' | b'{' | b',' | b':') {
        return true;
    }
    j >= 7 && &bytes[j - 7..j] == b"initial"
}

/// Builds a verified multi-edit repair stripping every exposure `.` inside `spans`.
fn strip_dots_repair(
    source: Option<&str>,
    spans: &[Span],
    desc: &str,
    safety: RepairSafety,
) -> Option<RepairOption> {
    let src = source?;
    let mut seen = zed_hash::FastHashSet::default();
    let edits: Vec<TextEdit> = spans
        .iter()
        .filter(|s| !s.is_synthetic() && seen.insert(**s))
        .flat_map(|&s| strip_dot_edits(src, s))
        .collect();
    (!edits.is_empty()).then(|| RepairOption::multi(desc, edits).with_safety(safety))
}

fn fmt_names(interner: &Interner, syms: &[SymId]) -> String {
    syms.iter()
        .map(|&s| format!("`.{}`", interner.resolve(s).unwrap_or("?")))
        .collect::<Vec<_>>()
        .join(", ")
}

/// Emits `E_BLOCK_BARE_WITH_EXPOSED` under `DotAssign` mode (or the legacy
/// `E_UNMASKED_BLOCK_BINDING` otherwise) for a block mixing exposed fields
/// with a bare return expression.
pub(super) fn emit_bare_with_exposed(
    env: &mut TypeEnv,
    inputs: &CheckInputs<'_>,
    exposed: &[UnmaskedBindingInfo],
    bare: BareExprInfo,
) {
    if !dot_assign_active(inputs.ast) {
        emit_unmasked_block_binding(env, inputs.interner, inputs.source, exposed, bare);
        return;
    }
    let Some(&first) = exposed.first() else {
        return;
    };
    let names: Vec<SymId> = exposed.iter().map(|u| u.name).collect();
    let mut diag = DiagDoc::error(
        E_BLOCK_BARE_WITH_EXPOSED,
        first.stmt_span,
        format!(
            "dot-exposed binding {} is not allowed in a block with a bare return expression",
            fmt_names(inputs.interner, &names)
        ),
    )
    .with_secondary_label(
        bare.expr_span,
        "bare (non-assignment) expression returned by this block — makes exposed record fields unreachable",
    )
    .with_note(
        "a block either exposes `.field` bindings as a closed record (Form 2, no bare expression) or returns one bare expression with only block-local bindings (Form 3); nested Form 2 conditionals are never merged with direct `.field` bindings",
    );
    set_primary_label(
        &mut diag,
        "dot-exposed binding is not allowed in a block with a bare return expression",
    );
    let mut seen_lbl = zed_hash::FastHashSet::default();
    seen_lbl.insert(first.stmt_span);
    for extra in &exposed[1..] {
        if seen_lbl.insert(extra.stmt_span) {
            diag = diag.with_secondary_label(extra.stmt_span, "also dot-exposed in this block");
        }
    }
    let spans: Vec<Span> = exposed.iter().map(|u| u.stmt_span).collect();
    if let Some(opt) = strip_dots_repair(
        inputs.source,
        &spans,
        "strip the leading `.` so every binding is block-local (Form 3)",
        RepairSafety::BehaviorPreserving,
    ) {
        push_verified_repair(&mut diag, inputs.source, opt);
    }
    if !bare.remove_span.is_synthetic() {
        push_verified_repair(
            &mut diag,
            inputs.source,
            RepairOption::single(
                bare.remove_span,
                "",
                "remove the bare expression to return the exposed-field record (Form 2)",
            )
            .with_safety(RepairSafety::ApiChanging),
        );
    }
    env.push_diag(diag);
}

/// Emits hard error `E_DOT_EXPOSED_UNBOUND_BLOCK` for dot-exposed bindings
/// inside a construct whose record value is never bound or consumed.
pub(super) fn emit_dot_exposed_unbound(
    env: &mut TypeEnv,
    inputs: &CheckInputs<'_>,
    binding_spans: &[Span],
    construct: Span,
    context: &str,
    bindable: bool,
) {
    let primary = binding_spans.first().copied().unwrap_or(construct);
    let mut diag = DiagDoc::error(
        E_DOT_EXPOSED_UNBOUND_BLOCK,
        primary,
        format!("dot-exposed binding inside a {context} has no receiving value"),
    )
    .with_secondary_label(
        construct,
        format!("this {context} is never bound or consumed — its exposed record is discarded"),
    )
    .with_note(
        "`.x = ...;` is only valid inside a block whose record value is bound or consumed (e.g. `r = { .x = 1; };`); write a bare `x = ...;` for a block-local helper",
    );
    set_primary_label(&mut diag, "dot-exposed binding has no receiving value");
    for &sp in binding_spans.iter().skip(1) {
        diag = diag.with_secondary_label(sp, "also dot-exposed here");
    }
    if let Some(opt) = strip_dots_repair(
        inputs.source,
        binding_spans,
        "strip the leading `.` to make the binding block-local",
        RepairSafety::BehaviorPreserving,
    ) {
        push_verified_repair(&mut diag, inputs.source, opt);
    }
    if bindable && !construct.is_synthetic() {
        let at = Span::new(construct.file, construct.start, construct.start);
        push_verified_repair(
            &mut diag,
            inputs.source,
            RepairOption::single(
                at,
                "res = ",
                "bind the exposed record to a value (`res = ...;`)",
            )
            .with_safety(RepairSafety::ApiChanging),
        );
    }
    env.push_diag(diag);
}

/// Emits `E_BRANCH_EXPOSED_MISMATCH` for branches exposing different field sets.
#[expect(
    clippy::too_many_arguments,
    reason = "field-set diff diagnostic threads env, inputs, both branch spans, both diffs, repair spans, and construct label"
)]
pub(super) fn emit_branch_exposed_mismatch(
    env: &mut TypeEnv,
    inputs: &CheckInputs<'_>,
    ref_span: Span,
    other_span: Span,
    missing: &[SymId],
    extra: &[SymId],
    extra_bind_spans: &[Span],
    kind: &str,
) {
    let detail = match (missing.is_empty(), extra.is_empty()) {
        (false, false) => format!(
            "missing {}; extra {}",
            fmt_names(inputs.interner, missing),
            fmt_names(inputs.interner, extra)
        ),
        (false, true) => format!("missing {}", fmt_names(inputs.interner, missing)),
        _ => format!("extra {}", fmt_names(inputs.interner, extra)),
    };
    let mut diag = DiagDoc::error(
        E_BRANCH_EXPOSED_MISMATCH,
        other_span,
        format!("{kind} branches expose different dot-exposed field sets ({detail})"),
    )
    .with_secondary_label(ref_span, "reference exposed field set comes from this branch")
    .with_note(
        "every reachable branch of a Form 2 conditional must expose exactly the same `.field` set; outer-scope `x' = ...` updates never participate",
    );
    set_primary_label(
        &mut diag,
        format!("this branch exposes a different field set ({detail})"),
    );
    if missing.is_empty()
        && let Some(opt) = strip_dots_repair(
            inputs.source,
            extra_bind_spans,
            "strip the leading `.` on the extra exposed bindings",
            RepairSafety::LocalControlOrFallback,
        )
    {
        push_verified_repair(&mut diag, inputs.source, opt);
    }
    env.push_diag(diag);
}

/// Emits `E_BRANCH_EXPOSED_MISMATCH` for a one-armed `if c { .x = ...; }`.
pub(super) fn emit_one_armed_exposed_mismatch(
    env: &mut TypeEnv,
    inputs: &CheckInputs<'_>,
    if_span: Span,
    then_span: Span,
    fields: &[SymId],
    bind_spans: &[Span],
) {
    let mut diag = DiagDoc::error(
        E_BRANCH_EXPOSED_MISMATCH,
        then_span,
        format!(
            "one-armed `if` exposes {} on `then`, but the omitted `else` exposes no fields",
            fmt_names(inputs.interner, fields)
        ),
    )
    .with_secondary_label(if_span, "omitted `else` behaves as an implicit empty block `{}`")
    .with_note(
        "add an `else` branch exposing the same `.field` set, or strip the leading `.` so the `then` branch is effect-only",
    );
    set_primary_label(
        &mut diag,
        "`then` branch exposes fields the implicit `else` lacks",
    );
    if let Some(opt) = strip_dots_repair(
        inputs.source,
        bind_spans,
        "strip the leading `.` on the `then` branch bindings",
        RepairSafety::LocalControlOrFallback,
    ) {
        push_verified_repair(&mut diag, inputs.source, opt);
    }
    env.push_diag(diag);
}
