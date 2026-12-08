//! Structured `DiagDoc` builders and verified closed repairs for
//! `E_DUPLICATE_NEXT_STATE_ASSIGN` and `W_REDUNDANT_SELF_NEXT_ASSIGN`
//! (`design/03-05b §3.4`).

#![forbid(unsafe_code)]

use zed_diag::{
    DiagDoc, E_DUPLICATE_NEXT_STATE_ASSIGN, RepairOption, RepairSafety, TextEdit,
    W_REDUNDANT_SELF_NEXT_ASSIGN, repair_remove_redundant_self_next_assign,
};
use zed_intern::SymId;
use zed_span::{BytePos, Span};
use zed_syntax::ast::{AstArena, BindTarget, Decl, Stmt, StmtId};

use crate::env::TypeEnv;
use crate::infer::CheckInputs;
use crate::repairs::verify_repair;

use super::lattice::{ConflictCause, ConflictWitness, display_var_name};

/// Emits `E_DUPLICATE_NEXT_STATE_ASSIGN` with primary/secondary labels, causal
/// derivation step, explanatory note naming the cause path, and verified repairs.
pub(super) fn emit_duplicate_write(
    env: &mut TypeEnv,
    inputs: &CheckInputs<'_>,
    witness: ConflictWitness,
) {
    let name = display_var_name(inputs.interner, witness.var);
    let mut diag = DiagDoc::error(
        E_DUPLICATE_NEXT_STATE_ASSIGN,
        witness.second,
        format!("duplicate next-state assignment to `{name}'` in the same loop iteration"),
    );
    set_primary_label(
        &mut diag,
        format!(
            "next-state variable `{name}'` may already be assigned on a reachable path in this loop iteration"
        ),
    );
    attach_cause_details(&mut diag, witness, name);
    attach_verified_repairs(&mut diag, inputs, witness, name);
    env.push_diag(diag);
}

/// Emits `W_REDUNDANT_SELF_NEXT_ASSIGN` on a no-op `x' = x;` statement targeting
/// the same unshadowed loop-carried binding, with a verified deletion repair.
pub(super) fn emit_redundant_self_assign(
    env: &mut TypeEnv,
    inputs: &CheckInputs<'_>,
    var: SymId,
    stmt_span: Span,
) {
    let name = display_var_name(inputs.interner, var);
    let msg = format!(
        "redundant self-assignment `{name}' = {name}` has no effect; loop state variables carry forward automatically"
    );
    let mut diag = DiagDoc::warning(W_REDUNDANT_SELF_NEXT_ASSIGN, stmt_span, msg.clone());
    set_primary_label(&mut diag, msg);
    diag = diag.with_note(
        "any loop variable not assigned on a reachable branch implicitly carries forward its prior-iteration value; branch field-set equality applies only to dot-exposed `.field` bindings",
    );
    push_verified_repair(
        &mut diag,
        inputs.source,
        repair_remove_redundant_self_next_assign(stmt_span, name),
    );
    env.push_diag(diag);
}

fn set_primary_label(diag: &mut DiagDoc, message: String) {
    if let Some(first) = diag.labels.first_mut() {
        first.message = message;
    }
}

fn push_verified_repair(diag: &mut DiagDoc, source: Option<&str>, opt: RepairOption) {
    if let Some(first) = opt.edits.first()
        && !first.span.is_synthetic()
        && verify_repair(&opt, source, first.span)
    {
        diag.repairs.push(opt);
    }
}

fn attach_cause_details(diag: &mut DiagDoc, witness: ConflictWitness, name: &str) {
    match witness.cause {
        ConflictCause::Sequential => {
            if witness.first != witness.second {
                diag.labels.push(zed_diag::Label::secondary(
                    witness.first,
                    format!("earlier reachable assignment to `{name}'` in the same iteration"),
                ));
            }
            diag.derivation.push(zed_diag::DerivationStep::new(
                Some(witness.first),
                format!("sequential statements write `{name}'` more than once along the same path"),
            ));
            diag.notes.push(format!(
                "cause: sequential statements assign `{name}'` more than once on one iteration path; compute intermediate steps in a bare local binding (`{name}_step = ...;`) and commit `{name}'` once"
            ));
        }
        ConflictCause::BranchThenAfter => {
            diag.labels.push(zed_diag::Label::secondary(
                witness.first,
                format!("earlier reachable assignment to `{name}'` in the same iteration"),
            ));
            diag.derivation.push(zed_diag::DerivationStep::new(
                Some(witness.first),
                format!(
                    "fall-through from an `if`/`match`/short-circuit branch reaches a second assignment to `{name}'`"
                ),
            ));
            diag.notes.push(format!(
                "cause: fall-through from a conditional branch reaches a trailing assignment to `{name}'`; place the trailing update in a mutually exclusive `else` arm or compute a local intermediate before a single `{name}' = ...;` commit"
            ));
        }
        ConflictCause::NestedExprAndStmt => {
            diag.labels.push(zed_diag::Label::secondary(
                witness.first,
                format!("earlier reachable assignment to `{name}'` in the same iteration"),
            ));
            diag.derivation.push(zed_diag::DerivationStep::new(
                Some(witness.first),
                format!(
                    "an expression nested inside the right-hand side already assigns `{name}'` before the enclosing `{name}' = ...` commits"
                ),
            ));
            diag.notes.push(format!(
                "cause: right-hand side nested inside `{name}' = ...` also assigns `{name}'`; use a bare local inside the nested block and assign `{name}'` once"
            ));
        }
        ConflictCause::InnerLoopMultiTrip(inner_loop_span) => {
            if witness.first != witness.second {
                diag.labels.push(zed_diag::Label::secondary(
                    witness.first,
                    format!("earlier reachable assignment to `{name}'` in the same iteration"),
                ));
            }
            diag.labels.push(zed_diag::Label::secondary(
                inner_loop_span,
                format!(
                    "inner loop may execute more than once per outer iteration, writing `{name}'` multiple times"
                ),
            ));
            diag.derivation.push(zed_diag::DerivationStep::new(
                Some(inner_loop_span),
                format!(
                    "multi-trip inner loop writes outer loop state variable `{name}'` across inner iterations"
                ),
            ));
            diag.notes.push(format!(
                "cause: multi-trip inner loop writes outer state variable `{name}'`; accumulate inside an inner loop-local `initial acc = {name};` returning `acc` and commit once in the outer loop (`{name}' = loop ... {{ initial acc = {name}; ...; acc }};`)"
            ));
        }
    }
}

fn attach_verified_repairs(
    diag: &mut DiagDoc,
    inputs: &CheckInputs<'_>,
    witness: ConflictWitness,
    name: &str,
) {
    match witness.cause {
        ConflictCause::Sequential => attach_sequential_repairs(diag, inputs, witness, name),
        ConflictCause::BranchThenAfter => {
            if let Some(if_span) = witness.branch_if_span
                && witness.second_stmt.is_some()
                && let Some(opt) =
                    repair_wrap_trailing_in_else(inputs.source, if_span, witness.second, name)
            {
                push_verified_repair(diag, inputs.source, opt);
            }
            if witness.second_stmt.is_some() {
                push_verified_repair(
                    diag,
                    inputs.source,
                    RepairOption::single(
                        witness.second,
                        "",
                        format!("remove the trailing duplicate assignment to `{name}'`"),
                    )
                    .with_safety(RepairSafety::LocalControlOrFallback),
                );
            }
        }
        ConflictCause::NestedExprAndStmt => {
            if let Some(opt) = repair_prime_to_local_step(
                inputs.ast,
                inputs.source,
                witness.first_stmt,
                witness.first,
                name,
            ) {
                push_verified_repair(diag, inputs.source, opt);
            }
            if witness.first_stmt.is_some() && witness.first != witness.second {
                push_verified_repair(
                    diag,
                    inputs.source,
                    RepairOption::single(
                        witness.first,
                        "",
                        format!(
                            "remove the inner assignment to `{name}'` inside the right-hand side"
                        ),
                    )
                    .with_safety(RepairSafety::LocalControlOrFallback),
                );
            }
        }
        ConflictCause::InnerLoopMultiTrip(_) => {}
    }
}

fn attach_sequential_repairs(
    diag: &mut DiagDoc,
    inputs: &CheckInputs<'_>,
    witness: ConflictWitness,
    name: &str,
) {
    if witness.first == witness.second {
        if let Some(opt) = repair_multi_target_dup(inputs.source, witness.second, name) {
            push_verified_repair(diag, inputs.source, opt);
        }
        return;
    }
    if let Some(opt) = repair_prime_to_local_step(
        inputs.ast,
        inputs.source,
        witness.first_stmt,
        witness.first,
        name,
    ) {
        push_verified_repair(diag, inputs.source, opt);
    }
    if witness.first_stmt.is_some() {
        push_verified_repair(
            diag,
            inputs.source,
            RepairOption::single(
                witness.first,
                "",
                format!("remove the overwritten earlier assignment to `{name}'`"),
            )
            .with_safety(RepairSafety::LocalControlOrFallback),
        );
    }
}

fn stmt_is_single_primed_bind(ast: &AstArena, sid: StmtId) -> bool {
    match ast.stmt(sid) {
        Some(Stmt::Bind { targets, .. }) => matches!(targets.as_slice(), [BindTarget::Name(_)]),
        Some(Stmt::Decl(did)) => {
            let mut cur = *did;
            while let Some(Decl::Annotated { decl, .. }) = ast.decl(cur) {
                cur = *decl;
            }
            matches!(
                ast.decl(cur),
                Some(Decl::Bind { targets, .. }) if matches!(targets.as_slice(), [BindTarget::Name(_)])
            )
        }
        _ => false,
    }
}

fn lhs_slice(source: Option<&str>, span: Span) -> Option<(&str, usize)> {
    let src = source?;
    let start = span.start.as_usize();
    let end = span.end.as_usize().min(src.len());
    src.get(start..end)
        .and_then(|text| text.find('=').and_then(|eq| text.get(..eq)))
        .map(|lhs| (lhs, start))
}

fn byte_span(span: Span, lo: usize, hi: usize) -> Option<Span> {
    let s = u32::try_from(lo).ok();
    let e = u32::try_from(hi).ok();
    s.zip(e)
        .map(|(a, b)| Span::new(span.file, BytePos(a), BytePos(b)))
}

fn repair_prime_to_local_step(
    ast: &AstArena,
    source: Option<&str>,
    stmt: Option<StmtId>,
    span: Span,
    name: &str,
) -> Option<RepairOption> {
    let sid = stmt?;
    if !stmt_is_single_primed_bind(ast, sid) {
        return None;
    }
    let (lhs, start) = lhs_slice(source, span)?;
    let needle = format!("{name}'");
    lhs.find(&needle)
        .and_then(|off| byte_span(span, start + off + name.len(), start + off + needle.len()))
        .map(|prime_span| {
            RepairOption::single(
                prime_span,
                "_step",
                format!(
                    "convert earlier `{name}'` assignment into a bare local helper `{name}_step`"
                ),
            )
            .with_safety(RepairSafety::LocalControlOrFallback)
        })
}

fn repair_multi_target_dup(source: Option<&str>, span: Span, name: &str) -> Option<RepairOption> {
    let (lhs, start) = lhs_slice(source, span)?;
    let needle = format!("{name}'");
    lhs.find(&needle)
        .and_then(|first_off| {
            let after = first_off + needle.len();
            lhs.get(after..)
                .and_then(|rest| rest.find(&needle))
                .and_then(|rel| {
                    byte_span(
                        span,
                        start + after + rel,
                        start + after + rel + needle.len(),
                    )
                })
        })
        .map(|dup_span| {
            RepairOption::single(
                dup_span,
                "_",
                format!("replace duplicate target `{name}'` with wildcard `_`"),
            )
            .with_safety(RepairSafety::LocalControlOrFallback)
        })
}

fn repair_wrap_trailing_in_else(
    source: Option<&str>,
    if_span: Span,
    second_span: Span,
    name: &str,
) -> Option<RepairOption> {
    let src = source?;
    let if_end = if_span.end.as_usize();
    let sec_start = second_span.start.as_usize();
    let valid_gap = if_span.file == second_span.file
        && if_span.end <= second_span.start
        && src
            .get(if_span.start.as_usize()..if_end)
            .is_some_and(|s| s.ends_with('}'))
        && src
            .get(if_end..sec_start)
            .is_some_and(|s| s.bytes().all(|b| b == b';' || b.is_ascii_whitespace()));
    valid_gap.then(|| {
        let close_at = Span::new(second_span.file, second_span.end, second_span.end);
        RepairOption::multi(
            format!("move trailing `{name}'` assignment into an `else {{ ... }}` branch"),
            vec![
                TextEdit {
                    span: Span::new(if_span.file, if_span.end, second_span.start),
                    replacement: " else { ".to_owned(),
                },
                TextEdit {
                    span: close_at,
                    replacement: " };".to_owned(),
                },
            ],
        )
        .with_safety(RepairSafety::LocalControlOrFallback)
    })
}
