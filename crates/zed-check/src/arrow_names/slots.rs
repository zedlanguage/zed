//! Unified `O(K)` call-site argument order validation and slot assignment
//! shared across direct, overloaded, UFCS, indirect, and builtin calls (`R9-04c` `A7`).

#![forbid(unsafe_code)]

use zed_diag::{DiagDoc, Label};
use zed_hash::FastHashMap;
use zed_intern::{Interner, SymId};
use zed_span::Span;

use crate::arrow_names::{E_DUPLICATE_ARG, E_POSITIONAL_AFTER_NAMED, E_UNKNOWN_ARG};
use crate::calls::ResolvedCallArg;
use crate::diag::E_ARITY_MISMATCH;
use crate::diag_constraints::push_constrained_diag;
use crate::env::{FnSig, TypeEnv};

/// Structured call-site slot assignment error returned by [`assign_named_slots`].
#[derive(Clone, Debug, PartialEq, Eq)]
pub enum SlotAssignError {
    /// Positional (unnamed) argument appeared after a named or punned argument.
    PositionalAfterNamed {
        /// Zero-based index of the offending argument in `args`.
        arg_idx: usize,
        /// Source span of the offending positional argument.
        span: Span,
    },
    /// Same parameter slot supplied more than once.
    DuplicateArg {
        /// Zero-based formal parameter slot index.
        slot: usize,
        /// Optional duplicate parameter label.
        label: Option<SymId>,
        /// Source span of the earlier argument filling `slot`.
        first_span: Span,
        /// Source span of the duplicate argument.
        dup_span: Span,
    },
    /// Named label matched no parameter (or target arrow is unnamed).
    UnknownArg {
        /// Unrecognized argument label.
        label: SymId,
        /// Source span of the offending argument.
        span: Span,
        /// `true` when callee is an unnamed arrow type `(T1, T2) -> R`.
        unnamed_callee: bool,
    },
    /// More arguments supplied than callee's maximum arity.
    TooManyArgs {
        /// Maximum accepted arity.
        max: usize,
        /// Total supplied argument count.
        found: usize,
        /// Span of the first excess argument.
        span: Span,
    },
    /// Required (non-defaulted) parameter slot was omitted.
    MissingRequired {
        /// Zero-based formal parameter slot index.
        slot: usize,
        /// Parameter name when known.
        name: Option<SymId>,
    },
}

/// Callee-independent `O(K)` call-argument order and duplicate-label pre-check.
///
/// Emits `E_POSITIONAL_AFTER_NAMED` for any unnamed argument after a labeled
/// argument and `E_DUPLICATE_ARG` for any repeated label, returning `true` iff
/// the call argument list is syntactically well-ordered.
pub fn validate_call_arg_order(
    env: &mut TypeEnv,
    interner: &Interner,
    args: &[ResolvedCallArg],
) -> bool {
    let mut ok = true;
    let mut seen_named = false;
    let mut small_labels: Vec<(SymId, Span)> = Vec::new();
    let mut map_labels: Option<FastHashMap<SymId, Span>> = (args.len() > 16)
        .then(|| FastHashMap::with_capacity_and_hasher(args.len(), Default::default()));

    for arg in args {
        let Some(lbl) = arg.label else {
            if seen_named {
                let d = DiagDoc::error(
                    E_POSITIONAL_AFTER_NAMED,
                    arg.span,
                    "positional argument cannot follow a named argument",
                );
                push_constrained_diag(env, interner, d);
                ok = false;
            }
            continue;
        };
        seen_named = true;
        let prev = if let Some(ref mut map) = map_labels {
            map.insert(lbl, arg.span)
        } else if let Some(&(_, sp)) = small_labels.iter().find(|(s, _)| *s == lbl) {
            Some(sp)
        } else {
            small_labels.push((lbl, arg.span));
            None
        };
        if let Some(first_span) = prev {
            let lname = interner.resolve(lbl).unwrap_or("?");
            let mut d = DiagDoc::error(
                E_DUPLICATE_ARG,
                arg.span,
                format!("argument `{lname}` supplied more than once"),
            );
            d.labels
                .push(Label::secondary(first_span, "first supplied here"));
            push_constrained_diag(env, interner, d);
            ok = false;
        }
    }
    ok
}

/// Assigns call `args` (positional prefix followed by optional named suffix) to
/// formal parameter slots in `O(K)` time.
///
/// When `is_method` is `true`, slot `0` is the implicit receiver and is excluded
/// from named-parameter lookup so the receiver type name never leaks as a label.
pub fn assign_named_slots(
    param_names: Option<&[SymId]>,
    defaults: &[bool],
    args: &[ResolvedCallArg],
    is_method: bool,
) -> Result<Vec<Option<usize>>, SlotAssignError> {
    let n = defaults.len();
    let mut slots: Vec<Option<usize>> = vec![None; n];
    let mut idx = 0usize;

    // Phase 1: positional prefix `0..k`.
    while idx < args.len() && args[idx].label.is_none() {
        if idx >= n {
            return Err(SlotAssignError::TooManyArgs {
                max: n,
                found: args.len(),
                span: args[idx].span,
            });
        }
        slots[idx] = Some(idx);
        idx += 1;
    }

    // Phase 2: named suffix `k..args.len()`.
    if idx < args.len() {
        assign_named_suffix(param_names, args, idx, is_method, &mut slots)?;
    }

    // Phase 3: verify every non-defaulted slot is filled.
    for (slot, filled) in slots.iter().enumerate() {
        if filled.is_none() && !defaults[slot] {
            return Err(SlotAssignError::MissingRequired {
                slot,
                name: param_names.and_then(|ps| ps.get(slot).copied()),
            });
        }
    }
    Ok(slots)
}

fn assign_named_suffix(
    param_names: Option<&[SymId]>,
    args: &[ResolvedCallArg],
    start: usize,
    is_method: bool,
    slots: &mut [Option<usize>],
) -> Result<(), SlotAssignError> {
    let min_named_slot = usize::from(is_method);
    let large_index: Option<FastHashMap<SymId, usize>> = param_names.and_then(|ps| {
        (ps.len() > 16).then(|| {
            ps.iter()
                .enumerate()
                .skip(min_named_slot)
                .map(|(i, &s)| (s, i))
                .collect()
        })
    });

    for (arg_idx, arg) in args.iter().enumerate().skip(start) {
        let Some(lbl) = arg.label else {
            return Err(SlotAssignError::PositionalAfterNamed {
                arg_idx,
                span: arg.span,
            });
        };
        let Some(names) = param_names else {
            return Err(SlotAssignError::UnknownArg {
                label: lbl,
                span: arg.span,
                unnamed_callee: true,
            });
        };
        let found_slot = if let Some(ref map) = large_index {
            map.get(&lbl).copied()
        } else {
            names
                .iter()
                .enumerate()
                .skip(min_named_slot)
                .find_map(|(i, &s)| (s == lbl).then_some(i))
        };
        let Some(slot) = found_slot else {
            return Err(SlotAssignError::UnknownArg {
                label: lbl,
                span: arg.span,
                unnamed_callee: false,
            });
        };
        if let Some(prev_idx) = slots[slot] {
            return Err(SlotAssignError::DuplicateArg {
                slot,
                label: Some(lbl),
                first_span: args[prev_idx].span,
                dup_span: arg.span,
            });
        }
        slots[slot] = Some(arg_idx);
    }
    Ok(())
}

/// Convenience wrapper assigning `args` against a concrete [`FnSig`].
pub(crate) fn assign_sig_slots(
    sig: &FnSig,
    args: &[ResolvedCallArg],
) -> Result<Vec<Option<usize>>, SlotAssignError> {
    let names: Vec<SymId> = sig.params.iter().map(|p| p.name).collect();
    let defaults: Vec<bool> = sig.params.iter().map(|p| p.has_default).collect();
    assign_named_slots(Some(&names), &defaults, args, sig.is_method)
}

/// Formats a compact human-readable failure reason for overload mismatch tables.
#[must_use]
pub fn format_slot_error_reason(interner: &Interner, err: &SlotAssignError) -> String {
    match err {
        SlotAssignError::PositionalAfterNamed { .. } => {
            "positional argument cannot follow a named argument".to_owned()
        }
        SlotAssignError::DuplicateArg { slot, label, .. } => {
            if let Some(sym) = label {
                let lname = interner.resolve(*sym).unwrap_or("?");
                format!("parameter `{lname}` supplied more than once")
            } else {
                format!("parameter #{} supplied more than once", slot + 1)
            }
        }
        SlotAssignError::UnknownArg {
            label,
            unnamed_callee,
            ..
        } => {
            let lname = interner.resolve(*label).unwrap_or("?");
            if *unnamed_callee {
                format!("callee has unnamed parameters; cannot pass `{lname}:` by label")
            } else {
                format!("candidate has no parameter named `{lname}`")
            }
        }
        SlotAssignError::TooManyArgs { max, found, .. } => {
            format!("expected at most {max} argument(s), found {found}")
        }
        SlotAssignError::MissingRequired { slot, name } => {
            if let Some(sym) = name {
                let pname = interner.resolve(*sym).unwrap_or("?");
                format!("missing required argument `{pname}`")
            } else {
                format!("missing required argument #{}", slot + 1)
            }
        }
    }
}

/// Emits the exact structured diagnostic (`E_POSITIONAL_AFTER_NAMED`,
/// `E_DUPLICATE_ARG`, `E_UNKNOWN_ARG`, or `E_ARITY_MISMATCH`) for a single-callee
/// [`SlotAssignError`].
pub fn emit_slot_error_diag(
    env: &mut TypeEnv,
    interner: &Interner,
    callee_name: SymId,
    param_names: Option<&[SymId]>,
    is_method: bool,
    err: &SlotAssignError,
    call_span: Span,
) {
    let cname = interner.resolve(callee_name).unwrap_or("function");
    let doc = match err {
        SlotAssignError::PositionalAfterNamed { span, .. } => DiagDoc::error(
            E_POSITIONAL_AFTER_NAMED,
            *span,
            "positional argument cannot follow a named argument",
        ),
        SlotAssignError::DuplicateArg {
            slot,
            label,
            first_span,
            dup_span,
        } => {
            let msg = if let Some(sym) = label {
                let lname = interner.resolve(*sym).unwrap_or("?");
                format!("parameter `{lname}` of `{cname}` supplied more than once")
            } else {
                format!(
                    "parameter #{} of `{cname}` supplied more than once",
                    slot + 1
                )
            };
            let mut d = DiagDoc::error(E_DUPLICATE_ARG, *dup_span, msg);
            d.labels
                .push(Label::secondary(*first_span, "first supplied here"));
            d
        }
        SlotAssignError::UnknownArg {
            label,
            span,
            unnamed_callee,
        } => build_unknown_arg_diag(
            interner,
            cname,
            param_names,
            is_method,
            *label,
            *span,
            *unnamed_callee,
        ),
        SlotAssignError::TooManyArgs { max, found, .. } => DiagDoc::error(
            E_ARITY_MISMATCH,
            call_span,
            format!("`{cname}` expects at most {max} argument(s), found {found}"),
        ),
        SlotAssignError::MissingRequired { slot, name } => {
            let msg = if let Some(sym) = name {
                let pname = interner.resolve(*sym).unwrap_or("?");
                format!("missing required argument `{pname}` for `{cname}`")
            } else {
                format!("missing required argument #{} for `{cname}`", slot + 1)
            };
            DiagDoc::error(E_ARITY_MISMATCH, call_span, msg)
        }
    };
    push_constrained_diag(env, interner, doc);
}

fn build_unknown_arg_diag(
    interner: &Interner,
    cname: &str,
    param_names: Option<&[SymId]>,
    is_method: bool,
    label: SymId,
    span: Span,
    unnamed_callee: bool,
) -> DiagDoc {
    let lname = interner.resolve(label).unwrap_or("?");
    if unnamed_callee {
        let mut d = DiagDoc::error(
            E_UNKNOWN_ARG,
            span,
            format!("cannot pass named argument `{lname}:` to unnamed function type"),
        );
        d.notes
            .push("pass arguments positionally when calling an unnamed arrow type".to_owned());
        return d;
    }
    let mut d = DiagDoc::error(
        E_UNKNOWN_ARG,
        span,
        format!("`{cname}` has no parameter named `{lname}`"),
    );
    if let Some(names) = param_names {
        let avail: Vec<&str> = names
            .iter()
            .skip(usize::from(is_method))
            .filter_map(|&s| interner.resolve(s))
            .collect();
        if !avail.is_empty() {
            if let Some(suggestion) = nearest_param_name(lname, &avail) {
                d.notes.push(format!("did you mean `{suggestion}:`?"));
            }
            d.notes
                .push(format!("available parameters: {}", avail.join(", ")));
        }
    }
    d
}

fn nearest_param_name<'a>(target: &str, candidates: &[&'a str]) -> Option<&'a str> {
    let mut best: Option<(&'a str, usize)> = None;
    let mut tie = false;
    for &cand in candidates {
        let dist = edit_distance_small(target.as_bytes(), cand.as_bytes());
        if dist <= 2 {
            match best {
                None => best = Some((cand, dist)),
                Some((_, bd)) if dist < bd => {
                    best = Some((cand, dist));
                    tie = false;
                }
                Some((_, bd)) if dist == bd => tie = true,
                _ => {}
            }
        }
    }
    (!tie).then(|| best.map(|(s, _)| s)).flatten()
}

fn edit_distance_small(a: &[u8], b: &[u8]) -> usize {
    if a.len().abs_diff(b.len()) > 2 {
        return 3;
    }
    let mut prev: Vec<usize> = (0..=b.len()).collect();
    let mut curr = vec![0usize; b.len() + 1];
    for (i, &ca) in a.iter().enumerate() {
        curr[0] = i + 1;
        for (j, &cb) in b.iter().enumerate() {
            let cost = usize::from(ca != cb);
            curr[j + 1] = (prev[j + 1] + 1).min(curr[j] + 1).min(prev[j] + cost);
        }
        std::mem::swap(&mut prev, &mut curr);
    }
    prev[b.len()]
}

/// Emits a uniform `E_UNKNOWN_ARG` or `E_DUPLICATE_ARG` when every overload
/// candidate fails slot assignment on the exact same unknown/duplicate label.
pub(crate) fn emit_uniform_multi_slot_diag(
    env: &mut TypeEnv,
    interner: &Interner,
    callee_name: SymId,
    call_span: Span,
    candidates: &[zed_resolve::DefId],
    pure_args: &[ResolvedCallArg],
) -> bool {
    let mut first_err: Option<SlotAssignError> = None;
    for &def_id in candidates {
        let Some(sig) = env.fn_sigs.get(&def_id) else {
            return false;
        };
        match assign_sig_slots(sig, pure_args) {
            Ok(_) => return false,
            Err(e) => match (&first_err, &e) {
                (
                    None,
                    SlotAssignError::UnknownArg { .. } | SlotAssignError::DuplicateArg { .. },
                ) => first_err = Some(e),
                (
                    Some(SlotAssignError::UnknownArg { label: a, .. }),
                    SlotAssignError::UnknownArg { label: b, .. },
                ) if a == b => {}
                (
                    Some(SlotAssignError::DuplicateArg { label: a, .. }),
                    SlotAssignError::DuplicateArg { label: b, .. },
                ) if a == b => {}
                _ => return false,
            },
        }
    }
    if let Some(err) = first_err {
        emit_slot_error_diag(env, interner, callee_name, None, false, &err, call_span);
        return true;
    }
    false
}
