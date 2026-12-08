//! Struct invertibility checks and strictly iterative `O(V + E)` fixed binary
//! bit-width analysis for [`super::verify_binary`].

#![forbid(unsafe_code)]

use std::collections::BTreeSet;

use super::error::GrammarVerifyError;
use super::ir::{GExpr, GExprId, GrammarFacet, GrammarMode, RepeatKind, RuleKind, UserGrammarSpec};
use super::verify::RuleIndex;

/// Checks invertibility: in struct rules, every variable (non-constant-literal)
/// item must be captured by a unique field name within its sequence.
pub(super) fn check_invertibility(
    spec: &UserGrammarSpec,
    _index: &RuleIndex,
    mode: GrammarMode,
) -> Result<(), GrammarVerifyError> {
    for rule in &spec.rules {
        if !matches!(rule.kind, RuleKind::StructPhrase | RuleKind::BinaryStruct) {
            continue;
        }
        let rname = spec.sym_str(rule.name);
        match &spec.exprs[rule.body.0 as usize] {
            GExpr::Choice { start, len } => {
                for &alt in spec.child_slice(*start, *len) {
                    check_struct_seq_invertible(spec, mode, rname, alt)?;
                }
            }
            _ => check_struct_seq_invertible(spec, mode, rname, rule.body)?,
        }
    }
    Ok(())
}

fn is_const_literal(spec: &UserGrammarSpec, mut id: GExprId) -> bool {
    while let GExpr::Item {
        capture: None,
        primary,
        repeat: RepeatKind::One,
        sep: None,
        ..
    } = spec.exprs[id.0 as usize]
    {
        id = primary;
    }
    matches!(
        spec.exprs[id.0 as usize],
        GExpr::Literal(_) | GExpr::BytesLit(_)
    )
}

fn is_pure_token_choice(spec: &UserGrammarSpec, root: GExprId) -> bool {
    let mut stack = vec![root];
    while let Some(id) = stack.pop() {
        match spec.exprs[id.0 as usize] {
            GExpr::Literal(_) | GExpr::CharClass(_) => {}
            GExpr::Item {
                capture: None,
                primary,
                repeat: RepeatKind::One,
                sep: None,
                ..
            } => stack.push(primary),
            GExpr::Choice { start, len } => {
                stack.extend_from_slice(spec.child_slice(start, len));
            }
            _ => return false,
        }
    }
    true
}

fn check_captured_expr_invertible(
    spec: &UserGrammarSpec,
    mode: GrammarMode,
    rname: &str,
    root: GExprId,
) -> Result<(), GrammarVerifyError> {
    let mut stack = vec![root];
    while let Some(id) = stack.pop() {
        match spec.exprs[id.0 as usize] {
            GExpr::Item {
                capture,
                primary,
                sep,
                ..
            } => {
                if capture.is_some() {
                    return Err(GrammarVerifyError::UncapturedVariableItem {
                        rule: rname.to_owned(),
                        item: describe_expr_short(spec, id),
                    });
                }
                if let Some(s) = sep
                    && !is_const_literal(spec, s)
                {
                    return Err(GrammarVerifyError::UncapturedVariableItem {
                        rule: rname.to_owned(),
                        item: describe_expr_short(spec, s),
                    });
                }
                stack.push(primary);
            }
            GExpr::Seq { .. } if mode == GrammarMode::Text => {
                return Err(GrammarVerifyError::UncapturedVariableItem {
                    rule: rname.to_owned(),
                    item: describe_expr_short(spec, id),
                });
            }
            GExpr::Seq { start, len } => {
                stack.extend_from_slice(spec.child_slice(start, len));
            }
            GExpr::Choice { start, len } => {
                if mode == GrammarMode::Text && !is_pure_token_choice(spec, id) {
                    return Err(GrammarVerifyError::UncapturedVariableItem {
                        rule: rname.to_owned(),
                        item: describe_expr_short(spec, id),
                    });
                }
                stack.extend_from_slice(spec.child_slice(start, len));
            }
            GExpr::Literal(_)
            | GExpr::BytesLit(_)
            | GExpr::CharClass(_)
            | GExpr::Scalar(_)
            | GExpr::RuleRef(_) => {}
        }
    }
    Ok(())
}

fn check_struct_seq_invertible(
    spec: &UserGrammarSpec,
    mode: GrammarMode,
    rname: &str,
    mut seq_id: GExprId,
) -> Result<(), GrammarVerifyError> {
    while let GExpr::Item {
        capture: None,
        primary,
        repeat: RepeatKind::One,
        sep: None,
        ..
    } = spec.exprs[seq_id.0 as usize]
    {
        if matches!(spec.exprs[primary.0 as usize], GExpr::Seq { .. }) {
            seq_id = primary;
        } else {
            break;
        }
    }
    let mut seen_fields = BTreeSet::new();
    let items: &[GExprId] = match &spec.exprs[seq_id.0 as usize] {
        GExpr::Seq { start, len } => spec.child_slice(*start, *len),
        _ => std::slice::from_ref(&seq_id),
    };
    for &item_id in items {
        let GExpr::Item {
            capture,
            primary,
            repeat,
            sep,
            ..
        } = &spec.exprs[item_id.0 as usize]
        else {
            continue;
        };
        if let Some(field_sym) = capture {
            if !seen_fields.insert(*field_sym) {
                return Err(GrammarVerifyError::DuplicateCaptureField {
                    rule: rname.to_owned(),
                    field: spec.sym_str(*field_sym).to_owned(),
                });
            }
            if let Some(sep_id) = *sep
                && !is_const_literal(spec, sep_id)
            {
                return Err(GrammarVerifyError::UncapturedVariableItem {
                    rule: rname.to_owned(),
                    item: describe_expr_short(spec, sep_id),
                });
            }
            check_captured_expr_invertible(spec, mode, rname, *primary)?;
            continue;
        }
        let is_const = *repeat == RepeatKind::One
            && sep.is_none()
            && matches!(
                spec.exprs[primary.0 as usize],
                GExpr::Literal(_) | GExpr::BytesLit(_)
            );
        if !is_const {
            return Err(GrammarVerifyError::UncapturedVariableItem {
                rule: rname.to_owned(),
                item: describe_expr_short(spec, *primary),
            });
        }
    }
    Ok(())
}

fn describe_expr_short(spec: &UserGrammarSpec, mut id: GExprId) -> String {
    while let GExpr::Item { primary, .. } = spec.exprs[id.0 as usize] {
        id = primary;
    }
    match &spec.exprs[id.0 as usize] {
        GExpr::Literal(s) => format!("{s:?}"),
        GExpr::BytesLit(b) => format!("bytes(len={})", b.len()),
        GExpr::CharClass(cc) => cc.as_str().to_owned(),
        GExpr::Scalar(sc) => sc.as_str().to_owned(),
        GExpr::RuleRef(sym) => spec.sym_str(*sym).to_owned(),
        GExpr::Choice { .. } => "choice group".to_owned(),
        GExpr::Seq { .. } => "sequence group".to_owned(),
        GExpr::Item { .. } => "item".to_owned(),
    }
}

/// Computes static fixed bit widths for every rule in strictly `O(V + E)` time
/// using bottom-up Kahn topological propagation (cyclic rules remain `None`).
pub(super) fn compute_fixed_bit_widths(
    spec: &UserGrammarSpec,
    index: &RuleIndex,
) -> Vec<Option<u64>> {
    let n = spec.rules.len();
    let mut dependents: Vec<Vec<usize>> = vec![Vec::new(); n];
    let mut unresolved: Vec<usize> = vec![0; n];
    let mut seen_deps = BTreeSet::new();
    let mut stack = Vec::new();

    for (ri, rule) in spec.rules.iter().enumerate() {
        seen_deps.clear();
        stack.clear();
        stack.push(rule.body);
        while let Some(id) = stack.pop() {
            match &spec.exprs[id.0 as usize] {
                GExpr::RuleRef(sym) => {
                    if let Some(dep) = index.lookup(*sym)
                        && seen_deps.insert(dep)
                    {
                        dependents[dep].push(ri);
                        unresolved[ri] += 1;
                    }
                }
                GExpr::Choice { start, len } | GExpr::Seq { start, len } => {
                    stack.extend_from_slice(spec.child_slice(*start, *len));
                }
                GExpr::Item { primary, sep, .. } => {
                    stack.push(*primary);
                    if let Some(s) = sep {
                        stack.push(*s);
                    }
                }
                GExpr::Literal(_) | GExpr::BytesLit(_) | GExpr::CharClass(_) | GExpr::Scalar(_) => {
                }
            }
        }
    }

    let mut widths: Vec<Option<u64>> = vec![None; n];
    let mut ready: Vec<usize> = (0..n).filter(|&ri| unresolved[ri] == 0).collect();
    while let Some(ri) = ready.pop() {
        widths[ri] = fixed_expr_bit_width(spec, index, spec.rules[ri].body, &[], &widths);
        for &owner in &dependents[ri] {
            unresolved[owner] = unresolved[owner].saturating_sub(1);
            if unresolved[owner] == 0 {
                ready.push(owner);
            }
        }
    }
    widths
}

enum WidthTask {
    Enter(GExprId, Option<u64>),
    CombineSeq(usize),
    CombineChoice(usize),
}

/// Strictly iterative post-order computation of static bit width for `root`.
pub(super) fn fixed_expr_bit_width(
    spec: &UserGrammarSpec,
    index: &RuleIndex,
    root: GExprId,
    outer_facets: &[GrammarFacet],
    rule_widths: &[Option<u64>],
) -> Option<u64> {
    let init_bits = extract_bits_facet(outer_facets);
    let mut tasks = vec![WidthTask::Enter(root, init_bits)];
    let mut vals: Vec<Option<u64>> = Vec::new();
    while let Some(task) = tasks.pop() {
        match task {
            WidthTask::Enter(id, bits_override) => {
                if let Some(bits) = bits_override {
                    vals.push(Some(bits));
                    continue;
                }
                step_enter_width(spec, index, id, rule_widths, &mut tasks, &mut vals);
            }
            WidthTask::CombineSeq(count) => {
                let start = vals.len().saturating_sub(count);
                let mut sum = Some(0u64);
                for &w in &vals[start..] {
                    sum = sum.and_then(|acc| w.and_then(|b| acc.checked_add(b)));
                }
                vals.truncate(start);
                vals.push(sum);
            }
            WidthTask::CombineChoice(count) => {
                let start = vals.len().saturating_sub(count);
                let res = vals[start..]
                    .first()
                    .copied()
                    .flatten()
                    .filter(|&first| vals[start + 1..].iter().all(|&w| w == Some(first)));
                vals.truncate(start);
                vals.push(res);
            }
        }
    }
    vals.pop().flatten()
}

fn step_enter_width(
    spec: &UserGrammarSpec,
    index: &RuleIndex,
    id: GExprId,
    rule_widths: &[Option<u64>],
    tasks: &mut Vec<WidthTask>,
    vals: &mut Vec<Option<u64>>,
) {
    match &spec.exprs[id.0 as usize] {
        GExpr::BytesLit(b) => vals.push(Some((b.len() as u64).saturating_mul(8))),
        GExpr::Scalar(sc) => vals.push(sc.binary_bit_width().map(u64::from)),
        GExpr::RuleRef(sym) => vals.push(index.lookup(*sym).and_then(|ri| rule_widths[ri])),
        GExpr::Item {
            primary,
            repeat,
            facets_start,
            facets_len,
            ..
        } => {
            if *repeat != RepeatKind::One {
                vals.push(None);
                return;
            }
            let facets = spec.item_facets(*facets_start, *facets_len);
            if facets
                .iter()
                .any(|f| matches!(f, GrammarFacet::Length(_) | GrammarFacet::Terminated(_)))
            {
                vals.push(None);
                return;
            }
            tasks.push(WidthTask::Enter(*primary, extract_bits_facet(facets)));
        }
        GExpr::Seq { start, len } => {
            let kids = spec.child_slice(*start, *len);
            tasks.push(WidthTask::CombineSeq(kids.len()));
            for &c in kids.iter().rev() {
                tasks.push(WidthTask::Enter(c, None));
            }
        }
        GExpr::Choice { start, len } => {
            let kids = spec.child_slice(*start, *len);
            if kids.is_empty() {
                vals.push(None);
                return;
            }
            tasks.push(WidthTask::CombineChoice(kids.len()));
            for &c in kids.iter().rev() {
                tasks.push(WidthTask::Enter(c, None));
            }
        }
        GExpr::Literal(_) | GExpr::CharClass(_) => vals.push(None),
    }
}

fn extract_bits_facet(facets: &[GrammarFacet]) -> Option<u64> {
    facets.iter().find_map(|f| match f {
        GrammarFacet::Bits(b) => Some(u64::from(*b)),
        _ => None,
    })
}
