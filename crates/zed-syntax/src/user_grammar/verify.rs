//! Iterative `O(V + E)` static verifier facade for [`UserGrammarSpec`]:
//! rule indexing, nullability LFP + rejection (`design/02-02 §7.4`),
//! strict text/binary mode separation (`design/06-01 §1.7.1`), and orchestration
//! of LR, binary-layout, invertibility, and emission-disjointness checks.

#![forbid(unsafe_code)]

use zed_intern::SymId;

use super::charset::CharSet256;
use super::error::GrammarVerifyError;
use super::ir::{
    CharClass, GExpr, GExprId, GrammarFacet, GrammarMode, RelationalConstraint, RepeatKind,
    RuleKind, UserGrammarSpec,
};
use super::verify_binary::{analyze_binary_layouts, check_invertibility};
use super::verify_disjoint::{DisjointCtx, check_emission_disjointness};
use super::verify_lr::{
    RuleGraph, build_rule_graph, compute_lr_ext_sets, run_scc_bottom_up, verify_left_recursion,
};
use super::verify_sets::{compute_continuation_sets, compute_first_sets, compute_follow_sets};

/// Verified per-rule static summary produced by [`verify_user_grammar`].
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct VerifiedRuleInfo {
    /// Rule name.
    pub name: String,
    /// Verified rule kind (with `BinaryStruct` normalized for binary mode).
    pub kind: RuleKind,
    /// Whether this rule can match empty input.
    pub nullable: bool,
    /// Whether this rule participates in a guarded left-recursive SCC.
    pub left_recursive: bool,
    /// Static fixed bit width in binary mode, if constant across all inputs.
    pub fixed_bit_width: Option<u64>,
    /// Leading character/byte set for text `O(1)` dispatch and disjointness checks.
    pub first_set: CharSet256,
    /// Greedy continuation character set for minimal-whitespace canonical printing.
    pub can_continue: CharSet256,
}

/// Complete verification report returned by [`verify_user_grammar`].
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct GrammarVerifyReport {
    /// Strictly separated mode (`Text` or `Binary`).
    pub mode: GrammarMode,
    /// Per-rule summaries in declaration order.
    pub rules: Vec<VerifiedRuleInfo>,
    /// Per-expression nullability table (indexed by `GExprId`).
    pub expr_nullable: Vec<bool>,
    /// Per-expression first-set table (indexed by `GExprId`).
    pub expr_first: Vec<CharSet256>,
    /// Per-expression greedy continuation table (indexed by `GExprId`).
    pub expr_continue: Vec<CharSet256>,
    /// Per-rule left-recursive SCC index (`None` if not left-recursive).
    pub lr_scc_of_rule: Vec<Option<usize>>,
    /// Guarded left-recursive strongly connected components (sorted rule names).
    pub left_recursive_sccs: Vec<Vec<String>>,
    /// Derived relational constraints (`length(f)` and `tagged(f, ...)`).
    pub constraints: Vec<RelationalConstraint>,
}

/// Internal lookup table mapping `SymId` -> `rule_idx` (`u32::MAX` if absent).
pub(super) struct RuleIndex {
    sym_to_rule: Vec<u32>,
}

impl RuleIndex {
    pub(super) fn lookup(&self, sym: SymId) -> Option<usize> {
        let idx = *self.sym_to_rule.get(sym.0 as usize)?;
        (idx != u32::MAX).then_some(idx as usize)
    }
}

/// Statically verifies a parsed [`UserGrammarSpec`] for well-formedness,
/// termination (nullability & guarded LR), strict text/binary separation,
/// explicit binary layout, invertibility, and emission-disjointness.
pub fn verify_user_grammar(
    spec: &UserGrammarSpec,
) -> Result<GrammarVerifyReport, GrammarVerifyError> {
    let index = build_rule_index(spec)?;
    check_undefined_refs(spec, &index)?;
    let mode = verify_strict_mode(spec)?;
    let graph = build_rule_graph(spec, &index);
    let (rule_nullable, expr_nullable) = compute_nullability(spec, &index, &graph)?;
    let (lr_scc_of_rule, left_recursive_sccs) =
        verify_left_recursion(spec, &index, &graph, &expr_nullable)?;
    check_invertibility(spec, &index, mode)?;
    let (fixed_widths, constraints) = analyze_binary_layouts(spec, &index, mode)?;
    let (rule_first, expr_first) = compute_first_sets(spec, &index, &graph, &expr_nullable);
    let lr_ext = compute_lr_ext_sets(
        spec,
        &index,
        &expr_nullable,
        &expr_first,
        &lr_scc_of_rule,
        left_recursive_sccs.len(),
    );
    let (rule_cont, expr_cont) = compute_continuation_sets(
        spec,
        &index,
        &graph,
        &expr_nullable,
        &expr_first,
        &lr_scc_of_rule,
        &lr_ext,
    );
    let ws_tok = compute_ws_delimited_tokens(spec, &index, &graph, &expr_nullable);
    let rule_follow =
        compute_follow_sets(spec, &index, &graph, &expr_nullable, &expr_first, &ws_tok);
    let mut lr_scc_members: Vec<Vec<usize>> = vec![Vec::new(); left_recursive_sccs.len()];
    for (ri, &opt_s) in lr_scc_of_rule.iter().enumerate() {
        if let Some(s) = opt_s {
            lr_scc_members[s].push(ri);
        }
    }
    let mut disjoint_ctx = DisjointCtx {
        spec,
        index: &index,
        expr_null: &expr_nullable,
        expr_first: &expr_first,
        lr_scc: &lr_scc_of_rule,
        lr_scc_members: &lr_scc_members,
        lr_ext: &lr_ext,
        ws_tok: &ws_tok,
        pf_state: vec![0u64; spec.rules.len()],
        pf_epoch: 0,
    };
    check_emission_disjointness(mode, &mut disjoint_ctx, &rule_follow)?;
    let rules = build_verified_rule_infos(
        spec,
        mode,
        &rule_nullable,
        &lr_scc_of_rule,
        &fixed_widths,
        &rule_first,
        &rule_cont,
    );
    Ok(GrammarVerifyReport {
        mode,
        rules,
        expr_nullable,
        expr_first,
        expr_continue: expr_cont,
        lr_scc_of_rule,
        left_recursive_sccs,
        constraints,
    })
}

fn build_verified_rule_infos(
    spec: &UserGrammarSpec,
    mode: GrammarMode,
    rule_nullable: &[bool],
    lr_scc_of_rule: &[Option<usize>],
    fixed_widths: &[Option<u64>],
    rule_first: &[CharSet256],
    rule_cont: &[CharSet256],
) -> Vec<VerifiedRuleInfo> {
    spec.rules
        .iter()
        .enumerate()
        .map(|(i, r)| VerifiedRuleInfo {
            name: spec.sym_str(r.name).to_owned(),
            kind: match (mode, r.kind) {
                (GrammarMode::Binary, RuleKind::StructPhrase) => RuleKind::BinaryStruct,
                (_, other) => other,
            },
            nullable: rule_nullable[i],
            left_recursive: lr_scc_of_rule[i].is_some(),
            fixed_bit_width: fixed_widths[i],
            first_set: rule_first[i],
            can_continue: rule_cont[i],
        })
        .collect()
}

fn build_rule_index(spec: &UserGrammarSpec) -> Result<RuleIndex, GrammarVerifyError> {
    let mut sym_to_rule = Vec::new();
    for (idx, rule) in spec.rules.iter().enumerate() {
        let slot = rule.name.0 as usize;
        if slot >= sym_to_rule.len() {
            sym_to_rule.resize(slot + 1, u32::MAX);
        }
        if sym_to_rule[slot] != u32::MAX {
            return Err(GrammarVerifyError::DuplicateRule {
                name: spec.sym_str(rule.name).to_owned(),
            });
        }
        sym_to_rule[slot] = u32::try_from(idx).unwrap_or(u32::MAX);
    }
    Ok(RuleIndex { sym_to_rule })
}

fn check_undefined_refs(
    spec: &UserGrammarSpec,
    index: &RuleIndex,
) -> Result<(), GrammarVerifyError> {
    let mut stack = Vec::new();
    for rule in &spec.rules {
        stack.clear();
        stack.push(rule.body);
        while let Some(id) = stack.pop() {
            match &spec.exprs[id.0 as usize] {
                GExpr::Choice { start, len } | GExpr::Seq { start, len } => {
                    stack.extend_from_slice(spec.child_slice(*start, *len));
                }
                GExpr::Item {
                    primary,
                    repeat,
                    sep,
                    ..
                } => {
                    if *repeat == RepeatKind::Optional && sep.is_some() {
                        return Err(GrammarVerifyError::InvalidSeparatedOptional {
                            rule: spec.sym_str(rule.name).to_owned(),
                        });
                    }
                    stack.push(*primary);
                    if let Some(s) = sep {
                        stack.push(*s);
                    }
                }
                GExpr::RuleRef(sym) => {
                    if index.lookup(*sym).is_none() {
                        return Err(GrammarVerifyError::UndefinedRule {
                            rule: spec.sym_str(rule.name).to_owned(),
                            target: spec.sym_str(*sym).to_owned(),
                        });
                    }
                }
                GExpr::Literal(_) | GExpr::BytesLit(_) | GExpr::CharClass(_) | GExpr::Scalar(_) => {
                }
            }
        }
    }
    Ok(())
}

fn verify_strict_mode(spec: &UserGrammarSpec) -> Result<GrammarMode, GrammarVerifyError> {
    let mut saw_text: Option<&str> = None;
    let mut saw_binary: Option<&str> = None;
    let mut stack = Vec::new();
    for rule in &spec.rules {
        let rname = spec.sym_str(rule.name);
        let mut r_text = rule.kind == RuleKind::Token;
        let mut r_bin = rule.kind == RuleKind::BinaryStruct;
        stack.clear();
        stack.push(rule.body);
        while let Some(id) = stack.pop() {
            match &spec.exprs[id.0 as usize] {
                GExpr::Choice { start, len } | GExpr::Seq { start, len } => {
                    stack.extend_from_slice(spec.child_slice(*start, *len));
                }
                GExpr::Item {
                    primary,
                    sep,
                    facets_start,
                    facets_len,
                    ..
                } => {
                    for f in spec.item_facets(*facets_start, *facets_len) {
                        if f.is_binary_facet() {
                            r_bin = true;
                        }
                    }
                    stack.push(*primary);
                    if let Some(s) = sep {
                        stack.push(*s);
                    }
                }
                GExpr::Literal(_) | GExpr::CharClass(_) => r_text = true,
                GExpr::BytesLit(_) => r_bin = true,
                GExpr::Scalar(sc) if sc.is_binary_only() => r_bin = true,
                GExpr::Scalar(_) | GExpr::RuleRef(_) => {}
            }
        }
        if r_text && r_bin {
            return Err(GrammarVerifyError::MixedTextAndBinary {
                rule: rname.to_owned(),
                detail: "rule combines text items with binary items or facets".to_owned(),
            });
        }
        if r_text {
            saw_text.get_or_insert(rname);
        }
        if r_bin {
            saw_binary.get_or_insert(rname);
        }
    }
    if let (Some(t_rule), Some(b_rule)) = (saw_text, saw_binary) {
        return Err(GrammarVerifyError::MixedTextAndBinary {
            rule: b_rule.to_owned(),
            detail: format!("binary rule `{b_rule}` cannot coexist with text rule `{t_rule}`"),
        });
    }
    Ok(if saw_binary.is_some() {
        GrammarMode::Binary
    } else {
        GrammarMode::Text
    })
}

fn compute_nullability(
    spec: &UserGrammarSpec,
    index: &RuleIndex,
    graph: &RuleGraph,
) -> Result<(Vec<bool>, Vec<bool>), GrammarVerifyError> {
    let mut rule_null = vec![false; spec.rules.len()];
    let mut expr_null = vec![false; spec.exprs.len()];
    run_scc_bottom_up(graph, |ri| {
        for &id in &graph.rule_exprs[ri] {
            let ei = id.0 as usize;
            if !expr_null[ei]
                && eval_expr_nullable(spec, index, &spec.exprs[ei], &rule_null, &expr_null)
            {
                expr_null[ei] = true;
            }
        }
        let next = expr_null[spec.rules[ri].body.0 as usize];
        let changed = !rule_null[ri] && next;
        rule_null[ri] = next;
        changed
    });
    check_nullable_repetitions(spec, &expr_null)?;
    Ok((rule_null, expr_null))
}

fn eval_expr_nullable(
    spec: &UserGrammarSpec,
    index: &RuleIndex,
    expr: &GExpr,
    rule_null: &[bool],
    expr_null: &[bool],
) -> bool {
    match expr {
        GExpr::Literal(s) => s.is_empty(),
        GExpr::BytesLit(b) => b.is_empty(),
        GExpr::CharClass(_) | GExpr::Scalar(_) => false,
        GExpr::RuleRef(sym) => index.lookup(*sym).is_some_and(|ri| rule_null[ri]),
        GExpr::Choice { start, len } => spec
            .child_slice(*start, *len)
            .iter()
            .any(|c| expr_null[c.0 as usize]),
        GExpr::Seq { start, len } => spec
            .child_slice(*start, *len)
            .iter()
            .all(|c| expr_null[c.0 as usize]),
        GExpr::Item {
            primary,
            repeat,
            facets_start,
            facets_len,
            ..
        } => {
            let has_len = spec
                .item_facets(*facets_start, *facets_len)
                .iter()
                .any(|f| matches!(f, GrammarFacet::Length(_)));
            match repeat {
                RepeatKind::ZeroOrMore | RepeatKind::Optional => true,
                RepeatKind::One | RepeatKind::OneOrMore => has_len || expr_null[primary.0 as usize],
            }
        }
    }
}

fn check_nullable_repetitions(
    spec: &UserGrammarSpec,
    expr_null: &[bool],
) -> Result<(), GrammarVerifyError> {
    let mut stack = Vec::new();
    for rule in &spec.rules {
        let rname = spec.sym_str(rule.name);
        stack.clear();
        stack.push(rule.body);
        while let Some(id) = stack.pop() {
            match &spec.exprs[id.0 as usize] {
                GExpr::Choice { start, len } | GExpr::Seq { start, len } => {
                    stack.extend_from_slice(spec.child_slice(*start, *len));
                }
                GExpr::Item {
                    primary,
                    repeat,
                    sep,
                    facets_start,
                    facets_len,
                    ..
                } => {
                    let facets = spec.item_facets(*facets_start, *facets_len);
                    let bounded = facets.iter().any(|f| {
                        matches!(f, GrammarFacet::Length(_) | GrammarFacet::Terminated(_))
                    });
                    if !bounded {
                        if let Some(sep_id) = sep {
                            if expr_null[primary.0 as usize]
                                && (expr_null[sep_id.0 as usize]
                                    || *repeat == RepeatKind::ZeroOrMore)
                            {
                                return Err(GrammarVerifyError::NullableSeparatedList {
                                    rule: rname.to_owned(),
                                });
                            }
                        } else if matches!(
                            repeat,
                            RepeatKind::ZeroOrMore | RepeatKind::OneOrMore | RepeatKind::Optional
                        ) && expr_null[primary.0 as usize]
                        {
                            return Err(GrammarVerifyError::NullableRepetition {
                                rule: rname.to_owned(),
                            });
                        }
                    }
                    stack.push(*primary);
                    if let Some(s) = sep {
                        stack.push(*s);
                    }
                }
                GExpr::Literal(_)
                | GExpr::BytesLit(_)
                | GExpr::CharClass(_)
                | GExpr::Scalar(_)
                | GExpr::RuleRef(_) => {}
            }
        }
    }
    Ok(())
}

/// Computes `ws_tok[ri]` (`true` iff rule `ri` is a non-nullable, space-free `Token` rule)
/// in strictly `O(V + E)` via bottom-up SCC-topological propagation.
pub(super) fn compute_ws_delimited_tokens(
    spec: &UserGrammarSpec,
    index: &RuleIndex,
    graph: &RuleGraph,
    expr_null: &[bool],
) -> Vec<bool> {
    let mut rule_chars: Vec<Option<CharSet256>> = spec
        .rules
        .iter()
        .map(|r| (r.kind == RuleKind::Token).then_some(CharSet256::empty()))
        .collect();
    let mut expr_chars: Vec<Option<CharSet256>> = vec![Some(CharSet256::empty()); spec.exprs.len()];
    run_scc_bottom_up(graph, |ri| {
        if spec.rules[ri].kind != RuleKind::Token {
            return false;
        }
        for &id in &graph.rule_exprs[ri] {
            expr_chars[id.0 as usize] = step_tok_chars(spec, index, id, &rule_chars, &expr_chars);
        }
        let next = expr_chars[spec.rules[ri].body.0 as usize];
        let changed = rule_chars[ri] != next;
        rule_chars[ri] = next;
        changed
    });
    let sp = CharSet256::from_char_class(CharClass::Space);
    spec.rules
        .iter()
        .enumerate()
        .map(|(ri, r)| {
            r.kind == RuleKind::Token
                && !expr_null[r.body.0 as usize]
                && rule_chars[ri].is_some_and(|c| !c.intersects(sp))
        })
        .collect()
}

fn step_tok_chars(
    spec: &UserGrammarSpec,
    index: &RuleIndex,
    id: GExprId,
    rule_chars: &[Option<CharSet256>],
    expr_chars: &[Option<CharSet256>],
) -> Option<CharSet256> {
    let mut set = CharSet256::empty();
    match &spec.exprs[id.0 as usize] {
        GExpr::CharClass(cc) => _ = set.union_with(CharSet256::from_char_class(*cc)),
        GExpr::Literal(s) => s.chars().for_each(|ch| set.insert_char(ch)),
        GExpr::Choice { start, len } | GExpr::Seq { start, len } => {
            for &c in spec.child_slice(*start, *len) {
                let _ = set.union_with(expr_chars[c.0 as usize]?);
            }
        }
        GExpr::Item { primary, sep, .. } => {
            let _ = set.union_with(expr_chars[primary.0 as usize]?);
            if let Some(s) = *sep {
                let _ = set.union_with(expr_chars[s.0 as usize]?);
            }
        }
        GExpr::RuleRef(sym) => return rule_chars[index.lookup(*sym)?],
        GExpr::Scalar(_) | GExpr::BytesLit(_) => return None,
    }
    Some(set)
}
