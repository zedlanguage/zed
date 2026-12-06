//! Metered `StageLimits(W, M)` lowering orchestration and rule metadata extraction
//! for [`super::stage_user_grammar`].

#![forbid(unsafe_code)]

use std::collections::{BTreeMap, BTreeSet};

use zed_intern::Interner;
use zed_syntax::user_grammar::{
    GExpr, GExprId, GrammarFacet, GrammarVerifyReport, RelationalConstraint, RepeatKind,
    ScalarType, UserGrammarSpec,
};
use zed_zir::{ModuleBuilder, ZirModule, ZirType};

use crate::StageLimits;
use crate::grammar_mix::lower_emit::{emit_parser_func, emit_printer_func};
use crate::grammar_mix::{GrammarMixError, GrammarStageBudget, RuleStagePlan};

pub(super) const BYTES_PER_ZIR_FUNC: usize = 256;
pub(super) const BYTES_PER_ZIR_NODE: usize = 64;

#[derive(Clone, Debug)]
pub(super) struct FieldDesc {
    pub(super) name: String,
    pub(super) zir_type: ZirType,
    pub(super) is_list: bool,
}

#[derive(Clone, Debug)]
pub(super) enum LitDesc {
    Text(String),
    Bytes(Vec<u8>),
}

/// Lowers every rule of `spec` (in canonical sorted rule-name order for
/// declaration-order-invariant digests) into validated parser and printer
/// `ZirModule` plans while enforcing `StageLimits(W, M)`.
pub(super) fn lower_grammar_zir_plans(
    spec: &UserGrammarSpec,
    report: &GrammarVerifyReport,
    limits: StageLimits,
    budget: &mut GrammarStageBudget,
) -> Result<(Interner, ZirModule, ZirModule, Vec<RuleStagePlan>), GrammarMixError> {
    let mut order: Vec<usize> = (0..spec.rules.len()).collect();
    order.sort_by(|&a, &b| {
        spec.sym_str(spec.rules[a].name)
            .cmp(spec.sym_str(spec.rules[b].name))
    });

    let mut interner = Interner::new();
    let syntax_err_sym = interner.intern("syntaxError");
    let mut parser_b = ModuleBuilder::new();
    let mut printer_b = ModuleBuilder::new();
    let mut plans = Vec::with_capacity(order.len());

    let rule_tag_map = index_rule_tags(report);
    for ri in order {
        budget.charge_work(4, limits)?;
        budget.charge_mem(BYTES_PER_ZIR_FUNC * 2, limits)?;

        let rule = &spec.rules[ri];
        let info = &report.rules[ri];
        let rname = spec.sym_str(rule.name);
        let fields = collect_rule_fields(spec, rule.body);
        let literals = collect_rule_literals(spec, rule.body);
        let rule_tags = rule_tag_map.get(rname).map_or(&[][..], Vec::as_slice);

        let parse_func = emit_parser_func(
            &mut parser_b,
            &mut interner,
            syntax_err_sym,
            rname,
            info.kind,
            report.mode,
            &fields,
            &literals,
            rule_tags,
            info.fixed_bit_width,
            limits,
            budget,
        )?;
        let serialize_func = emit_printer_func(
            &mut printer_b,
            &mut interner,
            rname,
            info.kind,
            report.mode,
            &fields,
            &literals,
            limits,
            budget,
        )?;
        plans.push(RuleStagePlan {
            rule_name: rname.to_owned(),
            kind: info.kind,
            mode: report.mode,
            parse_func,
            serialize_func,
            is_left_recursive: info.left_recursive,
            fixed_bit_width: info.fixed_bit_width,
            first_byte_count: info.first_set.ascii_count(),
        });
    }

    Ok((interner, parser_b.finish(), printer_b.finish(), plans))
}

fn collect_rule_fields(spec: &UserGrammarSpec, root: GExprId) -> Vec<FieldDesc> {
    let mut out = Vec::new();
    let mut seen: BTreeSet<&str> = BTreeSet::new();
    let mut stack = vec![root];
    while let Some(id) = stack.pop() {
        match &spec.exprs[id.0 as usize] {
            GExpr::Choice { start, len } | GExpr::Seq { start, len } => {
                for &k in spec.child_slice(*start, *len).iter().rev() {
                    stack.push(k);
                }
            }
            GExpr::Item {
                capture: Some(sym),
                primary,
                repeat,
                facets_start,
                facets_len,
                ..
            } => {
                let fname_str = spec.sym_str(*sym);
                if seen.insert(fname_str) {
                    let facets = spec.item_facets(*facets_start, *facets_len);
                    let is_term = facets
                        .iter()
                        .any(|f| matches!(f, GrammarFacet::Terminated(_)));
                    let is_list = matches!(repeat, RepeatKind::ZeroOrMore | RepeatKind::OneOrMore);
                    let base_ty = if is_term {
                        ZirType::Bytes
                    } else {
                        infer_primary_zir_type(spec, *primary)
                    };
                    let zir_type = if is_list {
                        ZirType::Array(Box::new(base_ty))
                    } else {
                        base_ty
                    };
                    out.push(FieldDesc {
                        name: fname_str.to_owned(),
                        zir_type,
                        is_list,
                    });
                }
            }
            GExpr::Item {
                capture: None,
                primary,
                ..
            } => {
                stack.push(*primary);
            }
            _ => {}
        }
    }
    out
}

fn infer_primary_zir_type(spec: &UserGrammarSpec, id: GExprId) -> ZirType {
    match &spec.exprs[id.0 as usize] {
        GExpr::Scalar(sc) => match sc {
            ScalarType::Bool => ZirType::Bool,
            ScalarType::F64 => ZirType::F64,
            ScalarType::F32 => ZirType::F32,
            ScalarType::Int
            | ScalarType::U8
            | ScalarType::U16
            | ScalarType::U32
            | ScalarType::U64
            | ScalarType::I8
            | ScalarType::I16
            | ScalarType::I32
            | ScalarType::I64 => ZirType::Int,
        },
        GExpr::BytesLit(_) => ZirType::Bytes,
        GExpr::Literal(_) | GExpr::CharClass(_) | GExpr::RuleRef(_) => ZirType::Str,
        GExpr::Choice { .. } | GExpr::Seq { .. } | GExpr::Item { .. } => ZirType::Unknown,
    }
}

fn collect_rule_literals(spec: &UserGrammarSpec, root: GExprId) -> Vec<LitDesc> {
    let mut out = Vec::new();
    let mut stack = vec![root];
    while let Some(id) = stack.pop() {
        match &spec.exprs[id.0 as usize] {
            GExpr::Choice { start, len } | GExpr::Seq { start, len } => {
                for &k in spec.child_slice(*start, *len).iter().rev() {
                    stack.push(k);
                }
            }
            GExpr::Item { primary, sep, .. } => {
                if let Some(s) = sep {
                    stack.push(*s);
                }
                stack.push(*primary);
            }
            GExpr::Literal(s) => out.push(LitDesc::Text(s.clone())),
            GExpr::BytesLit(b) => out.push(LitDesc::Bytes(b.clone())),
            _ => {}
        }
    }
    out
}

fn index_rule_tags(report: &GrammarVerifyReport) -> BTreeMap<&str, Vec<i64>> {
    let mut map: BTreeMap<&str, Vec<i64>> = BTreeMap::new();
    for c in &report.constraints {
        if let RelationalConstraint::TaggedUnion {
            rule, sorted_tags, ..
        } = c
        {
            let entry = map.entry(rule.as_str()).or_default();
            for &(t, _) in sorted_tags {
                entry.push(t);
            }
        }
    }
    map
}
