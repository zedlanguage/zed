//! Metered `StageLimits(W, M)` lowering orchestration and rule metadata extraction
//! for [`super::stage_user_grammar`].

#![forbid(unsafe_code)]

use std::collections::{BTreeMap, BTreeSet};

use zed_intern::Interner;
use zed_syntax::user_grammar::{
    GExpr, GExprId, GrammarFacet, GrammarVerifyReport, RelationalConstraint, RepeatKind,
    ScalarType, UserGrammarSpec,
};
use zed_zir::{
    FuncId, ModuleBuilder, ParamSpec, PrimOp, RegionId, RegionKind, ValueId, ZirModule, ZirType,
};

use crate::StageLimits;
use crate::grammar_mix::lower_emit::{ZirEmitter, emit_parser_func, emit_printer_func};
use crate::grammar_mix::lower_scan::{ScanCtx, emit_expr};
use crate::grammar_mix::lower_scan_leaf::{
    ScanEnv, bool_fact, bytes_fact, emit_i, int_fact, nth_or,
};
use crate::grammar_mix::lower_scan_loop::emit_lr_body;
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
    let scan_decls = emit_all_rule_scanners(
        &mut parser_b,
        &mut interner,
        spec,
        report,
        &order,
        limits,
        budget,
    )?;

    for &(ri, sfid) in &scan_decls {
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
            sfid,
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

fn emit_all_rule_scanners(
    parser_b: &mut ModuleBuilder,
    interner: &mut Interner,
    spec: &UserGrammarSpec,
    report: &GrammarVerifyReport,
    order: &[usize],
    limits: StageLimits,
    budget: &mut GrammarStageBudget,
) -> Result<Vec<(usize, FuncId)>, GrammarMixError> {
    let sp = zed_span::Span::synthetic();
    let scan_params = [
        ParamSpec::new(zed_zir::EdgeFact::typed(ZirType::Bytes)),
        ParamSpec::new(zed_zir::EdgeFact::typed(ZirType::Int)),
        ParamSpec::new(zed_zir::EdgeFact::typed(ZirType::Int)),
    ];
    let mut scan_fids: BTreeMap<&str, FuncId> = BTreeMap::new();
    let mut scan_decls = Vec::with_capacity(order.len());
    for &ri in order {
        let rname = spec.sym_str(spec.rules[ri].name);
        let scan_sym = interner.intern(&format!("{rname}__scan"));
        let (sfid, srid, sparams) = parser_b.begin_function(scan_sym, &scan_params, false, sp)?;
        scan_fids.insert(rname, sfid);
        scan_decls.push((ri, sfid, srid, sparams));
    }
    let lr_rules: BTreeSet<&str> = spec
        .rules
        .iter()
        .zip(&report.rules)
        .filter(|&(_, info)| info.left_recursive)
        .map(|(r, _)| spec.sym_str(r.name))
        .collect();
    for &(ri, _sfid, srid, ref sparams) in &scan_decls {
        let rule = &spec.rules[ri];
        let info = &report.rules[ri];
        let ctx = ScanCtx {
            spec,
            scan_fids: &scan_fids,
            lr_rules: &lr_rules,
            mode: report.mode,
            is_phrase: info.kind == zed_syntax::user_grammar::RuleKind::StructPhrase,
            rule_name: spec.sym_str(rule.name),
        };
        let mut em = ZirEmitter::new(parser_b, limits, budget);
        emit_scanner_body(&mut em, &ctx, srid, sparams, rule.body, info.left_recursive);
        em.finish()?;
    }
    Ok(scan_decls
        .into_iter()
        .map(|(ri, sfid, _, _)| (ri, sfid))
        .collect())
}

fn emit_scanner_body(
    em: &mut ZirEmitter<'_>,
    ctx: &ScanCtx<'_>,
    rid: RegionId,
    params: &[ValueId],
    root: GExprId,
    is_left_recursive: bool,
) {
    let sp = zed_span::Span::synthetic();
    let (input, pos, depth) = (params[0], params[1], params[2]);
    let zero = emit_i(em, rid, 0);
    let d_ok = em.emit_prim(rid, PrimOp::Gt, &[depth, zero], bool_fact(), sp);
    let p_ok = em.emit_prim(rid, PrimOp::Ge, &[pos, zero], bool_fact(), sp);
    let ok = em.emit_prim(rid, PrimOp::And, &[d_ok, p_ok], bool_fact(), sp);
    em.charge(4, BYTES_PER_ZIR_NODE * 4);
    let f_ps = [
        ParamSpec::new(bytes_fact()),
        ParamSpec::new(int_fact()),
        ParamSpec::new(int_fact()),
    ];
    let (br_fail, _) = em.create_region(RegionKind::GammaBranch, &f_ps);
    let neg1 = emit_i(em, br_fail, -1);
    em.set_results(br_fail, &[neg1]);
    let (br_ok, bp_ok) = em.create_region(RegionKind::GammaBranch, &f_ps);
    let (b_in, b_pos, b_dep) = (
        nth_or(&bp_ok, 0, input),
        nth_or(&bp_ok, 1, pos),
        nth_or(&bp_ok, 2, depth),
    );
    let len = em.emit_prim(br_ok, PrimOp::BytesLen, &[b_in], int_fact(), sp);
    let env = ScanEnv {
        input: b_in,
        len,
        depth: b_dep,
    };
    let next_pos = if is_left_recursive {
        emit_lr_body(em, ctx, br_ok, env, b_pos, root)
    } else {
        emit_expr(em, ctx, br_ok, env, b_pos, root)
    };
    em.set_results(br_ok, &[next_pos]);
    let outs = em.emit_gamma(
        rid,
        ok,
        &[input, pos, depth],
        &[br_fail, br_ok],
        &[int_fact()],
        sp,
    );
    em.set_results(rid, &outs);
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

pub(super) type LrTailSegs = Vec<(bool, Vec<GExprId>)>;
pub(super) type LrBaseArm = (bool, GExprId, LrTailSegs);

fn unwrap_plain_item(spec: &UserGrammarSpec, mut id: GExprId) -> GExprId {
    for _ in 0..8 {
        if let GExpr::Item {
            primary,
            repeat: RepeatKind::One,
            sep: None,
            facets_len: 0,
            ..
        } = spec.exprs[id.0 as usize]
        {
            id = primary;
        } else {
            break;
        }
    }
    id
}

fn can_reach_lr_target(
    spec: &UserGrammarSpec,
    lr_rules: &BTreeSet<&str>,
    root: GExprId,
    target: &str,
) -> bool {
    let mut visited = BTreeSet::new();
    let mut stack = vec![root];
    while let Some(id) = stack.pop() {
        let cur = unwrap_plain_item(spec, id);
        match spec.exprs[cur.0 as usize] {
            GExpr::RuleRef(sym) => {
                let name = spec.sym_str(sym);
                if name == target {
                    return true;
                }
                if lr_rules.contains(name)
                    && visited.insert(name)
                    && let Some(r) = spec.rules.iter().find(|r| spec.sym_str(r.name) == name)
                {
                    stack.push(r.body);
                }
            }
            GExpr::Choice { start, len } => stack.extend_from_slice(spec.child_slice(start, len)),
            GExpr::Seq { start, len } => {
                if let Some(&first) = spec.child_slice(start, len).first() {
                    stack.push(first);
                }
            }
            _ => {}
        }
    }
    false
}

/// Decomposes any direct, inline, grouped, or mutually left-recursive rule
/// into base arms and flattened innermost-to-outermost LR extension tail arms.
pub(super) fn decompose_lr_rule(
    spec: &UserGrammarSpec,
    lr_rules: &BTreeSet<&str>,
    rule_name: &str,
    root_is_phrase: bool,
    root: GExprId,
) -> (Vec<LrBaseArm>, Vec<LrTailSegs>) {
    let mut bases: Vec<LrBaseArm> = Vec::new();
    let mut tails: Vec<LrTailSegs> = Vec::new();
    let mut stack: Vec<(GExprId, bool, LrTailSegs, Vec<&str>)> =
        vec![(root, root_is_phrase, Vec::new(), vec![rule_name])];
    while let Some((raw, is_ph, segs, path)) = stack.pop() {
        if bases.len() + tails.len() > 256 {
            return (Vec::new(), Vec::new());
        }
        let cur = unwrap_plain_item(spec, raw);
        match spec.exprs[cur.0 as usize] {
            GExpr::Choice { start, len } => {
                for &alt in spec.child_slice(start, len).iter().rev() {
                    stack.push((alt, is_ph, segs.clone(), path.clone()));
                }
            }
            GExpr::RuleRef(sym) => {
                let tname = spec.sym_str(sym);
                if tname == rule_name {
                    if !segs.is_empty() {
                        tails.push(segs.into_iter().rev().collect());
                    }
                } else if lr_rules.contains(tname)
                    && !path.contains(&tname)
                    && let Some(r) = spec.rules.iter().find(|r| spec.sym_str(r.name) == tname)
                    && can_reach_lr_target(spec, lr_rules, r.body, rule_name)
                {
                    let mut next_path = path;
                    next_path.push(tname);
                    let r_ph = r.kind == zed_syntax::user_grammar::RuleKind::StructPhrase;
                    stack.push((r.body, r_ph, segs, next_path));
                } else {
                    bases.push((is_ph, cur, segs.into_iter().rev().collect()));
                }
            }
            GExpr::Seq { start, len } => {
                let kids = spec.child_slice(start, len);
                if let Some(&first) = kids.first()
                    && can_reach_lr_target(spec, lr_rules, first, rule_name)
                {
                    let mut next_segs = segs;
                    if kids.len() > 1 {
                        next_segs.push((is_ph, kids[1..].to_vec()));
                    }
                    stack.push((first, is_ph, next_segs, path));
                } else {
                    bases.push((is_ph, cur, segs.into_iter().rev().collect()));
                }
            }
            _ => bases.push((is_ph, cur, segs.into_iter().rev().collect())),
        }
    }
    (bases, tails)
}

pub(super) fn item_bit_width(spec: &UserGrammarSpec, eid: GExprId) -> Option<u64> {
    if let GExpr::Item {
        facets_start,
        facets_len,
        ..
    } = spec.exprs[eid.0 as usize]
    {
        for f in spec.item_facets(facets_start, facets_len) {
            if let zed_syntax::user_grammar::GrammarFacet::Bits(b) = f {
                return Some(u64::from(*b));
            }
        }
    }
    None
}
