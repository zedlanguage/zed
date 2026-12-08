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
    ApplyTarget, FuncId, ModuleBuilder, ParamSpec, PrimOp, RegionId, RegionKind, ValueId,
    ZirModule, ZirType,
};

use crate::StageLimits;
use crate::grammar_mix::digest::{emit_pack_pos_far, finish_leaf_far};
use crate::grammar_mix::lower_emit::{ZirEmitter, emit_parser_func, emit_printer_func};
use crate::grammar_mix::lower_scan::{ScanCtx, emit_expr};
use crate::grammar_mix::lower_scan_leaf::{
    ScanEnv, bool_fact, bytes_fact, emit_i, int_fact, nth_or,
};
use crate::grammar_mix::lower_scan_loop::{emit_lr_member_body, emit_scc_rule_ref};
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
    let (mut parser_b, mut printer_b) = (ModuleBuilder::new(), ModuleBuilder::new());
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
        let (rule, info) = (&spec.rules[ri], &report.rules[ri]);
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
            spec.rules.len(),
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

fn bytes_plus_ints(n: usize) -> Vec<ParamSpec> {
    let mut ps = Vec::with_capacity(1 + n);
    ps.push(ParamSpec::new(bytes_fact()));
    for _ in 0..n {
        ps.push(ParamSpec::new(int_fact()));
    }
    ps
}

type LrDecl = (usize, Option<usize>, FuncId, RegionId, Vec<ValueId>);
type LrSccGroup = (usize, Vec<LrDecl>);
type LrSlotMap<'a> = BTreeMap<&'a str, (Option<usize>, FuncId)>;

fn compute_scc_heads(
    spec: &UserGrammarSpec,
    report: &GrammarVerifyReport,
    members: &[usize],
) -> (Vec<Option<usize>>, usize) {
    let m = members.len();
    let idx: BTreeMap<&str, usize> = members
        .iter()
        .enumerate()
        .map(|(j, &ri)| (spec.sym_str(spec.rules[ri].name), j))
        .collect();
    let mut adj: Vec<BTreeSet<usize>> = vec![BTreeSet::new(); m];
    for (u, &ri) in members.iter().enumerate() {
        let mut stack = vec![spec.rules[ri].body];
        while let Some(id) = stack.pop() {
            match spec.exprs[id.0 as usize] {
                GExpr::Choice { start, len } => {
                    stack.extend_from_slice(spec.child_slice(start, len))
                }
                GExpr::Seq { start, len } => {
                    for &c in spec.child_slice(start, len) {
                        stack.push(c);
                        if !report.expr_nullable[c.0 as usize] {
                            break;
                        }
                    }
                }
                GExpr::Item { primary, .. } => stack.push(primary),
                GExpr::RuleRef(sym) => {
                    if let Some(&v) = idx.get(spec.sym_str(sym)) {
                        adj[u].insert(v);
                    }
                }
                _ => {}
            }
        }
    }
    let (mut rem, mut slots, mut hc) = ((0..m).collect::<BTreeSet<_>>(), vec![None; m], 0usize);
    loop {
        while let Some(&u) = rem.iter().find(|&&u| {
            !adj[u].contains(&u)
                && (!adj[u].iter().any(|v| rem.contains(v))
                    || !rem.iter().any(|&p| adj[p].contains(&u)))
        }) {
            rem.remove(&u);
        }
        let Some(&pick) = rem.iter().max_by_key(|&&u| {
            let s = usize::from(adj[u].contains(&u));
            let is_ch = usize::from(matches!(
                spec.exprs[spec.rules[members[u]].body.0 as usize],
                GExpr::Choice { len, .. } if len >= 2
            ));
            let deg = adj[u].iter().filter(|v| rem.contains(v)).count()
                + rem.iter().filter(|&&p| adj[p].contains(&u)).count();
            let union_b = usize::from(
                report.rules[members[u]].kind == zed_syntax::user_grammar::RuleKind::Union,
            );
            (s, is_ch, deg, union_b, m - u)
        }) else {
            break;
        };
        slots[pick] = Some(hc);
        hc += 1;
        rem.remove(&pick);
    }
    (slots, hc)
}

fn declare_lr_sccs<'a>(
    parser_b: &mut ModuleBuilder,
    interner: &mut Interner,
    spec: &'a UserGrammarSpec,
    report: &GrammarVerifyReport,
    order: &[usize],
) -> Result<(Vec<LrSccGroup>, Vec<LrSlotMap<'a>>), GrammarMixError> {
    let sp = zed_span::Span::synthetic();
    let mut scc_members: Vec<Vec<usize>> = vec![Vec::new(); report.left_recursive_sccs.len()];
    for &ri in order {
        if let Some(si) = report.lr_scc_of_rule[ri] {
            scc_members[si].push(ri);
        }
    }
    let (mut lr_decls, mut lr_slot_maps) = (Vec::new(), Vec::new());
    for members in &scc_members {
        let (head_slots, head_count) = compute_scc_heads(spec, report, members);
        let lr_ps = bytes_plus_ints(4 + head_count);
        let (mut decls, mut slots) = (Vec::with_capacity(members.len()), BTreeMap::new());
        for (j, &ri) in members.iter().enumerate() {
            let rname = spec.sym_str(spec.rules[ri].name);
            let sym = interner.intern(&format!("{rname}__lr"));
            let (fid, rid, params) = parser_b.begin_function(sym, &lr_ps, false, sp)?;
            slots.insert(rname, (head_slots[j], fid));
            decls.push((ri, head_slots[j], fid, rid, params));
        }
        lr_decls.push((head_count, decls));
        lr_slot_maps.push(slots);
    }
    Ok((lr_decls, lr_slot_maps))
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
    let scan_ps = bytes_plus_ints(3);
    let mut scan_fids: BTreeMap<&str, FuncId> = BTreeMap::new();
    let mut scan_decls = Vec::with_capacity(order.len());
    for &ri in order {
        let rname = spec.sym_str(spec.rules[ri].name);
        let scan_sym = interner.intern(&format!("{rname}__scan"));
        let (sfid, srid, sparams) = parser_b.begin_function(scan_sym, &scan_ps, false, sp)?;
        scan_fids.insert(rname, sfid);
        scan_decls.push((ri, sfid, srid, sparams));
    }
    let (lr_decls, lr_slot_maps) = declare_lr_sccs(parser_b, interner, spec, report, order)?;
    for (si, (_, decls)) in lr_decls.iter().enumerate() {
        for &(ri, slot_opt, _fid, rid, ref params) in decls {
            let mut em = ZirEmitter::new(parser_b, limits, budget);
            let ctx = ScanCtx {
                spec,
                scan_fids: &scan_fids,
                scc_slots: Some(&lr_slot_maps[si]),
                mode: report.mode,
                is_phrase: report.rules[ri].kind
                    == zed_syntax::user_grammar::RuleKind::StructPhrase,
            };
            emit_lr_member_body(&mut em, &ctx, rid, params, slot_opt, spec.rules[ri].body);
            em.finish()?;
        }
    }
    for &(ri, _sfid, srid, ref sparams) in &scan_decls {
        let mut em = ZirEmitter::new(parser_b, limits, budget);
        if let Some(si) = report.lr_scc_of_rule[ri] {
            let rname = spec.sym_str(spec.rules[ri].name);
            let lr_fid = lr_slot_maps[si][rname].1;
            let len = em.emit_prim(srid, PrimOp::BytesLen, &[sparams[0]], int_fact(), sp);
            let neg2 = emit_i(&mut em, srid, -2);
            let mut ins = vec![sparams[0], len, sparams[2], sparams[1], sparams[3]];
            ins.resize(5 + lr_decls[si].0, neg2);
            let outs = em.emit_apply(srid, ApplyTarget::Direct(lr_fid), &ins, &[int_fact()], sp);
            em.set_results(srid, &outs);
        } else {
            let ctx = ScanCtx {
                spec,
                scan_fids: &scan_fids,
                scc_slots: None,
                mode: report.mode,
                is_phrase: report.rules[ri].kind
                    == zed_syntax::user_grammar::RuleKind::StructPhrase,
            };
            emit_scanner_body(&mut em, &ctx, srid, sparams, spec.rules[ri].body);
        }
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
) {
    let sp = zed_span::Span::synthetic();
    let (input, pos, depth, far) = (params[0], params[1], params[2], params[3]);
    let zero = emit_i(em, rid, 0);
    let d_ok = em.emit_prim(rid, PrimOp::Gt, &[depth, zero], bool_fact(), sp);
    let p_ok = em.emit_prim(rid, PrimOp::Ge, &[pos, zero], bool_fact(), sp);
    let ok = em.emit_prim(rid, PrimOp::And, &[d_ok, p_ok], bool_fact(), sp);
    em.charge(4, BYTES_PER_ZIR_NODE * 4);
    let f_ps = [
        ParamSpec::new(bytes_fact()),
        ParamSpec::new(int_fact()),
        ParamSpec::new(int_fact()),
        ParamSpec::new(int_fact()),
    ];
    let (br_fail, bp_f) = em.create_region(RegionKind::GammaBranch, &f_ps);
    em.set_results(br_fail, &[nth_or(&bp_f, 3, far)]);
    let (br_ok, bp_ok) = em.create_region(RegionKind::GammaBranch, &f_ps);
    let (b_in, b_pos, b_dep, b_far) = (
        nth_or(&bp_ok, 0, input),
        nth_or(&bp_ok, 1, pos),
        nth_or(&bp_ok, 2, depth),
        nth_or(&bp_ok, 3, far),
    );
    let len = em.emit_prim(br_ok, PrimOp::BytesLen, &[b_in], int_fact(), sp);
    let env = ScanEnv::plain(b_in, len, b_dep);
    let (next_pos, next_far) = emit_expr(em, ctx, br_ok, &env, b_pos, b_far, root);
    let packed = emit_pack_pos_far(em, br_ok, next_pos, next_far);
    em.set_results(br_ok, &[packed]);
    let outs = em.emit_gamma(
        rid,
        ok,
        &[input, pos, depth, far],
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

pub(super) fn emit_rule_ref(
    em: &mut ZirEmitter<'_>,
    ctx: &ScanCtx<'_>,
    rid: RegionId,
    env: &ScanEnv,
    pos: ValueId,
    far: ValueId,
    sym: zed_intern::SymId,
) -> (ValueId, ValueId) {
    let target_name = ctx.spec.sym_str(sym);
    let Some(&target_fid) = ctx.scan_fids.get(target_name) else {
        let neg1 = emit_i(em, rid, -1);
        return finish_leaf_far(em, rid, pos, far, neg1);
    };
    if let Some(spos) = env.scc_start
        && let Some(&(slot_opt, lr_fid)) = ctx.scc_slots.and_then(|m| m.get(target_name))
    {
        return emit_scc_rule_ref(em, rid, env, (pos, far, spos), slot_opt, target_fid, lr_fid);
    }
    crate::grammar_mix::digest::emit_direct_rule_call(
        em, rid, env.input, env.depth, pos, far, target_fid,
    )
}
