//! AST grammar collection, static verification via `zed_syntax::user_grammar`,
//! `StructInfo` field synthesis, and `ZUG1` bytecode registration.

#![forbid(unsafe_code)]

use std::fmt::Write as _;

use zed_diag::DiagDoc;
use zed_hash::{FastHashMap, FastHashSet};
use zed_intern::{Interner, SymId};
use zed_resolve::DefId;
use zed_span::Span;
use zed_syntax::ast::{AstArena, Decl, DeclId, Type as AstType};
use zed_syntax::user_grammar::{
    CompiledUserGrammar, GExpr, GExprId, GrammarVerifyReport, RepeatKind, RuleKind, ScalarType,
    UserGrammarSpec, parse_user_grammar_spec, verify_user_grammar,
};
use zed_types::TypeId;

use super::{CheckedGrammarRule, E_USER_GRAMMAR_INVALID, UnitGrammarTable};
use crate::env::TypeEnv;
use crate::infer::CheckInputs;
use crate::record::{StructFieldInfo, StructInfo};
use crate::user_grammar_encode::encode_zug1;

struct RawGrammarDecl {
    name: SymId,
    def_id: Option<DefId>,
    src_line: String,
    span: Span,
}

/// Discovers, verifies, compiles, and registers every embedded PEG grammar
/// declaration in `top_decls`.
pub(crate) fn register_unit_grammars(
    env: &mut TypeEnv,
    inputs: &CheckInputs<'_>,
    top_decls: &[DeclId],
) {
    let raws = collect_raw_grammar_decls(inputs, top_decls);
    if raws.is_empty() {
        return;
    }
    let mut combined = String::new();
    for r in &raws {
        combined.push_str(&r.src_line);
        combined.push('\n');
    }
    let first_span = raws[0].span;
    let meta_syms = (
        env.r7.syntax_error_sym,
        env.r7.pos_sym,
        env.r7.expected_sym,
        env.r7.none_sym,
    );
    let (spec, report, zug1_blob) = match build_zug1_blob(&combined, meta_syms, inputs.interner) {
        Ok(ok) => ok,
        Err(msg) => {
            env.push_diag(DiagDoc::error(E_USER_GRAMMAR_INVALID, first_span, msg));
            return;
        }
    };
    populate_grammar_types(env, inputs, &raws, &spec, &report, zug1_blob);
}

fn build_zug1_blob(
    combined: &str,
    meta_syms: (SymId, SymId, SymId, SymId),
    interner: &Interner,
) -> Result<(UserGrammarSpec, GrammarVerifyReport, Vec<u8>), String> {
    let spec = match parse_user_grammar_spec(combined) {
        Ok(s) => s,
        Err(err) => return Err(format!("invalid embedded grammar declaration: {err}")),
    };
    let report = match verify_user_grammar(&spec) {
        Ok(r) => r,
        Err(err) => return Err(format!("embedded grammar verification failed: {err}")),
    };
    if let Err(err) = CompiledUserGrammar::compile_with_report(&spec, &report) {
        return Err(format!("embedded grammar compilation failed: {err}"));
    }
    let Some(blob) = encode_zug1(&spec, &report, interner, meta_syms) else {
        return Err("failed to encode compiled `ZUG1` grammar bytecode".to_owned());
    };
    Ok((spec, report, blob))
}

fn collect_raw_grammar_decls(
    inputs: &CheckInputs<'_>,
    top_decls: &[DeclId],
) -> Vec<RawGrammarDecl> {
    let mut grammar_names: FastHashSet<SymId> = FastHashSet::default();
    let mut out = Vec::new();
    let mut candidate_unions: Vec<(DeclId, SymId, Vec<SymId>, Span)> = Vec::new();

    for &raw_id in top_decls {
        let mut decl_id = raw_id;
        while let Some(Decl::Annotated { decl, .. }) = inputs.ast.decl(decl_id) {
            decl_id = *decl;
        }
        let span = inputs
            .ast
            .decl_span(decl_id)
            .unwrap_or_else(Span::synthetic);
        match inputs.ast.decl(decl_id) {
            Some(Decl::Struct { name, .. }) => {
                if let Some(body_sym) = inputs.ast.struct_grammar(decl_id) {
                    let sname = inputs.interner.resolve(*name).unwrap_or("");
                    let body = inputs.interner.resolve(body_sym).unwrap_or("");
                    let mut line = String::new();
                    let _ = write!(line, "struct {sname} grammar {{ {body} }}");
                    grammar_names.insert(*name);
                    out.push(RawGrammarDecl {
                        name: *name,
                        def_id: inputs.resolved.decl_def(decl_id),
                        src_line: line,
                        span,
                    });
                }
            }
            Some(Decl::TypeAlias { name, ty, .. }) => {
                if let Some(body_sym) = inputs.ast.type_matching_grammar(*ty) {
                    let tname = inputs.interner.resolve(*name).unwrap_or("");
                    let body = inputs.interner.resolve(body_sym).unwrap_or("");
                    let mut line = String::new();
                    let _ = write!(
                        line,
                        "type {tname} = Utf8String matching grammar {{ {body} }};"
                    );
                    grammar_names.insert(*name);
                    out.push(RawGrammarDecl {
                        name: *name,
                        def_id: inputs.resolved.decl_def(decl_id),
                        src_line: line,
                        span,
                    });
                } else if let Some(arms) = extract_union_name_arms(inputs.ast, *ty) {
                    candidate_unions.push((decl_id, *name, arms, span));
                }
            }
            _ => {}
        }
    }
    collect_grammar_unions(inputs, &mut grammar_names, &candidate_unions, &mut out);
    out
}

fn collect_grammar_unions(
    inputs: &CheckInputs<'_>,
    grammar_names: &mut FastHashSet<SymId>,
    candidate_unions: &[(DeclId, SymId, Vec<SymId>, Span)],
    out: &mut Vec<RawGrammarDecl>,
) {
    if grammar_names.is_empty() || candidate_unions.is_empty() {
        return;
    }
    let mut missing = vec![0usize; candidate_unions.len()];
    let mut waiters: FastHashMap<SymId, Vec<usize>> = FastHashMap::default();
    let mut ready = std::collections::VecDeque::new();
    for (idx, (_, _, arms, _)) in candidate_unions.iter().enumerate() {
        let mut rem = 0usize;
        for &arm in arms {
            if !grammar_names.contains(&arm) {
                rem += 1;
                waiters.entry(arm).or_default().push(idx);
            }
        }
        missing[idx] = rem;
        if rem == 0 {
            ready.push_back(idx);
        }
    }
    while let Some(idx) = ready.pop_front() {
        let (decl_id, name, arms, span) = &candidate_unions[idx];
        let tname = inputs.interner.resolve(*name).unwrap_or("");
        let arm_strs: Vec<&str> = arms
            .iter()
            .map(|a| inputs.interner.resolve(*a).unwrap_or(""))
            .collect();
        let mut line = String::new();
        let _ = write!(line, "type {tname} = {};", arm_strs.join(" | "));
        out.push(RawGrammarDecl {
            name: *name,
            def_id: inputs.resolved.decl_def(*decl_id),
            src_line: line,
            span: *span,
        });
        if grammar_names.insert(*name)
            && let Some(deps) = waiters.remove(name)
        {
            for dep in deps {
                missing[dep] = missing[dep].saturating_sub(1);
                if missing[dep] == 0 {
                    ready.push_back(dep);
                }
            }
        }
    }
}

fn extract_union_name_arms(ast: &AstArena, tid: zed_syntax::ast::TypeId) -> Option<Vec<SymId>> {
    match ast.ty(tid)? {
        AstType::Or(items) if !items.is_empty() => {
            let mut names = Vec::with_capacity(items.len());
            for &item in items {
                match ast.ty(item)? {
                    AstType::Name(path) if path.len() == 1 => names.push(path[0]),
                    _ => return None,
                }
            }
            Some(names)
        }
        AstType::Name(path) if path.len() == 1 => Some(vec![path[0]]),
        _ => None,
    }
}

fn populate_grammar_types(
    env: &mut TypeEnv,
    inputs: &CheckInputs<'_>,
    raws: &[RawGrammarDecl],
    spec: &UserGrammarSpec,
    report: &GrammarVerifyReport,
    zug1_blob: Vec<u8>,
) {
    let raw_by_name: FastHashMap<&str, &RawGrammarDecl> = raws
        .iter()
        .map(|r| (inputs.interner.resolve(r.name).unwrap_or(""), r))
        .collect();
    let mut rule_tys: Vec<TypeId> = vec![env.arena.any; spec.rules.len()];
    let mut idx_by_name: FastHashMap<&str, usize> = FastHashMap::default();
    for (idx, r) in spec.rules.iter().enumerate() {
        idx_by_name.insert(spec.sym_str(r.name), idx);
        if report.rules[idx].kind == RuleKind::Token {
            rule_tys[idx] = env.arena.str_ty;
        }
    }
    for _pass in 0..spec.rules.len().max(1) {
        if !update_rule_types_pass(
            env,
            inputs.interner,
            spec,
            report,
            &raw_by_name,
            &idx_by_name,
            &mut rule_tys,
        ) {
            break;
        }
    }
    let err_rec = env.arena.record([
        (env.r7.pos_sym, env.arena.int_ty),
        (env.r7.expected_sym, env.arena.str_ty),
    ]);
    let syntax_err_ty = env.arena.atom_payload(env.r7.syntax_error_sym, err_rec);
    let mut table = UnitGrammarTable {
        zug1_blob,
        rules: Vec::with_capacity(spec.rules.len()),
        by_name: FastHashMap::default(),
        by_def: FastHashMap::default(),
        by_ty: FastHashMap::default(),
        syntax_error_ty: Some(syntax_err_ty),
    };
    for (idx, r) in spec.rules.iter().enumerate() {
        let Some(raw) = raw_by_name.get(spec.sym_str(r.name)) else {
            continue;
        };
        let rule_idx = table.rules.len() as u32;
        table.by_name.insert(raw.name, rule_idx);
        if let Some(def_id) = raw.def_id {
            table.by_def.insert(def_id, rule_idx);
        }
        table.by_ty.insert(rule_tys[idx], rule_idx);
        table.rules.push(CheckedGrammarRule {
            rule_idx,
            name: raw.name,
            def_id: raw.def_id,
            kind: report.rules[idx].kind,
            mode: report.mode,
            value_ty: rule_tys[idx],
            span: raw.span,
        });
    }
    env.r7.user_grammars = table;
}

fn update_rule_types_pass(
    env: &mut TypeEnv,
    interner: &Interner,
    spec: &UserGrammarSpec,
    report: &GrammarVerifyReport,
    raw_by_name: &FastHashMap<&str, &RawGrammarDecl>,
    idx_by_name: &FastHashMap<&str, usize>,
    rule_tys: &mut [TypeId],
) -> bool {
    let mut changed = false;
    for (idx, r) in spec.rules.iter().enumerate() {
        let prev_ty = rule_tys[idx];
        let rname = spec.sym_str(r.name);
        let raw_opt = raw_by_name.get(rname).copied();
        match report.rules[idx].kind {
            RuleKind::Token => rule_tys[idx] = env.arena.str_ty,
            RuleKind::StructPhrase | RuleKind::BinaryStruct => {
                let sp = raw_opt.map_or_else(Span::synthetic, |raw| raw.span);
                let fields =
                    infer_struct_fields(env, interner, spec, r.body, idx_by_name, rule_tys, sp);
                let rec_ty = env.arena.record(fields.iter().map(|f| (f.name, f.ty)));
                rule_tys[idx] = rec_ty;
                if let Some(raw) = raw_opt
                    && let Some(def_id) = raw.def_id
                {
                    let field_index = fields
                        .iter()
                        .enumerate()
                        .map(|(i, f)| (f.name, i))
                        .collect();
                    env.struct_defs.insert(
                        def_id,
                        StructInfo {
                            def_id,
                            name: raw.name,
                            fields,
                            field_index,
                            record_ty: rec_ty,
                            span: raw.span,
                        },
                    );
                    env.lowered_aliases.insert(def_id, rec_ty);
                    env.set_def_type(def_id, rec_ty);
                }
            }
            RuleKind::Union => {
                let mut arm_tys = Vec::new();
                collect_union_arm_tys(spec, r.body, idx_by_name, rule_tys, &mut arm_tys);
                let uty = if arm_tys.is_empty() {
                    env.arena.any
                } else {
                    env.arena.union(arm_tys)
                };
                rule_tys[idx] = uty;
                if let Some(raw) = raw_opt
                    && let Some(def_id) = raw.def_id
                {
                    env.lowered_aliases.insert(def_id, uty);
                    env.set_def_type(def_id, uty);
                }
            }
        }
        if rule_tys[idx] != prev_ty {
            changed = true;
        }
    }
    changed
}

fn infer_struct_fields(
    env: &mut TypeEnv,
    interner: &Interner,
    spec: &UserGrammarSpec,
    root: GExprId,
    idx_by_name: &FastHashMap<&str, usize>,
    rule_tys: &[TypeId],
    span: Span,
) -> Vec<StructFieldInfo> {
    let mut out = Vec::new();
    let mut seen: FastHashSet<SymId> = FastHashSet::default();
    let mut stack = vec![root];
    while let Some(id) = stack.pop() {
        match &spec.exprs[id.0 as usize] {
            GExpr::Choice { start, len } | GExpr::Seq { start, len } => {
                for &c in spec.child_slice(*start, *len).iter().rev() {
                    stack.push(c);
                }
            }
            GExpr::Item {
                capture: Some(csym),
                primary,
                repeat,
                ..
            } => {
                let Some(usym) = interner.get(spec.sym_str(*csym)) else {
                    continue;
                };
                if !seen.insert(usym) {
                    continue;
                }
                let base_ty = infer_gexpr_ty(env, spec, *primary, idx_by_name, rule_tys);
                let ty = match repeat {
                    RepeatKind::One => base_ty,
                    RepeatKind::Optional => env.arena.union([base_ty, env.r7.none_ty]),
                    RepeatKind::ZeroOrMore | RepeatKind::OneOrMore => env.arena.array(base_ty),
                };
                out.push(StructFieldInfo {
                    name: usym,
                    ty,
                    default: None,
                    span,
                    alias_spans: Vec::new(),
                    ty_span: None,
                });
            }
            GExpr::Item {
                capture: None,
                primary,
                ..
            } => stack.push(*primary),
            _ => {}
        }
    }
    out
}

fn infer_gexpr_ty(
    env: &mut TypeEnv,
    spec: &UserGrammarSpec,
    root: GExprId,
    idx_by_name: &FastHashMap<&str, usize>,
    rule_tys: &[TypeId],
) -> TypeId {
    let mut stack = vec![root];
    let mut parts = Vec::new();
    while let Some(id) = stack.pop() {
        match &spec.exprs[id.0 as usize] {
            GExpr::Literal(_) | GExpr::CharClass(_) | GExpr::Seq { .. } => {
                parts.push(env.arena.str_ty);
            }
            GExpr::BytesLit(_) => parts.push(env.arena.bytes_ty),
            GExpr::Scalar(sc) => parts.push(match sc {
                ScalarType::Bool => env.arena.bool_ty,
                ScalarType::F32 | ScalarType::F64 => env.arena.f64_ty,
                _ => env.arena.int_ty,
            }),
            GExpr::RuleRef(sym) => parts.push(
                idx_by_name
                    .get(spec.sym_str(*sym))
                    .and_then(|&ri| rule_tys.get(ri).copied())
                    .unwrap_or(env.arena.any),
            ),
            GExpr::Choice { start, len } => {
                for &c in spec.child_slice(*start, *len).iter().rev() {
                    stack.push(c);
                }
            }
            GExpr::Item { primary, .. } => stack.push(*primary),
        }
    }
    env.arena.union(parts)
}

fn collect_union_arm_tys(
    spec: &UserGrammarSpec,
    root: GExprId,
    idx_by_name: &FastHashMap<&str, usize>,
    rule_tys: &[TypeId],
    out: &mut Vec<TypeId>,
) {
    let mut stack = vec![root];
    while let Some(id) = stack.pop() {
        match &spec.exprs[id.0 as usize] {
            GExpr::Choice { start, len } | GExpr::Seq { start, len } => {
                for &c in spec.child_slice(*start, *len).iter().rev() {
                    stack.push(c);
                }
            }
            GExpr::Item { primary, .. } => stack.push(*primary),
            GExpr::RuleRef(sym) => {
                if let Some(&ri) = idx_by_name.get(spec.sym_str(*sym)) {
                    out.push(rule_tys[ri]);
                }
            }
            _ => {}
        }
    }
}
