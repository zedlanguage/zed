//! Compiler-extracted specification surface backing `zedc spec`, `zedc context`,
//! and `zedc diff` (`R9-04c/agent-review-surface`).
//!
//! All traversals are strictly iterative and run in `<= O(n log n)` worst-case
//! time with deterministic canonical output.

#![forbid(unsafe_code)]

use std::collections::BTreeSet;

use anyhow::{Result, bail};
use zed_driver::{
    CompileConfig, CompiledUnit, DiagFormat, SyntaxMode, compile_source_with_mode, hash_source_hex,
};
use zed_hash::FastHashMap;
use zed_intern::{Interner, SymId};
use zed_syntax::ast::{
    Annot, AstArena, Decl, DeclId, Expr, ExprId, Param, Stmt, StmtId, Type as AstType,
    TypeId as AstTypeId,
};
use zed_types::TypeNode;
use zed_zir::{ApplyTarget, NodeKind, RegionId, ZirModule};

use crate::agent_review_pack::{classify_annots, is_known_port_name, record_push_target};
use crate::cover_and_ports::{port_op_label, push_child_regions};

/// Single function parameter in a compiler-extracted specification.
#[derive(Clone, Debug, PartialEq, Eq)]
pub(crate) struct ParamSpec {
    pub(crate) name: String,
    pub(crate) ty: String,
}

/// Compiler-extracted specification for one top-level function or method.
#[derive(Clone, Debug, PartialEq, Eq)]
pub(crate) struct FnSpecSurface {
    pub(crate) name: String,
    pub(crate) local: bool,
    pub(crate) params: Vec<ParamSpec>,
    pub(crate) ret_ty: String,
    pub(crate) signature: String,
    pub(crate) effects: Vec<String>,
    pub(crate) capabilities: Vec<String>,
    pub(crate) contracts: Vec<String>,
    pub(crate) foreign_calls: Vec<String>,
    pub(crate) assumptions: Vec<String>,
    pub(crate) bug_markers: Vec<String>,
    pub(crate) idempotent_write: bool,
    pub(crate) callees: Vec<String>,
}

/// Complete compiler-extracted surface for one checked `.zed` module.
#[derive(Clone, Debug, PartialEq, Eq)]
pub(crate) struct ModuleSpecSurface {
    pub(crate) file: String,
    pub(crate) unit_hash: String,
    pub(crate) functions: Vec<FnSpecSurface>,
    pub(crate) capabilities: Vec<String>,
    pub(crate) effects: Vec<String>,
    pub(crate) foreign_calls: Vec<String>,
    pub(crate) assumptions: Vec<String>,
    pub(crate) bug_markers: Vec<String>,
}

/// Compiles `source` and extracts its complete [`ModuleSpecSurface`].
pub(crate) fn extract_module_spec(
    file_label: &str,
    source: &str,
    mode: SyntaxMode,
) -> Result<ModuleSpecSurface> {
    let unit = compile_source_with_mode(file_label, source, CompileConfig::default(), mode)?;
    if unit.has_errors() {
        bail!("{}", unit.render_diagnostics(DiagFormat::Plain));
    }
    Ok(extract_module_spec_from_unit(
        file_label,
        source.len(),
        &hash_source_hex(source),
        &unit,
    ))
}

/// Extracts [`ModuleSpecSurface`] directly from an already-compiled [`CompiledUnit`].
pub(crate) fn extract_module_spec_from_unit(
    file_label: &str,
    source_len: usize,
    unit_hash: &str,
    unit: &CompiledUnit,
) -> ModuleSpecSurface {
    let zir_info = unit
        .residual()
        .map(|r| collect_zir_func_info(&r.residual_module, &unit.interner))
        .unwrap_or_default();
    let arena = &unit.staged.parsed.arena;
    let mut fn_slots: Vec<(usize, usize, FnSpecSurface)> =
        Vec::with_capacity(unit.staged.parsed.top_decls.len());
    for &raw_id in &unit.staged.parsed.top_decls {
        if let Some(sp) = arena.decl_span(raw_id)
            && sp.start.as_usize() < source_len
            && let Some(spec) = extract_decl_fn_spec(unit, raw_id, &zir_info)
        {
            fn_slots.push((sp.start.as_usize(), sp.end.as_usize(), spec));
        }
    }
    if fn_slots.windows(2).any(|w| w[0].0 > w[1].0) {
        fn_slots.sort_unstable_by_key(|(lo, _, _)| *lo);
    }
    attribute_ast_body_facts(unit, source_len, &mut fn_slots);

    let mut all_caps = BTreeSet::new();
    let mut all_effs = BTreeSet::new();
    let mut all_foreign = BTreeSet::new();
    let mut all_assumes = BTreeSet::new();
    let mut all_bugs = BTreeSet::new();
    let mut functions = Vec::with_capacity(fn_slots.len());
    for (_, _, f) in fn_slots {
        all_caps.extend(f.capabilities.iter().cloned());
        all_effs.extend(f.effects.iter().cloned());
        all_foreign.extend(f.foreign_calls.iter().cloned());
        all_assumes.extend(f.assumptions.iter().cloned());
        all_bugs.extend(f.bug_markers.iter().cloned());
        functions.push(f);
    }
    ModuleSpecSurface {
        file: file_label.to_owned(),
        unit_hash: unit_hash.to_owned(),
        functions,
        capabilities: all_caps.into_iter().collect(),
        effects: all_effs.into_iter().collect(),
        foreign_calls: all_foreign.into_iter().collect(),
        assumptions: all_assumes.into_iter().collect(),
        bug_markers: all_bugs.into_iter().collect(),
    }
}

#[derive(Default)]
struct ZirFuncInfo {
    ports: Vec<String>,
    callees: Vec<SymId>,
}

fn sort_dedup(v: &mut Vec<String>) {
    if v.len() > 1 {
        v.sort();
        v.dedup();
    }
}

fn push_unique_str(v: &mut Vec<String>, s: &str) {
    if !v.iter().any(|existing| existing == s) {
        v.push(s.to_owned());
    }
}

fn collect_zir_func_info(
    module: &ZirModule,
    interner: &Interner,
) -> FastHashMap<SymId, ZirFuncInfo> {
    let mut by_fn: FastHashMap<SymId, ZirFuncInfo> = FastHashMap::default();
    by_fn.reserve(module.funcs.len());
    let mut stack: Vec<RegionId> = Vec::with_capacity(8);
    for (_fid, fdef) in module.funcs.iter_enumerated() {
        let entry = by_fn.entry(fdef.name).or_default();
        stack.clear();
        stack.push(fdef.body);
        while let Some(rid) = stack.pop() {
            if let Some(reg) = module.regions.get(rid) {
                for &nid in &reg.nodes {
                    if let Some(node) = module.nodes.get(nid) {
                        match &node.kind {
                            NodeKind::PortCall { port, op, .. } => {
                                let pname = interner.resolve_or_empty(*port);
                                let label = format!("{pname}:{}", port_op_label(*op));
                                if !entry.ports.iter().any(|e| e == &label) {
                                    entry.ports.push(label);
                                }
                            }
                            NodeKind::Apply {
                                target: ApplyTarget::Direct(dst),
                            } => {
                                if let Some(callee_def) = module.funcs.get(*dst)
                                    && !entry.callees.contains(&callee_def.name)
                                {
                                    entry.callees.push(callee_def.name);
                                }
                            }
                            _ => {}
                        }
                        push_child_regions(module, &node.kind, &mut stack);
                    }
                }
            }
        }
    }
    by_fn
}

fn find_owner_slot_cached(
    slots: &[(usize, usize, FnSpecSurface)],
    byte_pos: usize,
    hint: &mut usize,
) -> Option<usize> {
    if let Some(&(lo, hi, _)) = slots.get(*hint) {
        if byte_pos >= lo && byte_pos < hi {
            return Some(*hint);
        }
        if let Some(&(nlo, nhi, _)) = slots.get(*hint + 1)
            && byte_pos >= nlo
            && byte_pos < nhi
        {
            *hint += 1;
            return Some(*hint);
        }
    }
    let idx = slots.partition_point(|(lo, _, _)| *lo <= byte_pos);
    let cand = idx.checked_sub(1)?;
    if byte_pos < slots[cand].1 {
        *hint = cand;
        Some(cand)
    } else {
        None
    }
}

fn attribute_ast_body_facts(
    unit: &CompiledUnit,
    source_len: usize,
    slots: &mut [(usize, usize, FnSpecSurface)],
) {
    if slots.is_empty() {
        return;
    }
    let arena = &unit.staged.parsed.arena;
    let interner = &unit.interner;
    let mut hint = 0usize;

    for raw in 0..arena.expr_count() {
        let eid = ExprId(raw as u32);
        match arena.expr(eid) {
            Some(Expr::Atom(sym)) if interner.resolve_or_empty(*sym) == "bug" => {
                if let Some(sp) = arena.expr_span(eid)
                    && sp.start.as_usize() < source_len
                    && let Some(owner) =
                        find_owner_slot_cached(slots, sp.start.as_usize(), &mut hint)
                {
                    push_unique_str(&mut slots[owner].2.bug_markers, "#bug");
                }
            }
            Some(Expr::Call { .. }) => {
                if let Some(sp) = arena.expr_span(eid)
                    && sp.start.as_usize() < source_len
                    && let Some(cname) = resolve_call_name(unit, eid)
                    && let Some(owner) =
                        find_owner_slot_cached(slots, sp.start.as_usize(), &mut hint)
                {
                    push_unique_str(&mut slots[owner].2.callees, cname);
                }
            }
            Some(Expr::Field { field, .. } | Expr::SafeField { field, .. }) => {
                let field_name = interner.resolve_or_empty(*field);
                if is_known_port_name(field_name)
                    && let Some(sp) = arena.expr_span(eid)
                    && sp.start.as_usize() < source_len
                    && let Some(owner) =
                        find_owner_slot_cached(slots, sp.start.as_usize(), &mut hint)
                {
                    push_unique_str(&mut slots[owner].2.capabilities, field_name);
                }
            }
            _ => {}
        }
    }

    let mut stmt_caps = BTreeSet::new();
    hint = 0;
    for raw in 0..arena.stmt_count() {
        let sid = StmtId(raw as u32);
        if let Some(
            Stmt::Push { target, .. }
            | Stmt::Emit {
                target: Some(target),
                ..
            },
        ) = arena.stmt(sid)
            && let Some(sp) = arena.stmt_span(sid)
            && sp.start.as_usize() < source_len
            && let Some(owner) = find_owner_slot_cached(slots, sp.start.as_usize(), &mut hint)
        {
            stmt_caps.clear();
            record_push_target(target, interner, &mut stmt_caps);
            for cap in &stmt_caps {
                push_unique_str(&mut slots[owner].2.capabilities, cap);
            }
        }
    }

    for (_, _, f) in slots.iter_mut() {
        sort_dedup(&mut f.capabilities);
        sort_dedup(&mut f.callees);
        sort_dedup(&mut f.bug_markers);
    }
}

fn resolve_call_name(unit: &CompiledUnit, call_id: ExprId) -> Option<&str> {
    let did = *unit.staged.typed.selected_calls.get(call_id.0)?;
    let info = unit.staged.resolved.defs.get(did)?;
    Some(unit.interner.resolve_or_empty(info.name))
}

fn unwrap_decl_annots(arena: &AstArena, mut id: DeclId) -> (DeclId, Vec<&Annot>) {
    let mut annots = Vec::new();
    while let Some(Decl::Annotated {
        annots: layer,
        decl,
    }) = arena.decl(id)
    {
        annots.extend(layer.iter());
        id = *decl;
    }
    (id, annots)
}

fn extract_decl_fn_spec(
    unit: &CompiledUnit,
    raw_id: DeclId,
    zir_info: &FastHashMap<SymId, ZirFuncInfo>,
) -> Option<FnSpecSurface> {
    let arena = &unit.staged.parsed.arena;
    let interner = &unit.interner;
    let (inner_id, annots) = unwrap_decl_annots(arena, raw_id);
    let (name_sym, name, local, params, ret_ty_ast) = match arena.decl(inner_id)? {
        Decl::Function {
            local,
            name,
            params,
            ret_ty,
            ..
        } => (
            *name,
            interner.resolve_or_empty(*name).to_owned(),
            *local,
            params.as_slice(),
            *ret_ty,
        ),
        Decl::Method {
            local,
            receiver,
            name,
            params,
            ret_ty,
            ..
        } => (
            *name,
            format!(
                "{}.{}",
                interner.resolve_or_empty(*receiver),
                interner.resolve_or_empty(*name)
            ),
            *local,
            params.as_slice(),
            *ret_ty,
        ),
        _ => return None,
    };

    let def_id = unit.staged.resolved.decl_def(inner_id);
    let (param_specs, ret_ty) = extract_signature(unit, def_id, params, ret_ty_ast);
    let signature = format_fn_signature(&param_specs, &ret_ty);

    let (contracts, foreign_calls, assumptions) = classify_annots(arena, interner, &annots);
    let (mut effects, mut capabilities, idempotent_write) = extract_def_effects(unit, def_id);
    let mut callees = Vec::new();
    if let Some(zi) = zir_info.get(&name_sym) {
        for p in &zi.ports {
            push_unique_str(&mut capabilities, p);
        }
        callees.reserve_exact(zi.callees.len());
        for &c in &zi.callees {
            push_unique_str(&mut callees, interner.resolve_or_empty(c));
        }
    }
    sort_dedup(&mut effects);
    sort_dedup(&mut capabilities);
    sort_dedup(&mut callees);

    Some(FnSpecSurface {
        name,
        local,
        params: param_specs,
        ret_ty,
        signature,
        effects,
        capabilities,
        contracts: contracts.into_iter().collect(),
        foreign_calls: foreign_calls.into_iter().collect(),
        assumptions: assumptions.into_iter().collect(),
        bug_markers: Vec::new(),
        idempotent_write,
        callees,
    })
}

fn extract_def_effects(
    unit: &CompiledUnit,
    def_id: Option<zed_resolve::DefId>,
) -> (Vec<String>, Vec<String>, bool) {
    let mut effects = Vec::new();
    let mut capabilities = Vec::new();
    let mut idempotent_write = false;
    if let Some(did) = def_id {
        let eff = unit.staged.typed.effects.def_effects(did);
        if eff.reads_external {
            effects.push("readsExternal".to_owned());
        }
        if eff.writes_external {
            effects.push("writesExternal".to_owned());
        }
        if let Some(facts) = unit.staged.typed.effects.def_facts.get(did) {
            for &grant in &facts.capability_grants {
                push_unique_str(&mut capabilities, unit.interner.resolve_or_empty(grant));
            }
        }
        if let Some(idem) = unit.staged.typed.effects.def_idempotency.get(did)
            && idem.idempotent_write
        {
            idempotent_write = true;
            if eff.writes_external {
                effects.push("idempotentWrite".to_owned());
            }
        }
    }
    (effects, capabilities, idempotent_write)
}

fn format_fn_signature(param_specs: &[ParamSpec], ret_ty: &str) -> String {
    let mut signature = String::with_capacity(8 + param_specs.len() * 12 + ret_ty.len());
    signature.push('(');
    for (i, p) in param_specs.iter().enumerate() {
        if i > 0 {
            signature.push_str(", ");
        }
        signature.push_str(&p.name);
        signature.push_str(": ");
        signature.push_str(&p.ty);
    }
    signature.push_str(") -> ");
    signature.push_str(ret_ty);
    signature
}

fn format_ast_type_fast(arena: &AstArena, interner: &Interner, tid: AstTypeId) -> String {
    if arena.type_facets(tid).is_none_or(<[_]>::is_empty)
        && let Some(AstType::Name(segs)) = arena.ty(tid)
        && let [sym] = segs.as_slice()
    {
        return interner.resolve_or_empty(*sym).to_owned();
    }
    zed_syntax::format::format_type(arena, interner, tid)
}

fn extract_signature(
    unit: &CompiledUnit,
    def_id: Option<zed_resolve::DefId>,
    params: &[Param],
    ret_ty_ast: Option<AstTypeId>,
) -> (Vec<ParamSpec>, String) {
    let typed = &unit.staged.typed;
    let sem_fn = def_id
        .and_then(|d| typed.def_type(d))
        .and_then(|tid| typed.arena.get(tid))
        .and_then(|n| match n {
            TypeNode::Fn { params, ret } => Some((&params[..], *ret)),
            _ => None,
        });
    let mut param_specs = Vec::with_capacity(params.len());
    for (idx, p) in params.iter().enumerate() {
        let pname = unit.interner.resolve_or_empty(p.name).to_owned();
        let ty = p
            .ty
            .map(|ast_t| format_ast_type_fast(&unit.staged.parsed.arena, &unit.interner, ast_t))
            .or_else(|| {
                sem_fn
                    .and_then(|(ps, _)| ps.get(idx))
                    .map(|&sem_t| typed.arena.format_type(sem_t, &unit.interner))
            })
            .unwrap_or_default();
        param_specs.push(ParamSpec { name: pname, ty });
    }
    let ret_ty = ret_ty_ast
        .map(|ast_r| format_ast_type_fast(&unit.staged.parsed.arena, &unit.interner, ast_r))
        .or_else(|| sem_fn.map(|(_, sem_r)| typed.arena.format_type(sem_r, &unit.interner)))
        .unwrap_or_default();
    (param_specs, ret_ty)
}
