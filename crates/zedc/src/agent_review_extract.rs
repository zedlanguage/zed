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
    Annot, AstArena, Decl, DeclId, Expr, ExprId, Param, Stmt, StmtId, TypeId as AstTypeId,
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
    let mut fn_slots: Vec<(usize, usize, FnSpecSurface)> = Vec::new();
    for &raw_id in &unit.staged.parsed.top_decls {
        if let Some(sp) = arena.decl_span(raw_id)
            && sp.start.as_usize() < source_len
            && let Some(spec) = extract_decl_fn_spec(unit, raw_id, &zir_info)
        {
            fn_slots.push((sp.start.as_usize(), sp.end.as_usize(), spec));
        }
    }
    fn_slots.sort_by_key(|(lo, _, _)| *lo);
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
    ports: BTreeSet<String>,
    callees: BTreeSet<String>,
}

fn collect_zir_func_info(
    module: &ZirModule,
    interner: &Interner,
) -> FastHashMap<SymId, ZirFuncInfo> {
    let mut by_fn: FastHashMap<SymId, ZirFuncInfo> = FastHashMap::default();
    by_fn.reserve(module.funcs.len());
    for (_fid, fdef) in module.funcs.iter_enumerated() {
        let entry = by_fn.entry(fdef.name).or_default();
        let mut stack: Vec<RegionId> = vec![fdef.body];
        while let Some(rid) = stack.pop() {
            if let Some(reg) = module.regions.get(rid) {
                for &nid in &reg.nodes {
                    if let Some(node) = module.nodes.get(nid) {
                        match &node.kind {
                            NodeKind::PortCall { port, op, .. } => {
                                let pname = interner.resolve_or_empty(*port);
                                entry
                                    .ports
                                    .insert(format!("{pname}:{}", port_op_label(*op)));
                            }
                            NodeKind::Apply {
                                target: ApplyTarget::Direct(dst),
                            } => {
                                if let Some(callee_def) = module.funcs.get(*dst) {
                                    let cname = interner.resolve_or_empty(callee_def.name);
                                    entry.callees.insert(cname.to_owned());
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
    let mut extra_caps: Vec<BTreeSet<String>> = vec![BTreeSet::new(); slots.len()];
    let mut extra_callees: Vec<BTreeSet<String>> = vec![BTreeSet::new(); slots.len()];
    let mut extra_bugs: Vec<BTreeSet<String>> = vec![BTreeSet::new(); slots.len()];
    let mut hint = 0usize;

    for raw in 0..arena.expr_count() {
        let eid = ExprId(raw as u32);
        if let Some(sp) = arena.expr_span(eid)
            && sp.start.as_usize() < source_len
            && let Some(owner) = find_owner_slot_cached(slots, sp.start.as_usize(), &mut hint)
        {
            match arena.expr(eid) {
                Some(Expr::Atom(sym)) if interner.resolve_or_empty(*sym) == "bug" => {
                    extra_bugs[owner].insert("#bug".to_owned());
                }
                Some(Expr::Call { .. }) => {
                    if let Some(cname) = resolve_call_name(unit, eid) {
                        extra_callees[owner].insert(cname);
                    }
                }
                Some(Expr::Field { field, .. } | Expr::SafeField { field, .. }) => {
                    let f = interner.resolve_or_empty(*field);
                    if is_known_port_name(f) {
                        extra_caps[owner].insert(f.to_owned());
                    }
                }
                _ => {}
            }
        }
    }

    hint = 0;
    for raw in 0..arena.stmt_count() {
        let sid = StmtId(raw as u32);
        if let Some(sp) = arena.stmt_span(sid)
            && sp.start.as_usize() < source_len
            && let Some(owner) = find_owner_slot_cached(slots, sp.start.as_usize(), &mut hint)
            && let Some(
                Stmt::Push { target, .. }
                | Stmt::Emit {
                    target: Some(target),
                    ..
                },
            ) = arena.stmt(sid)
        {
            record_push_target(target, interner, &mut extra_caps[owner]);
        }
    }

    for (i, (_, _, f)) in slots.iter_mut().enumerate() {
        merge_vec_set(&mut f.capabilities, &extra_caps[i]);
        merge_vec_set(&mut f.callees, &extra_callees[i]);
        merge_vec_set(&mut f.bug_markers, &extra_bugs[i]);
    }
}

fn merge_vec_set(dst: &mut Vec<String>, extra: &BTreeSet<String>) {
    if extra.is_empty() {
        return;
    }
    let mut merged: BTreeSet<String> = dst.drain(..).collect();
    merged.extend(extra.iter().cloned());
    dst.extend(merged);
}

fn resolve_call_name(unit: &CompiledUnit, call_id: ExprId) -> Option<String> {
    let did = *unit.staged.typed.selected_calls.get(call_id.0)?;
    let info = unit.staged.resolved.defs.get(did)?;
    Some(unit.interner.resolve_or_empty(info.name).to_owned())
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
    let sig_params: Vec<String> = param_specs
        .iter()
        .map(|p| format!("{}: {}", p.name, p.ty))
        .collect();
    let signature = format!("({}) -> {}", sig_params.join(", "), ret_ty);

    let (contracts, foreign_calls, assumptions) = classify_annots(arena, interner, &annots);
    let (effects, mut capabilities, idempotent_write) = extract_def_effects(unit, def_id);
    let mut callees = BTreeSet::new();
    if let Some(zi) = zir_info.get(&name_sym) {
        capabilities.extend(zi.ports.iter().cloned());
        callees.extend(zi.callees.iter().cloned());
    }

    Some(FnSpecSurface {
        name,
        local,
        params: param_specs,
        ret_ty,
        signature,
        effects: effects.into_iter().collect(),
        capabilities: capabilities.into_iter().collect(),
        contracts: contracts.into_iter().collect(),
        foreign_calls: foreign_calls.into_iter().collect(),
        assumptions: assumptions.into_iter().collect(),
        bug_markers: Vec::new(),
        idempotent_write,
        callees: callees.into_iter().collect(),
    })
}

fn extract_def_effects(
    unit: &CompiledUnit,
    def_id: Option<zed_resolve::DefId>,
) -> (BTreeSet<String>, BTreeSet<String>, bool) {
    let mut effects = BTreeSet::new();
    let mut capabilities = BTreeSet::new();
    let mut idempotent_write = false;
    if let Some(did) = def_id {
        let eff = unit.staged.typed.effects.def_effects(did);
        if eff.reads_external {
            effects.insert("readsExternal".to_owned());
        }
        if eff.writes_external {
            effects.insert("writesExternal".to_owned());
        }
        if let Some(facts) = unit.staged.typed.effects.def_facts.get(did) {
            for &grant in &facts.capability_grants {
                capabilities.insert(unit.interner.resolve_or_empty(grant).to_owned());
            }
        }
        if let Some(idem) = unit.staged.typed.effects.def_idempotency.get(did)
            && idem.idempotent_write
        {
            idempotent_write = true;
            if eff.writes_external {
                effects.insert("idempotentWrite".to_owned());
            }
        }
    }
    (effects, capabilities, idempotent_write)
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
        let ty =
            p.ty.map(|ast_t| {
                zed_syntax::format::format_type(&unit.staged.parsed.arena, &unit.interner, ast_t)
            })
            .or_else(|| {
                sem_fn
                    .and_then(|(ps, _)| ps.get(idx))
                    .map(|&sem_t| typed.arena.format_type(sem_t, &unit.interner))
            })
            .unwrap_or_default();
        param_specs.push(ParamSpec { name: pname, ty });
    }
    let ret_ty = ret_ty_ast
        .map(|ast_r| {
            zed_syntax::format::format_type(&unit.staged.parsed.arena, &unit.interner, ast_r)
        })
        .or_else(|| sem_fn.map(|(_, sem_r)| typed.arena.format_type(sem_r, &unit.interner)))
        .unwrap_or_default();
    (param_specs, ret_ty)
}
