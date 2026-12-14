//! AST, Perceus RC, and runtime value-trace extraction helpers for [`super::inspect_meta`].

#![forbid(unsafe_code)]

use zed_check::elab::ElaboratedUnit;
use zed_ds::Id;
use zed_hash::{FastHashMap, FastHashSet};
use zed_intern::{Interner, SymId};
use zed_kernel::{EvalValueTrace, VarValueTrace};
use zed_resolve::{DefId, DefKind};
use zed_span::Span;
use zed_stage::StagedUnit;
use zed_syntax::ast::{Annot, AstArena, BindTarget, Decl, DeclId, Expr, ExprId, InitTarget, Stmt};
use zed_syntax::is_primed_name;
use zed_types::{TypeNode, format_type};
use zed_zir::{OwnershipMode, RcOp, ValueId};

use crate::span_map::SpanMapper;

pub(crate) fn push_unique(out: &mut Vec<String>, item: String) {
    if !out.contains(&item) {
        out.push(item);
    }
}

pub(crate) fn unwrap_annot(ast: &AstArena, mut id: DeclId) -> DeclId {
    while let Some(Decl::Annotated { decl, .. }) = ast.decl(id) {
        id = *decl;
    }
    id
}

pub(crate) fn collect_loop_defs(staged: &StagedUnit, interner: &Interner) -> FastHashSet<DefId> {
    let ast = &staged.parsed.arena;
    let mut loop_spans: Vec<(SymId, Span)> = Vec::new();
    for idx in 0..ast.expr_count() {
        let eid = ExprId(u32::try_from(idx).unwrap_or(u32::MAX));
        let Some(sp) = ast.expr_span(eid) else {
            continue;
        };
        match ast.expr(eid) {
            Some(Expr::Loop {
                step_var: Some(sv), ..
            }) => loop_spans.push((*sv, sp)),
            Some(Expr::For { gens, .. }) => {
                for g in gens {
                    for b in &g.binders {
                        if let BindTarget::Name(sym) = *b {
                            loop_spans.push((sym, g.span));
                        }
                    }
                }
            }
            _ => {}
        }
    }
    for idx in 0..ast.stmt_count() {
        let sid = zed_syntax::StmtId(u32::try_from(idx).unwrap_or(u32::MAX));
        let Some(sp) = ast.stmt_span(sid) else {
            continue;
        };
        if let Some(Stmt::Initial { target, .. }) = ast.stmt(sid) {
            match target {
                InitTarget::Typed { name, .. } | InitTarget::Indexed { name, .. } => {
                    loop_spans.push((*name, sp));
                }
                InitTarget::Names(ns) => {
                    for &n in ns {
                        loop_spans.push((n, sp));
                    }
                }
                InitTarget::FrameBoundary { .. } => {}
            }
        }
    }
    let mut out = FastHashSet::default();
    for (def_id, info) in staged.resolved.defs.iter_enumerated() {
        if is_primed_name(interner, info.name).is_some() {
            out.insert(def_id);
            continue;
        }
        if matches!(info.kind, DefKind::Local)
            && loop_spans.iter().any(|&(sym, sp)| {
                sym == info.name && sp.start.0 <= info.span.start.0 && info.span.end.0 <= sp.end.0
            })
        {
            out.insert(def_id);
        }
    }
    out
}

pub(crate) type AstDefFacts = (
    FastHashMap<DefId, Vec<String>>,
    FastHashMap<DefId, Vec<String>>,
    FastHashMap<DefId, Vec<String>>,
    FastHashMap<DefId, Vec<String>>,
);

pub(crate) fn collect_ast_def_facts(
    staged: &StagedUnit,
    interner: &Interner,
    src: &str,
) -> AstDefFacts {
    let ast = &staged.parsed.arena;
    let mut annots_map: FastHashMap<DefId, Vec<String>> = FastHashMap::default();
    let mut taints_map: FastHashMap<DefId, Vec<String>> = FastHashMap::default();
    let mut traits_map: FastHashMap<DefId, Vec<String>> = FastHashMap::default();
    let mut ports_map: FastHashMap<DefId, Vec<String>> = FastHashMap::default();

    for &raw in &staged.parsed.top_decls {
        let mut raw_annots: Vec<&Annot> = Vec::new();
        let mut cur = raw;
        while let Some(Decl::Annotated { annots, decl }) = ast.decl(cur) {
            raw_annots.extend(annots.iter());
            cur = *decl;
        }
        for &def_id in staged.resolved.decl_all_defs(cur) {
            record_decl_annots(
                &raw_annots,
                src,
                interner,
                def_id,
                &mut annots_map,
                &mut taints_map,
                &mut traits_map,
            );
            if let Some(sp) = ast.decl_span(raw)
                && let Some(slice) = src.get(sp.start.as_usize()..sp.end.as_usize())
            {
                scan_slice_facets_and_ports(
                    slice,
                    def_id,
                    &mut taints_map,
                    &mut traits_map,
                    &mut ports_map,
                );
            }
        }
    }
    for (def_id, info) in staged.resolved.defs.iter_enumerated() {
        if info.span.is_synthetic() {
            continue;
        }
        if let Some(slice) = src.get(info.span.start.as_usize()..info.span.end.as_usize()) {
            let preceded_erased = src
                .get(..info.span.start.as_usize())
                .is_some_and(|pre| pre.trim_end().ends_with("@erased"));
            if slice.trim_start().starts_with("@erased") || preceded_erased {
                push_entry(&mut annots_map, def_id, "@erased");
                push_entry(&mut taints_map, def_id, "@erased");
            }
            if matches!(info.kind, DefKind::Param | DefKind::Local) {
                scan_slice_facets_and_ports(
                    slice,
                    def_id,
                    &mut taints_map,
                    &mut traits_map,
                    &mut ports_map,
                );
            }
        }
    }
    (annots_map, taints_map, traits_map, ports_map)
}

fn record_decl_annots(
    annots: &[&Annot],
    src: &str,
    interner: &Interner,
    def_id: DefId,
    annots_map: &mut FastHashMap<DefId, Vec<String>>,
    taints_map: &mut FastHashMap<DefId, Vec<String>>,
    traits_map: &mut FastHashMap<DefId, Vec<String>>,
) {
    for a in annots {
        let nm = interner.resolve_or_empty(a.name);
        let text = src
            .get(a.span.start.as_usize()..a.span.end.as_usize())
            .map_or_else(|| format!("@{nm}"), |s| s.trim().to_owned());
        push_unique(annots_map.entry(def_id).or_default(), text);
        match nm {
            "cryptosafe" | "erased" | "sanitizer" => {
                push_entry(taints_map, def_id, &format!("@{nm}"));
            }
            "associative" | "commutative" | "idempotent" | "monotone" | "distributive"
            | "invertible" | "injective" => push_entry(traits_map, def_id, nm),
            "inexact" | "approx" => push_entry(traits_map, def_id, "inexact"),
            _ => {}
        }
    }
}

fn scan_slice_facets_and_ports(
    slice: &str,
    def_id: DefId,
    taints_map: &mut FastHashMap<DefId, Vec<String>>,
    traits_map: &mut FastHashMap<DefId, Vec<String>>,
    ports_map: &mut FastHashMap<DefId, Vec<String>>,
) {
    for label in ["#secret", "#untrusted"] {
        if slice.contains(label) && slice.contains("taint(") {
            push_entry(taints_map, def_id, label);
        }
    }
    for law in [
        "associative",
        "commutative",
        "idempotent",
        "monotone",
        "distributive",
        "invertible",
    ] {
        if slice.contains(&format!("@{law}")) || slice.contains(&format!("law {law}")) {
            push_entry(traits_map, def_id, law);
        }
    }
    for port in ["stdout", "stderr", "stdin", "args", "env"] {
        if slice.contains(&format!("m.{port}")) || slice.contains(&format!(".{port} <-")) {
            push_entry(ports_map, def_id, &format!("port({port})"));
        }
    }
}

fn push_entry(map: &mut FastHashMap<DefId, Vec<String>>, def_id: DefId, val: &str) {
    push_unique(map.entry(def_id).or_default(), val.to_owned());
}

pub(crate) fn collect_perceus_facts(
    elab: Option<&ElaboratedUnit>,
) -> (FastHashSet<SymId>, FastHashSet<(SymId, usize)>) {
    let mut reuse_names = FastHashSet::default();
    let mut borrowed_params = FastHashSet::default();
    let Some(elab) = elab else {
        return (reuse_names, borrowed_params);
    };
    for (_, ops) in elab.rc_plan.node_ops.iter() {
        for op in ops.pre.iter().chain(ops.post.iter()) {
            if let RcOp::TryReuse { from, target_node } = *op {
                if let Some(vdef) = elab.module.values.get(from)
                    && let Some(nm) = vdef.name
                {
                    reuse_names.insert(nm);
                }
                for &out_vid in elab.module.node_outputs(target_node).into_iter().flatten() {
                    if let Some(vdef) = elab.module.values.get(out_vid)
                        && let Some(nm) = vdef.name
                    {
                        reuse_names.insert(nm);
                    }
                }
            }
        }
    }
    for (fid, modes) in elab.rc_plan.func_param_modes.iter() {
        if let Some(fdef) = elab.module.funcs.get(fid) {
            for (idx, mode) in modes.iter().enumerate() {
                if *mode == OwnershipMode::Borrowed {
                    borrowed_params.insert((fdef.name, idx));
                }
            }
        }
    }
    (reuse_names, borrowed_params)
}

pub(crate) fn map_trace_to_defs(
    staged: &StagedUnit,
    trace: &EvalValueTrace,
) -> FastHashMap<DefId, VarValueTrace> {
    let mut out = FastHashMap::default();
    for (def_id, info) in staged.resolved.defs.iter_enumerated() {
        let direct_sym = SymId(0x8000_0000 | def_id.0);
        if let Some(vt) = trace.get(direct_sym) {
            out.insert(def_id, vt.clone());
            continue;
        }
        if let Some(elab) = staged.elaborated.as_ref()
            && let Some(cands) = elab.kernel.def_trace_syms.get(&def_id)
            && let Some(vt) = cands.iter().find_map(|&s| trace.get(s))
        {
            out.insert(def_id, vt.clone());
            continue;
        }
        if let Some(elab) = staged.elaborated.as_ref() {
            for (&sym, vt) in trace.vars() {
                if (sym.0 & 0xE000_0000) == 0xA000_0000 {
                    let vid = ValueId::from_u32(sym.0 & 0x1FFF_FFFF);
                    if elab
                        .module
                        .values
                        .get(vid)
                        .is_some_and(|v| v.name == Some(info.name))
                    {
                        out.entry(def_id).or_insert_with(|| vt.clone());
                    }
                }
            }
        }
    }
    out
}

pub(crate) fn collect_top_inlays(
    staged: &StagedUnit,
    interner: &Interner,
    mapper: &SpanMapper,
    was_wrapped: bool,
) -> Vec<String> {
    let mut out = Vec::new();
    for (def_id, info) in staged.resolved.defs.iter_enumerated() {
        if !info.is_top || info.span.is_synthetic() || mapper.is_in_prelude(info.span.start.0) {
            continue;
        }
        let name = interner.resolve_or_empty(info.name);
        if name.starts_with("__zed_") {
            continue;
        }
        if was_wrapped && name == "main" {
            if let Some(ty) = staged.typed.def_type(def_id)
                && let Some(TypeNode::Fn { ret, .. }) = staged.typed.arena.get(ty)
            {
                let rendered = format_type(&staged.typed.arena, interner, *ret);
                out.push(format!("result: {rendered}"));
            }
            continue;
        }
        if !mapper.is_in_user_code(info.span) {
            continue;
        }
        if let Some(ty) = staged.typed.def_type(def_id) {
            let rendered = format_type(&staged.typed.arena, interner, ty);
            out.push(format!("{name}: {rendered}"));
        }
    }
    out
}
