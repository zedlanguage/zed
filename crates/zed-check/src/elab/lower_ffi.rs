//! Elaboration wiring for `@foreign("lib", "sym", ...)` native/isolated import
//! stubs, `@export("c", ...)` side-table records, and `zed-kernel` oracle
//! bindings (`R7-03a/foreign-call`, `R7-03a/dag-export`, `R7-03a/proc-isolate`).

#![forbid(unsafe_code)]

use zed_hash::{FastHashMap, FastHashSet};
use zed_intern::{Interner, SymId};
use zed_kernel::{Term, Value};
use zed_resolve::DefId;
use zed_span::Span;
use zed_syntax::ast::{
    Annot, AstArena, CallArg, Decl, DeclId, Expr, ExprId, Param, Type as AstType,
    TypeId as AstTypeId,
};
use zed_types::TypeNode;
use zed_zir::{
    ConstVal, EdgeFact, ParamSpec, Purity, ZirCExport, ZirFfiPrim, ZirForeignImport, ZirType,
};

use crate::elab::ElabError;
use crate::elab::kernel_bridge::{KFuncInfo, KernelLowerer, def_sym};
use crate::elab::lower_expr_step::{FuncMeta, ZirLowerer};
use crate::elab::lower_ty::lower_type_to_edge_fact;

/// Registers ZIR stub functions and [`ZirForeignImport`] metadata for all live
/// `@foreign` signatures, plus [`ZirCExport`] side-table entries for all live
/// `@export("c")` functions.
pub(crate) fn register_ffi_decls_and_exports(
    ctx: &mut ZirLowerer<'_>,
    top_decls: &[DeclId],
    live_defs: Option<&FastHashSet<DefId>>,
) -> Result<(), ElabError> {
    let opaque_structs = collect_opaque_foreign_structs(ctx.ast, top_decls, ctx.interner);
    let foreign_c_syms = collect_foreign_c_symbols(ctx.ast, top_decls, ctx.interner);
    for &raw_id in top_decls {
        let (annots, inner_id) = unwrap_decl_annots(ctx.ast, raw_id);
        if let Some(fa) = find_annot(&annots, ctx.interner, "foreign") {
            register_foreign_stub(
                ctx,
                fa,
                inner_id,
                live_defs,
                &opaque_structs,
                &foreign_c_syms,
            )?;
        }
        if let Some(ea) = find_annot(&annots, ctx.interner, "export") {
            register_c_export_meta(ctx, ea, inner_id);
        }
    }
    Ok(())
}

/// Collects top-level declarations and registers placeholder lambdas and callable
/// parameter metadata in [`KernelLowerer`] so `lower_unit_to_kernel` succeeds
/// cleanly on modules that declare and call `@foreign` signatures.
pub(crate) fn collect_kernel_decls_and_ffi(ctx: &mut KernelLowerer<'_>, top_decls: &[DeclId]) {
    ctx.collect_decls(top_decls);
    register_kernel_foreign_stubs(ctx, top_decls);
}

fn register_kernel_foreign_stubs(ctx: &mut KernelLowerer<'_>, top_decls: &[DeclId]) {
    for &raw_id in top_decls {
        let (annots, inner_id) = unwrap_decl_annots(ctx.ast, raw_id);
        let (Some(_), Some(Decl::Signature { name, ty, .. }), Some(def_id)) = (
            find_annot(&annots, ctx.interner, "foreign"),
            ctx.ast.decl(inner_id),
            ctx.resolved.decl_def(inner_id),
        ) else {
            continue;
        };
        let Some(AstType::Arrow { params, .. }) = ctx.ast.ty(*ty) else {
            continue;
        };
        let span = ctx.ast.decl_span(inner_id).unwrap_or_else(Span::synthetic);
        let synth_params: Vec<Param> = params
            .iter()
            .enumerate()
            .map(|(i, p)| Param {
                name: p.name.unwrap_or(SymId(0xF000_0000 | (i as u32))),
                ty: Some(p.ty),
                default: None,
                span: ctx.ast.type_span(p.ty).unwrap_or(span),
            })
            .collect();
        let lam_params: Vec<SymId> = synth_params.iter().map(|_| ctx.fresh_sym()).collect();
        let body_term = ctx.arena.alloc_spanned(Term::Lit(Value::Unit), span);
        let lam = ctx.arena.alloc_spanned(
            Term::Lambda {
                params: lam_params,
                body: body_term,
            },
            span,
        );
        let fsym = def_sym(def_id);
        ctx.scope_syms.insert(*name, fsym);
        ctx.preamble.push((fsym, lam));
        let _ = ctx.def_terms.insert(def_id, lam);
        ctx.func_infos.insert(
            def_id,
            KFuncInfo {
                name: *name,
                params: synth_params,
                is_method: false,
                body: ExprId(0),
                span,
            },
        );
    }
}

struct ForeignParamsLowered {
    param_specs: Vec<ParamSpec>,
    param_facts: Vec<EdgeFact>,
    ast_params: Vec<Param>,
    ffi_params: Vec<ZirFfiPrim>,
    param_consumes: Vec<bool>,
}

fn lower_foreign_params(
    ctx: &ZirLowerer<'_>,
    params: &[zed_syntax::ast::ArrowParam],
    fn_param_tys: &[zed_types::TypeId],
    opaque_structs: &FastHashSet<SymId>,
    span: Span,
) -> ForeignParamsLowered {
    let n = params.len();
    let mut out = ForeignParamsLowered {
        param_specs: Vec::with_capacity(n),
        param_facts: Vec::with_capacity(n),
        ast_params: Vec::with_capacity(n),
        ffi_params: Vec::with_capacity(n),
        param_consumes: Vec::with_capacity(n),
    };
    for (idx, p) in params.iter().enumerate() {
        let pname = p.name.unwrap_or(SymId(0xF000_0000 | (idx as u32)));
        let pspan = ctx.ast.type_span(p.ty).unwrap_or(span);
        let pfact = fn_param_tys.get(idx).map_or_else(EdgeFact::unknown, |&t| {
            lower_type_to_edge_fact(&ctx.typed.arena, t)
        });
        out.param_specs.push(ParamSpec {
            name: Some(pname),
            fact: pfact.clone(),
        });
        out.param_facts.push(pfact);
        out.ast_params.push(Param {
            name: pname,
            ty: Some(p.ty),
            default: None,
            span: pspan,
        });
        out.ffi_params.push(classify_ast_ffi_prim(
            ctx.ast,
            p.ty,
            ctx.interner,
            opaque_structs,
        ));
        out.param_consumes
            .push(type_has_facet(ctx.ast, p.ty, ctx.interner, "consumes"));
    }
    out
}

fn register_foreign_stub(
    ctx: &mut ZirLowerer<'_>,
    annot: &Annot,
    inner_id: DeclId,
    live_defs: Option<&FastHashSet<DefId>>,
    opaque_structs: &FastHashSet<SymId>,
    foreign_c_syms: &FastHashMap<SymId, String>,
) -> Result<(), ElabError> {
    let (Some(Decl::Signature { name, ty, .. }), Some(def_id), Some(library), Some(symbol)) = (
        ctx.ast.decl(inner_id),
        ctx.resolved.decl_def(inner_id),
        extract_str_arg(ctx.ast, &annot.args, 0, ctx.interner),
        extract_str_arg(ctx.ast, &annot.args, 1, ctx.interner),
    ) else {
        return Ok(());
    };
    let Some(AstType::Arrow { params, ret, .. }) = ctx.ast.ty(*ty) else {
        return Ok(());
    };
    if live_defs.is_some_and(|live| !live.contains(&def_id)) {
        return Ok(());
    }
    let span = ctx.ast.decl_span(inner_id).unwrap_or_else(Span::synthetic);
    let (fn_param_tys, ret_ty) = match ctx
        .typed
        .def_type(def_id)
        .and_then(|t| ctx.typed.arena.get(t).cloned())
    {
        Some(TypeNode::Fn { params: ps, ret }) => (ps.to_vec(), ret),
        _ => (Vec::new(), ctx.typed.arena.any),
    };
    let lp = lower_foreign_params(ctx, params, &fn_param_tys, opaque_structs, span);
    let mut ret_fact = lower_type_to_edge_fact(&ctx.typed.arena, ret_ty);
    ret_fact.purity = Purity::Impure;
    let (fid, body_rid, param_vids) =
        ctx.builder
            .begin_function(*name, &lp.param_specs, false, span)?;
    let (_, ret_vid) = ctx.builder.emit_const(
        body_rid,
        placeholder_const_for(&ret_fact.ty),
        ret_fact.clone(),
        span,
    )?;
    ctx.builder.set_region_results(body_rid, &[ret_vid])?;
    let sym_or_max = |s: &str| ctx.interner.get(s).map_or(u32::MAX, |id| id.0);
    ctx.builder.record_foreign_import(ZirForeignImport {
        func: fid,
        library,
        symbol,
        isolated: extract_bool_named(ctx.ast, &annot.args, "isolate", ctx.interner) == Some(true),
        commutes_all: extract_atom_named(ctx.ast, &annot.args, "commutes", ctx.interner).as_deref()
            == Some("all"),
        params: lp.ffi_params,
        param_consumes: lp.param_consumes,
        ret: classify_ast_ffi_prim(ctx.ast, *ret, ctx.interner, opaque_structs),
        ret_must_consume: type_tree_has_facet(ctx.ast, *ret, ctx.interner, "mustConsume"),
        release_symbol: extract_release_or_abort_sym(ctx.ast, *ret, ctx.interner, foreign_c_syms),
        lost_atom: sym_or_max("lost"),
        signal_atom: sym_or_max("signal"),
        exit_atom: sym_or_max("exit"),
        none_atom: sym_or_max("none"),
    });
    let _ = ctx.func_ids.insert(def_id, fid);
    ctx.func_meta.insert(
        def_id,
        FuncMeta {
            func_id: fid,
            body_rid,
            param_vids,
            param_facts: lp.param_facts,
            ret_fact,
            ast_params: lp.ast_params,
            is_method: false,
            body_expr: ExprId(0),
        },
    );
    Ok(())
}

fn register_c_export_meta(ctx: &mut ZirLowerer<'_>, annot: &Annot, inner_id: DeclId) {
    if extract_str_arg(ctx.ast, &annot.args, 0, ctx.interner).as_deref() != Some("c") {
        return;
    }
    let (Some(Decl::Function { name, .. }), Some(def_id)) =
        (ctx.ast.decl(inner_id), ctx.resolved.decl_def(inner_id))
    else {
        return;
    };
    let Some(&fid) = ctx.func_ids.get(def_id) else {
        return;
    };
    ctx.builder.record_c_export(ZirCExport {
        func: fid,
        c_symbol: extract_str_named(ctx.ast, &annot.args, "name", ctx.interner).unwrap_or_default(),
        zed_name: ctx.interner.resolve_or_empty(*name).to_owned(),
        arena_mode: extract_bool_named(ctx.ast, &annot.args, "arena", ctx.interner) == Some(true),
    });
}

fn placeholder_const_for(ty: &ZirType) -> ConstVal {
    match ty {
        ZirType::Unit => ConstVal::Unit,
        ZirType::Bool => ConstVal::Bool(false),
        ZirType::Int => ConstVal::Int(zed_num::Int::zero()),
        ZirType::F64 => ConstVal::F64(zed_num::CanonF64::new(0.0)),
        ZirType::F32 => ConstVal::F32(zed_num::CanonF32::new(0.0)),
        _ => ConstVal::Unit,
    }
}

fn classify_ast_ffi_prim(
    ast: &AstArena,
    root: AstTypeId,
    interner: &Interner,
    opaque_structs: &FastHashSet<SymId>,
) -> ZirFfiPrim {
    let mut nullable = false;
    let mut payload = root;
    let mut stack = vec![root];
    while let Some(tid) = stack.pop() {
        match ast.ty(tid) {
            Some(AstType::Or(arms)) => stack.extend(arms.iter().rev().copied()),
            Some(AstType::Atom(sym)) => {
                if interner.resolve(*sym) == Some("none") {
                    nullable = true;
                }
            }
            _ => payload = tid,
        }
    }
    match ast.ty(payload) {
        Some(AstType::Tuple(xs)) if xs.is_empty() => ZirFfiPrim::Void,
        Some(AstType::Name(path)) => match path.last().and_then(|&s| interner.resolve(s)) {
            Some("bool") => ZirFfiPrim::Bool,
            Some("i8") => ZirFfiPrim::I8,
            Some("u8") => ZirFfiPrim::U8,
            Some("i16") => ZirFfiPrim::I16,
            Some("u16") => ZirFfiPrim::U16,
            Some("i32" | "Fd") => ZirFfiPrim::I32,
            Some("u32") => ZirFfiPrim::U32,
            Some("i64") => ZirFfiPrim::I64,
            Some("u64") => ZirFfiPrim::U64,
            Some("isize") => ZirFfiPrim::ISize,
            Some("usize") => ZirFfiPrim::USize,
            Some("f32") => ZirFfiPrim::F32,
            Some("f64") => ZirFfiPrim::F64,
            Some("Unit") => ZirFfiPrim::Void,
            _ => ZirFfiPrim::I64,
        },
        Some(AstType::Apply { path, args })
            if path.last().and_then(|&s| interner.resolve(s)) == Some("Ptr") =>
        {
            let is_opaque = args.first().is_some_and(|a0| {
                matches!(
                    ast.ty(a0.ty),
                    Some(AstType::Name(pp)) if pp.last().is_some_and(|s| opaque_structs.contains(s))
                )
            });
            match (is_opaque, nullable) {
                (true, true) => ZirFfiPrim::NullableHandle,
                (true, false) => ZirFfiPrim::Handle,
                (false, true) => ZirFfiPrim::NullablePtr,
                (false, false) => ZirFfiPrim::Ptr,
            }
        }
        _ => ZirFfiPrim::I64,
    }
}

fn collect_opaque_foreign_structs(
    ast: &AstArena,
    top_decls: &[DeclId],
    interner: &Interner,
) -> FastHashSet<SymId> {
    let mut out = FastHashSet::default();
    for &raw_id in top_decls {
        let (annots, inner_id) = unwrap_decl_annots(ast, raw_id);
        if find_annot(&annots, interner, "foreign").is_some()
            && let Some(Decl::Struct { name, fields, .. }) = ast.decl(inner_id)
            && fields.is_empty()
        {
            out.insert(*name);
        }
    }
    out
}

fn collect_foreign_c_symbols(
    ast: &AstArena,
    top_decls: &[DeclId],
    interner: &Interner,
) -> FastHashMap<SymId, String> {
    let mut out = FastHashMap::default();
    for &raw_id in top_decls {
        let (annots, inner_id) = unwrap_decl_annots(ast, raw_id);
        if let Some(fa) = find_annot(&annots, interner, "foreign")
            && let Some(Decl::Signature { name, .. }) = ast.decl(inner_id)
            && let Some(csym) = extract_str_arg(ast, &fa.args, 1, interner)
        {
            out.insert(*name, csym);
        }
    }
    out
}

fn unwrap_decl_annots(ast: &AstArena, mut did: DeclId) -> (Vec<Annot>, DeclId) {
    let mut annots = Vec::new();
    while let Some(Decl::Annotated { annots: a, decl }) = ast.decl(did) {
        annots.extend(a.iter().cloned());
        did = *decl;
    }
    (annots, did)
}

fn find_annot<'a>(annots: &'a [Annot], interner: &Interner, want: &str) -> Option<&'a Annot> {
    annots
        .iter()
        .find(|a| interner.resolve(a.name) == Some(want))
}

fn type_has_facet(ast: &AstArena, tid: AstTypeId, interner: &Interner, want: &str) -> bool {
    ast.type_facets(tid)
        .is_some_and(|fs| fs.iter().any(|f| interner.resolve(f.facet) == Some(want)))
}

fn type_tree_has_facet(ast: &AstArena, root: AstTypeId, interner: &Interner, want: &str) -> bool {
    let mut stack = vec![root];
    while let Some(tid) = stack.pop() {
        if type_has_facet(ast, tid, interner, want) {
            return true;
        }
        if let Some(AstType::Or(arms)) = ast.ty(tid) {
            stack.extend(arms.iter().copied());
        }
    }
    false
}

fn extract_release_or_abort_sym(
    ast: &AstArena,
    root: AstTypeId,
    interner: &Interner,
    foreign_c_syms: &FastHashMap<SymId, String>,
) -> Option<String> {
    let mut stack = vec![root];
    while let Some(tid) = stack.pop() {
        if let Some(fs) = ast.type_facets(tid) {
            for f in fs {
                if matches!(interner.resolve(f.facet), Some("release" | "onAbort"))
                    && let Some(eid) = f.args.first().and_then(|a| a.value)
                    && let Some(Expr::Name(sym)) = ast.expr(eid)
                {
                    return foreign_c_syms
                        .get(sym)
                        .cloned()
                        .or_else(|| interner.resolve(*sym).map(ToOwned::to_owned));
                }
            }
        }
        if let Some(AstType::Or(arms)) = ast.ty(tid) {
            stack.extend(arms.iter().copied());
        }
    }
    None
}

fn extract_str_arg(
    ast: &AstArena,
    args: &[CallArg],
    idx: usize,
    interner: &Interner,
) -> Option<String> {
    let val = args.get(idx)?.value?;
    let Some(Expr::String(sym)) = ast.expr(val) else {
        return None;
    };
    Some(interner.resolve(*sym)?.trim_matches('"').to_owned())
}

fn named_arg_expr<'a>(
    ast: &'a AstArena,
    args: &[CallArg],
    key: &str,
    interner: &Interner,
) -> Option<&'a Expr> {
    let eid = args
        .iter()
        .find(|a| a.label.and_then(|s| interner.resolve(s)) == Some(key))?
        .value?;
    ast.expr(eid)
}

fn extract_str_named(
    ast: &AstArena,
    args: &[CallArg],
    key: &str,
    interner: &Interner,
) -> Option<String> {
    let Expr::String(sym) = named_arg_expr(ast, args, key, interner)? else {
        return None;
    };
    Some(interner.resolve(*sym)?.trim_matches('"').to_owned())
}

fn extract_bool_named(
    ast: &AstArena,
    args: &[CallArg],
    key: &str,
    interner: &Interner,
) -> Option<bool> {
    let Expr::Bool(b) = named_arg_expr(ast, args, key, interner)? else {
        return None;
    };
    Some(*b)
}

fn extract_atom_named(
    ast: &AstArena,
    args: &[CallArg],
    key: &str,
    interner: &Interner,
) -> Option<String> {
    let Expr::Atom(sym) = named_arg_expr(ast, args, key, interner)? else {
        return None;
    };
    interner.resolve(*sym).map(ToOwned::to_owned)
}
