//! Fail-closed `O(|AST|)` detection of first-class callable/sink flow and
//! pure-data AST types (`int`, `Utf8String`, `Bytes`, closed non-generic
//! structs/collections containing no arrows or unknown types) so interprocedural
//! `ParamFlowRef` analysis skips pure-data compiler state structs (`Parser`,
//! `CompilerState`, `IrFunc`, etc.) in `O(N)` while preserving 100% exact
//! soundness for all higher-order callables and first-class sinks.

#![forbid(unsafe_code)]

use zed_ds::DenseMap;
use zed_hash::{FastHashMap, FastHashSet};
use zed_intern::{Interner, SymId};
use zed_resolve::DefId;
use zed_span::Span;
use zed_syntax::ast::{
    AstArena, Decl, DeclId, Expr, ExprId, Stmt, StmtId, StructField, Type, TypeId,
};

use super::analyze::{TaintBuilder, TaintNodeKey};
use super::closure_env::ClosureEnvMap;
use super::outer_calls::CallChainMap;
use super::transfer::TaintVal;

/// Returns `true` iff the unit contains ANY expression capable of placing a
/// first-class callable or configured sink into a value position (any
/// `Expr::Lambda`, any non-callee `Expr::Name` resolving to a callable `DefId`
/// or sink name, or any punned call/record field referencing one).
pub(super) fn unit_has_first_class_callable_or_sink(b: &TaintBuilder<'_>) -> bool {
    if !b.flows.struct_default_exprs.is_empty()
        || b.nodes
            .iter()
            .any(|m| m.params.iter().any(|p| p.default_expr.is_some()))
    {
        return true;
    }
    let mut direct_callees: FastHashSet<ExprId> = FastHashSet::default();
    for raw in 0..b.ast.expr_count() {
        let eid = ExprId(raw as u32);
        if let Some(Expr::Call { callee, .. }) = b.ast.expr(eid)
            && matches!(b.ast.expr(*callee), Some(Expr::Name(_)))
        {
            direct_callees.insert(*callee);
        }
    }
    let sink_names: FastHashSet<&str> = b.config.sinks.iter().map(|r| r.name.as_str()).collect();
    for raw in 0..b.ast.expr_count() {
        let eid = ExprId(raw as u32);
        match b.ast.expr(eid) {
            Some(Expr::Lambda { .. }) => return true,
            Some(Expr::Name(sym)) if !direct_callees.contains(&eid) => {
                if is_callable_or_sink_expr(b, eid, *sym, &sink_names) {
                    return true;
                }
            }
            Some(
                Expr::Call { args, .. }
                | Expr::MethodCall { args, .. }
                | Expr::MutMethodCall { args, .. },
            ) => {
                for (pos, arg) in args.iter().enumerate() {
                    if arg.value.is_none()
                        && pun_is_callable_or_sink(
                            b,
                            b.resolved.call_arg_pun_resolution(eid, pos),
                            arg.label,
                            &sink_names,
                        )
                    {
                        return true;
                    }
                }
            }
            Some(Expr::Record(fields)) => {
                for (pos, f) in fields.iter().enumerate() {
                    if f.value.is_none()
                        && pun_is_callable_or_sink(
                            b,
                            b.resolved.record_field_pun_resolution(eid, pos),
                            Some(f.name),
                            &sink_names,
                        )
                    {
                        return true;
                    }
                }
            }
            _ => {}
        }
    }
    false
}

fn is_callable_or_sink_expr(
    b: &TaintBuilder<'_>,
    eid: ExprId,
    sym: SymId,
    sink_names: &FastHashSet<&str>,
) -> bool {
    if b.interner
        .resolve(sym)
        .is_some_and(|n| sink_names.contains(n))
    {
        return true;
    }
    match b.resolved.expr_resolution(eid) {
        Some(zed_resolve::Resolution::Single(d)) => def_is_callable_node(b, *d),
        Some(zed_resolve::Resolution::Overload(set_id)) => b
            .resolved
            .overload_candidates(*set_id)
            .iter()
            .any(|&d| def_is_callable_node(b, d)),
        _ => false,
    }
}

fn pun_is_callable_or_sink(
    b: &TaintBuilder<'_>,
    res: Option<&zed_resolve::Resolution>,
    label: Option<SymId>,
    sink_names: &FastHashSet<&str>,
) -> bool {
    if let Some(lbl) = label
        && b.interner
            .resolve(lbl)
            .is_some_and(|n| sink_names.contains(n))
    {
        return true;
    }
    matches!(res, Some(zed_resolve::Resolution::Single(d)) if def_is_callable_node(b, *d))
}

fn def_is_callable_node(b: &TaintBuilder<'_>, def_id: DefId) -> bool {
    b.node_idx
        .get(&TaintNodeKey::Def(def_id))
        .is_some_and(|&nid| !b.nodes[nid as usize].is_value_bind)
}

/// Computes `pure_data_fns` (callable nodes whose declared return type cannot
/// carry a callable or sink) and `pure_data_params` (parameter `DefId`s whose
/// declared AST type cannot carry a callable or sink).
///
/// Strictly fail-closed: unannotated parameters/returns, type variables, arrows,
/// generic structs, imported/unknown types, and shadowed type names are always
/// treated as potentially callable-bearing.
pub(super) fn populate_pure_data_flow_skips(b: &mut TaintBuilder<'_>) {
    let pure_types = compute_pure_data_type_names(b.ast, b.interner);
    let mut pure_fns = FastHashSet::default();
    let mut pure_params = FastHashSet::default();

    for raw in 0..b.ast.decl_count() {
        let mut did = DeclId(raw as u32);
        while let Some(Decl::Annotated { decl, .. }) = b.ast.decl(did) {
            did = *decl;
        }
        let Some(decl) = b.ast.decl(did) else {
            continue;
        };
        let (params, ret_ty) = match decl {
            Decl::Function { params, ret_ty, .. } | Decl::Method { params, ret_ty, .. } => {
                (params.as_slice(), *ret_ty)
            }
            _ => continue,
        };
        if params.iter().any(|p| p.default.is_some()) {
            continue;
        }
        if let Some(def_id) = b.resolved.decl_def(did)
            && let Some(&nid) = b.node_idx.get(&TaintNodeKey::Def(def_id))
        {
            if let Some(rt) = ret_ty
                && type_is_pure_data(b.ast, b.interner, rt, &pure_types)
            {
                pure_fns.insert(nid);
            }
            for p in params {
                if let Some(pt) = p.ty
                    && type_is_pure_data(b.ast, b.interner, pt, &pure_types)
                    && let Some(&pdef) = b.binder_defs.get(&(p.name, p.span))
                {
                    pure_params.insert(pdef);
                }
            }
        }
    }
    b.flows.pure_data_fns = pure_fns;
    b.flows.pure_data_params = pure_params;
}

fn compute_pure_data_type_names(ast: &AstArena, interner: &Interner) -> FastHashSet<SymId> {
    // Map each uniquely declared local non-generic struct/alias name to its constituent TypeIds.
    let mut counts: FastHashMap<SymId, usize> = FastHashMap::default();
    let mut defs: Vec<(SymId, Vec<TypeId>, bool)> = Vec::new();
    for raw in 0..ast.decl_count() {
        let mut did = DeclId(raw as u32);
        while let Some(Decl::Annotated { decl, .. }) = ast.decl(did) {
            did = *decl;
        }
        match ast.decl(did) {
            Some(Decl::Struct {
                name,
                type_params,
                fields,
                ..
            }) => {
                *counts.entry(*name).or_insert(0) += 1;
                let mut tys = Vec::with_capacity(fields.len());
                let mut all_typed = type_params.is_empty();
                for f in fields {
                    match f {
                        StructField::Typed { ty, .. } => tys.push(*ty),
                        StructField::Import { .. } => all_typed = false,
                    }
                }
                defs.push((*name, tys, all_typed));
            }
            Some(Decl::TypeAlias {
                name,
                type_params,
                ty,
                ..
            }) => {
                *counts.entry(*name).or_insert(0) += 1;
                defs.push((*name, vec![*ty], type_params.is_empty()));
            }
            _ => {}
        }
    }
    let mut pure: FastHashSet<SymId> = FastHashSet::default();
    let mut candidates: Vec<(SymId, Vec<TypeId>)> = Vec::new();
    for (name, tys, non_generic) in defs {
        if non_generic && counts.get(&name) == Some(&1) {
            pure.insert(name);
            candidates.push((name, tys));
        }
    }
    // Greatest-fixpoint shrinking loop: remove any type whose fields/body can carry a callable.
    loop {
        let mut changed = false;
        for (name, tys) in &candidates {
            if !pure.contains(name) {
                continue;
            }
            if !tys
                .iter()
                .all(|&tid| type_is_pure_data(ast, interner, tid, &pure))
            {
                pure.remove(name);
                changed = true;
            }
        }
        if !changed {
            break;
        }
    }
    pure
}

fn is_builtin_pure_data_name(name: &str) -> bool {
    matches!(
        name,
        "int"
            | "bool"
            | "f16"
            | "bf16"
            | "f32"
            | "f64"
            | "rat"
            | "Utf8String"
            | "String"
            | "Bytes"
            | "U8String"
            | "char32"
            | "unit"
            | "i8"
            | "i16"
            | "i32"
            | "i64"
            | "u8"
            | "u16"
            | "u32"
            | "u64"
            | "usize"
            | "isize"
            | "Instant"
            | "Duration"
            | "Timestamp"
            | "Zone"
            | "Range"
            | "IntervalSet"
    )
}

fn is_builtin_pure_container_name(name: &str) -> bool {
    matches!(name, "Map" | "Set" | "Seq" | "Vec" | "Stream" | "ZSet")
}

/// Strictly iterative fail-closed check returning `true` iff `root` is provably
/// incapable of carrying a first-class callable or sink value.
fn type_is_pure_data(
    ast: &AstArena,
    interner: &Interner,
    root: TypeId,
    pure_types: &FastHashSet<SymId>,
) -> bool {
    let mut stack = vec![root];
    while let Some(tid) = stack.pop() {
        let Some(ty) = ast.ty(tid) else {
            return false;
        };
        match ty {
            Type::Atom(_)
            | Type::AnyAtom
            | Type::LitInt { .. }
            | Type::LitRat { .. }
            | Type::LitFloat { .. }
            | Type::LitBool(_)
            | Type::LitString(_) => {}
            Type::Name(path) => {
                let [sym] = path.as_slice() else {
                    return false;
                };
                let ok = pure_types.contains(sym)
                    || interner
                        .resolve(*sym)
                        .is_some_and(is_builtin_pure_data_name);
                if !ok {
                    return false;
                }
            }
            Type::Apply { path, args } => {
                let [sym] = path.as_slice() else {
                    return false;
                };
                if !interner
                    .resolve(*sym)
                    .is_some_and(is_builtin_pure_container_name)
                {
                    return false;
                }
                stack.extend(args.iter().map(|a| a.ty));
            }
            Type::AtomApply { args, .. } => {
                stack.extend(args.iter().map(|a| a.ty));
            }
            Type::Range { base, .. } | Type::Array(base) | Type::Not(base) => {
                stack.push(*base);
            }
            Type::Tuple(xs) | Type::And(xs) | Type::Or(xs) => {
                stack.extend(xs.iter().copied());
            }
            Type::Record(fields) => {
                stack.extend(fields.iter().map(|f| f.ty));
            }
            Type::Diff { base, without }
            | Type::BiMap {
                key: base,
                val: without,
            } => {
                stack.push(*base);
                stack.push(*without);
            }
            Type::Arrow { .. } | Type::Infer | Type::Hole | Type::Error => return false,
        }
    }
    true
}

impl<'a> TaintBuilder<'a> {
    #[expect(
        clippy::too_many_arguments,
        reason = "handles Initial, IndexedDef, and Push statement bindings in one helper"
    )]
    pub(super) fn bind_stmt_non_decl_local(
        &mut self,
        sid: StmtId,
        sp: Span,
        cur_pc: &TaintVal,
        expr_vals: &DenseMap<u32, TaintVal>,
        locals: &mut FastHashMap<DefId, TaintVal>,
        local_by_name: &mut FastHashMap<&'a str, Vec<DefId>>,
        closure_envs: &mut ClosureEnvMap,
        call_chains: &mut CallChainMap,
    ) {
        match self.ast.stmt(sid) {
            Some(Stmt::Initial { target, value, .. }) => {
                let tv = expr_vals.get(value.0).cloned().unwrap_or(TaintVal::CLEAN);
                self.bind_initial_target(
                    target,
                    *value,
                    sp,
                    &tv,
                    locals,
                    local_by_name,
                    closure_envs,
                    call_chains,
                );
            }
            Some(Stmt::IndexedDef {
                name,
                keys,
                value,
                boundaries,
                ..
            }) => {
                let tv = self.eval_indexed_local_val(keys, *value, boundaries, expr_vals);
                let d = self.binder_defs.get(&(*name, sp)).copied();
                self.record_indexed_def_id(
                    d,
                    *value,
                    tv,
                    locals,
                    local_by_name,
                    closure_envs,
                    call_chains,
                );
            }
            Some(Stmt::Push { target, value }) => {
                self.propagate_push_primed(
                    target,
                    *value,
                    cur_pc,
                    expr_vals,
                    locals,
                    local_by_name,
                );
            }
            _ => {}
        }
    }

    #[expect(
        clippy::too_many_arguments,
        reason = "indexed definition binder updates local taint, closure envs, and call chains"
    )]
    pub(super) fn record_indexed_def_id(
        &mut self,
        def_id: Option<DefId>,
        value: ExprId,
        tv: TaintVal,
        locals: &mut FastHashMap<DefId, TaintVal>,
        local_by_name: &mut FastHashMap<&'a str, Vec<DefId>>,
        closure_envs: &mut ClosureEnvMap,
        call_chains: &mut CallChainMap,
    ) {
        if let Some(d) = def_id {
            self.record_local_capture_flow(d, &tv);
            self.insert_local_taint(d, tv, true, locals, local_by_name);
            closure_envs.copy_expr_to_local(&mut self.env_arena, value, d);
            call_chains.copy_expr_to_local(value, d);
        }
    }
}
