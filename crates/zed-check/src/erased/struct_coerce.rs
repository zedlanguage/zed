//! Structural-record width-subtyping coercion checks and `O(1)` isolated local
//! environment swapping for inherited `@erased` struct defaults (`R6-R9-U2`).

#![forbid(unsafe_code)]

use std::mem;

use zed_hash::{FastHashMap, FastHashSet};
use zed_intern::{Interner, SymId};
use zed_span::Span;
use zed_syntax::ast::{Annot, AstArena, CallArg, DeclId, Expr, Param, RecordField, TypeId};

use super::model::{ErasedRefusal, SpecContext};
use super::recv::{RecvKind, infer_receiver_kind};
use super::type_scope::collect_structural_record_fields;
use super::walk::{CallableOrigin, WalkState, sym_str};

/// Refuses coercing/binding/passing a `RecvKind::Struct(d)` value into a
/// structural `Type::Record` whose fields intersect `d`'s `@erased` fields in
/// `SpecContext::Runtime` (`R6-R9-U2`).
pub(super) fn check_struct_to_record_coercion(
    state: &mut WalkState<'_>,
    target_ty: TypeId,
    use_live_scope: bool,
    start_owner: Option<DeclId>,
    value_kind: Option<RecvKind>,
    span: Span,
    ctx: SpecContext,
) {
    if ctx.allows_erased_read() {
        return;
    }
    let Some(RecvKind::Struct(struct_decl)) = value_kind else {
        return;
    };
    if !state.index.erased_struct_decls.contains(&struct_decl) {
        return;
    }
    let mut rec_fields = Vec::new();
    let live = use_live_scope.then_some(&state.type_scope);
    collect_structural_record_fields(
        state.ast,
        state.index,
        live,
        start_owner,
        target_ty,
        &mut rec_fields,
    );
    if rec_fields.is_empty() {
        return;
    }
    let mut emitted: FastHashSet<SymId> = FastHashSet::default();
    let owner_name = sym_str(state.interner, state.index.struct_name(struct_decl)).to_owned();
    for fname in rec_fields {
        if state.index.erased_fields.contains(&(struct_decl, fname)) && emitted.insert(fname) {
            state.refusals.push(ErasedRefusal::RuntimeRead {
                span,
                owner: owner_name.clone(),
                field: sym_str(state.interner, fname).to_owned(),
                is_field: true,
            });
        }
    }
}

pub(super) fn arg_recv_kind(state: &WalkState<'_>, arg: &CallArg) -> Option<RecvKind> {
    if let Some(v) = arg.value {
        infer_receiver_kind(state, v)
    } else if let Some(lbl) = arg.label {
        state.var_structs.get(&lbl).copied().flatten()
    } else {
        None
    }
}

fn any_arg_is_erased_struct(state: &WalkState<'_>, args: &[CallArg]) -> bool {
    args.iter().any(|arg| {
        matches!(
            arg_recv_kind(state, arg),
            Some(RecvKind::Struct(d)) if state.index.erased_struct_decls.contains(&d)
        )
    })
}

/// Checks function, method, and IIFE lambda arguments for runtime structural
/// width-subtyping coercions exposing `@erased` struct fields.
pub(super) fn check_param_arg_coercions(
    state: &mut WalkState<'_>,
    params: &[Param],
    args: &[CallArg],
    use_live_scope: bool,
    positional_only: bool,
    ctx: SpecContext,
) {
    if ctx.allows_erased_read()
        || args.is_empty()
        || params.is_empty()
        || !any_arg_is_erased_struct(state, args)
    {
        return;
    }
    if positional_only {
        for (idx, arg) in args.iter().enumerate() {
            if let Some(p) = params.get(idx)
                && let Some(pty) = p.ty
            {
                let ak = arg_recv_kind(state, arg);
                check_struct_to_record_coercion(
                    state,
                    pty,
                    use_live_scope,
                    None,
                    ak,
                    arg.span,
                    ctx,
                );
            }
        }
        return;
    }
    let named: FastHashSet<SymId> = args.iter().filter_map(|a| a.label).collect();
    let mut pos = 0usize;
    for arg in args {
        let param = if let Some(lbl) = arg.label {
            params.iter().find(|p| p.name == lbl)
        } else {
            while params.get(pos).is_some_and(|p| named.contains(&p.name)) {
                pos += 1;
            }
            let found = params.get(pos);
            pos += 1;
            found
        };
        if let Some(p) = param
            && let Some(pty) = p.ty
        {
            let ak = arg_recv_kind(state, arg);
            check_struct_to_record_coercion(state, pty, use_live_scope, None, ak, arg.span, ctx);
        }
    }
}

/// Checks struct constructor arguments targeting structural `Type::Record` fields.
pub(super) fn check_ctor_arg_coercions(
    state: &mut WalkState<'_>,
    ctor_decl: DeclId,
    args: &[CallArg],
    ctx: SpecContext,
) {
    if ctx.allows_erased_read() || args.is_empty() || !any_arg_is_erased_struct(state, args) {
        return;
    }
    let Some(flat) = state.index.struct_flat_fields.get(&ctor_decl) else {
        return;
    };
    let named: FastHashSet<SymId> = args.iter().filter_map(|a| a.label).collect();
    let mut pos = 0usize;
    for arg in args {
        let field = if let Some(lbl) = arg.label {
            flat.iter().find(|ff| ff.name == lbl)
        } else {
            while flat.get(pos).is_some_and(|ff| named.contains(&ff.name)) {
                pos += 1;
            }
            let found = flat.get(pos);
            pos += 1;
            found
        };
        if let Some(ff) = field
            && !state.index.erased_fields.contains(&(ctor_decl, ff.name))
        {
            let ak = arg_recv_kind(state, arg);
            check_struct_to_record_coercion(
                state,
                ff.ty,
                false,
                Some(ff.owner_decl),
                ak,
                arg.span,
                ctx,
            );
        }
    }
}

/// Checks record-literal fields targeting a struct whose fields have structural
/// `Type::Record` types.
pub(super) fn check_record_field_coercions(
    state: &mut WalkState<'_>,
    target_struct: DeclId,
    fields: &[RecordField],
    ctx: SpecContext,
) {
    if ctx.allows_erased_read() {
        return;
    }
    let Some(flat) = state.index.struct_flat_fields.get(&target_struct) else {
        return;
    };
    for f in fields {
        if state.index.erased_fields.contains(&(target_struct, f.name)) {
            continue;
        }
        let fk = if let Some(v) = f.value {
            infer_receiver_kind(state, v)
        } else {
            state.var_structs.get(&f.name).copied().flatten()
        };
        if let Some(RecvKind::Struct(d)) = fk
            && state.index.erased_struct_decls.contains(&d)
            && let Some(ff) = flat.iter().find(|ff| ff.name == f.name)
        {
            check_struct_to_record_coercion(
                state,
                ff.ty,
                false,
                Some(ff.owner_decl),
                fk,
                f.span,
                ctx,
            );
        }
    }
}

/// Saved local-variable maps swapped out in `O(1)` while auditing an inherited
/// struct default in its declaring capture environment.
pub(super) struct SavedLocalEnv {
    var_structs: FastHashMap<SymId, Option<RecvKind>>,
    scope_undo: Vec<(SymId, Option<Option<RecvKind>>)>,
    scope_marks: Vec<usize>,
    local_erased_items: FastHashSet<SymId>,
    erased_undo: Vec<(SymId, bool)>,
    erased_marks: Vec<usize>,
    local_origins: FastHashMap<SymId, CallableOrigin>,
    origin_undo: Vec<(SymId, Option<CallableOrigin>)>,
    origin_marks: Vec<usize>,
    local_fn_decls: FastHashMap<SymId, Option<DeclId>>,
    fn_decl_undo: Vec<(SymId, Option<Option<DeclId>>)>,
    fn_decl_marks: Vec<usize>,
}

pub(super) fn swap_out_local_env(state: &mut WalkState<'_>) -> SavedLocalEnv {
    state.origin_epoch = state.origin_epoch.wrapping_add(1);
    SavedLocalEnv {
        var_structs: mem::take(&mut state.var_structs),
        scope_undo: mem::take(&mut state.scope_undo),
        scope_marks: mem::take(&mut state.scope_marks),
        local_erased_items: mem::take(&mut state.local_erased_items),
        erased_undo: mem::take(&mut state.erased_undo),
        erased_marks: mem::take(&mut state.erased_marks),
        local_origins: mem::take(&mut state.local_origins),
        origin_undo: mem::take(&mut state.origin_undo),
        origin_marks: mem::take(&mut state.origin_marks),
        local_fn_decls: mem::take(&mut state.local_fn_decls),
        fn_decl_undo: mem::take(&mut state.fn_decl_undo),
        fn_decl_marks: mem::take(&mut state.fn_decl_marks),
    }
}

pub(super) fn restore_local_env(state: &mut WalkState<'_>, saved: SavedLocalEnv) {
    state.var_structs = saved.var_structs;
    state.scope_undo = saved.scope_undo;
    state.scope_marks = saved.scope_marks;
    state.local_erased_items = saved.local_erased_items;
    state.erased_undo = saved.erased_undo;
    state.erased_marks = saved.erased_marks;
    state.local_origins = saved.local_origins;
    state.origin_undo = saved.origin_undo;
    state.origin_marks = saved.origin_marks;
    state.local_fn_decls = saved.local_fn_decls;
    state.fn_decl_undo = saved.fn_decl_undo;
    state.fn_decl_marks = saved.fn_decl_marks;
    state.origin_epoch = state.origin_epoch.wrapping_add(1);
}

pub(super) fn parse_struct_erased_fields(
    ast: &AstArena,
    interner: &Interner,
    struct_name: SymId,
    annots: &[Annot],
    declared_fields: &FastHashSet<SymId>,
    refusals: &mut Vec<ErasedRefusal>,
) -> FastHashSet<SymId> {
    let mut erased_set: FastHashSet<SymId> = FastHashSet::default();
    for annot in annots {
        if sym_str(interner, annot.name) != "erased" {
            continue;
        }
        if annot.args.is_empty() && !annot.has_parens {
            erased_set.extend(declared_fields.iter().copied());
            continue;
        }
        if annot.args.is_empty() {
            refusals.push(ErasedRefusal::InvalidAnnot {
                span: annot.span,
                detail: "`@erased(...)` requires one or more struct field names".to_owned(),
            });
            continue;
        }
        for arg in &annot.args {
            let field_sym = arg.value.and_then(|eid| match ast.expr(eid) {
                Some(Expr::Name(s)) => Some(*s),
                _ => None,
            });
            let Some(fsym) = field_sym else {
                refusals.push(ErasedRefusal::InvalidAnnot {
                    span: arg.span,
                    detail: "`@erased(...)` arguments must be struct field identifiers".to_owned(),
                });
                continue;
            };
            if !declared_fields.contains(&fsym) {
                refusals.push(ErasedRefusal::InvalidAnnot {
                    span: arg.span,
                    detail: format!(
                        "`@erased` references unknown field `{}` on struct `{}`",
                        sym_str(interner, fsym),
                        sym_str(interner, struct_name)
                    ),
                });
                continue;
            }
            erased_set.insert(fsym);
        }
    }
    erased_set
}

/// Declaration-site snapshot of a single captured outer binding used when
/// re-auditing inherited `@erased` struct defaults (`R6-R9-U2`).
#[derive(Clone, Copy)]
pub(super) struct CapturedBinding {
    pub(super) sym: SymId,
    pub(super) recv_kind: Option<RecvKind>,
    pub(super) is_erased: bool,
    pub(super) origin: CallableOrigin,
}

/// Snapshots outer variable origins and binding metadata at `Decl::Struct`
/// registration per canonical `DeclId` so later inner shadowing cannot bypass
/// captured impure/unknown callables (`R6-R9-U2`).
pub(super) fn snapshot_struct_captures(state: &mut WalkState<'_>, struct_decl: DeclId) {
    let Some(flat_fields) = state.index.struct_flat_fields.get(&struct_decl) else {
        return;
    };
    for ff in flat_fields {
        if ff.from_import {
            continue;
        }
        let key = (struct_decl, ff.name);
        let Some(caps) = state.index.struct_default_captured_vars.get(&key) else {
            continue;
        };
        let mut captured = Vec::with_capacity(caps.len());
        let mut combined = CallableOrigin::KnownPure;
        for &sym in caps {
            let sym_orig = state.callable_origin_of_name(sym);
            match sym_orig {
                CallableOrigin::Impure => combined = CallableOrigin::Impure,
                CallableOrigin::UnknownFn if combined != CallableOrigin::Impure => {
                    combined = CallableOrigin::UnknownFn;
                }
                _ => {}
            }
            captured.push(CapturedBinding {
                sym,
                recv_kind: state.var_structs.get(&sym).copied().flatten(),
                is_erased: state.local_erased_items.contains(&sym),
                origin: sym_orig,
            });
        }
        state.struct_default_origins.insert(key, combined);
        state.struct_default_captures.insert(key, captured);
    }
}
