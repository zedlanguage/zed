//! Corpus-driven prelude types (`char32`, `Lines`), prelude function seeding
//! (`char32`, `mix`), return refinement, constant-literal cast narrowing,
//! named-field atom type lowering, and iterative `TupleParam` binding.

#![forbid(unsafe_code)]

use zed_domains::Interval;
use zed_intern::SymId;
use zed_num::{Int, parse_f64_str, parse_int_str};
use zed_resolve::{DefId, Resolution};
use zed_span::Span;
use zed_syntax::ast::{DeclId, Expr, ExprId, Param, Pat, PatId};
use zed_types::{
    Carrier, TypeArena, TypeId, TypeNode, is_subtype, project_record_field, project_tuple_elem,
    without_atoms,
};

use crate::calls::ResolvedCallArg;
use crate::elab::lower_ty::unescape_string_lit;
use crate::env::{FnSig, ParamSig, TypeEnv};
use crate::infer::CheckInputs;

/// Builds the canonical Unicode scalar value domain (`0..=0xD7FF | 0xE000..=0x10FFFF`).
#[must_use]
pub(crate) fn unicode_scalar_type(arena: &mut TypeArena) -> TypeId {
    let low = arena.int_interval(Interval::from_i64(0, 0xD7FF));
    let high = arena.int_interval(Interval::from_i64(0xE000, 0x10_FFFF));
    arena.union([low, high])
}

/// Lowers corpus-driven prelude named types (`char32`, `Lines`).
pub(crate) fn lower_corpus_prelude_type(
    env: &mut TypeEnv,
    name: &str,
    _span: Span,
) -> Option<TypeId> {
    match name {
        "char32" => Some(unicode_scalar_type(&mut env.arena)),
        "Lines" => {
            let str_ty = env.arena.str_ty;
            let arr_str = env.arena.array(str_ty);
            let non_neg = env.arena.int_interval(Interval::at_least(Int::zero()));
            let map_str = env.arena.map(non_neg, str_ty);
            Some(env.arena.union([arr_str, map_str]))
        }
        _ => None,
    }
}

/// Seeds prelude function signatures for `char32` and `mix`.
pub(crate) fn seed_corpus_prelude_func(
    env: &mut TypeEnv,
    def_id: DefId,
    sym: SymId,
    name: &str,
    span: Span,
) -> bool {
    let (param_tys, ret_ty): (Vec<TypeId>, TypeId) = match name {
        "char32" => {
            let arg_ty = env.arena.union([env.arena.int_ty, env.arena.str_ty]);
            let scalar = unicode_scalar_type(&mut env.arena);
            let ret = env.arena.union([scalar, env.remaps.invalid_ty]);
            (vec![arg_ty], ret)
        }
        "mix" => {
            let any = env.arena.any;
            (vec![any, any], any)
        }
        _ => return false,
    };
    let fn_ty = env.arena.func(param_tys.iter().copied(), ret_ty);
    let params: Vec<ParamSig> = param_tys
        .into_iter()
        .map(|ty| ParamSig {
            name: sym,
            ty,
            has_default: false,
            span,
        })
        .collect();
    let _ = env.def_types.insert(def_id, fn_ty);
    env.fn_sigs.insert(
        def_id,
        FnSig {
            def_id,
            name: sym,
            params,
            ret_ty,
            is_method: false,
            is_prelude: true,
            span,
            ret_span: None,
        },
    );
    true
}

/// Refines return types for corpus-driven prelude casts and combinators
/// (`int(Utf8String)`, `f64(num | Utf8String)`, `char32(...)`, `mix(fn, arg)`).
pub(crate) fn refine_corpus_prelude_return(
    env: &mut TypeEnv,
    name: &str,
    args: &[ResolvedCallArg],
) -> Option<TypeId> {
    match (name, args) {
        ("int", [a]) => {
            let non_atom = env.arena.carriers(a.ty).diff(Carrier::Atom.mask());
            if non_atom.contains(Carrier::Utf8String)
                && non_atom.diff(Carrier::Utf8String.mask()).is_empty()
            {
                return Some(env.arena.union([env.arena.int_ty, env.remaps.invalid_ty]));
            }
            None
        }
        ("f64", [a]) => {
            let non_atom = env.arena.carriers(a.ty).diff(Carrier::Atom.mask());
            if non_atom.contains(Carrier::Utf8String) {
                Some(env.arena.union([env.arena.f64_ty, env.remaps.invalid_ty]))
            } else {
                Some(env.arena.f64_ty)
            }
        }
        ("char32", [a]) => {
            let scalar = unicode_scalar_type(&mut env.arena);
            let pure = without_atoms(&mut env.arena, a.ty);
            if pure != env.arena.never && is_subtype(&env.arena, pure, scalar).unwrap_or(false) {
                Some(pure)
            } else {
                Some(env.arena.union([scalar, env.remaps.invalid_ty]))
            }
        }
        ("mix", [f, _]) => {
            let pure = without_atoms(&mut env.arena, f.ty);
            if let Some(TypeNode::Fn { params, ret }) = env.arena.get(pure).cloned()
                && !params.is_empty()
            {
                return Some(env.arena.func(params[1..].iter().copied(), ret));
            }
            None
        }
        _ => None,
    }
}

/// Prunes `#invalid` (and `#notFinite`) from `char32("x")`, `int("42")`, and
/// `f64("2.5")` when the sole argument is a statically valid string literal.
pub(crate) fn prune_const_cast_invalid(
    env: &mut TypeEnv,
    inputs: &CheckInputs<'_>,
    call_id: ExprId,
    ty: TypeId,
) -> TypeId {
    let inv_ty = env.arena.atom(env.remaps.invalid_sym);
    if !is_subtype(&env.arena, inv_ty, ty).unwrap_or(false) {
        return ty;
    }
    let Some(Expr::Call { callee, args }) = inputs.ast.expr(call_id) else {
        return ty;
    };
    if args.len() != 1 || args[0].label.is_some() {
        return ty;
    }
    let Some(arg_expr) = args[0].value else {
        return ty;
    };
    let Some(def_id) = env.selected_calls.get(call_id.0).copied().or_else(|| {
        match inputs.resolved.expr_resolution(*callee) {
            Some(Resolution::Single(d)) => Some(*d),
            _ => None,
        }
    }) else {
        return ty;
    };
    let Some(sig) = env.fn_sigs.get(&def_id) else {
        return ty;
    };
    if !sig.is_prelude {
        return ty;
    }
    let Some(cname) = inputs.interner.resolve(sig.name) else {
        return ty;
    };
    if !matches!(cname, "char32" | "int" | "f64") {
        return ty;
    }
    let Some(raw_sym) = unwrap_string_lit(inputs.ast, arg_expr) else {
        return ty;
    };
    let Some(text) = inputs
        .interner
        .resolve(raw_sym)
        .and_then(unescape_string_lit)
    else {
        return ty;
    };
    match cname {
        "char32" => {
            let mut chars = text.chars();
            match (chars.next(), chars.next()) {
                (Some(ch), None) => env
                    .arena
                    .int_interval(Interval::singleton(Int::from(u64::from(u32::from(ch))))),
                _ => ty,
            }
        }
        "int" => match parse_int_str(&text) {
            Some(n) => env.arena.int_interval(Interval::singleton(n)),
            None => ty,
        },
        "f64" => {
            if parse_f64_str(&text).is_some() {
                env.arena.f64_ty
            } else {
                ty
            }
        }
        _ => ty,
    }
}

fn unwrap_string_lit(ast: &zed_syntax::ast::AstArena, mut eid: ExprId) -> Option<SymId> {
    loop {
        match ast.expr(eid) {
            Some(Expr::String(sym)) => return Some(*sym),
            Some(Expr::Annotated { expr, .. }) => eid = *expr,
            _ => return None,
        }
    }
}

/// Lowers `AstType::AtomApply` while keeping canonical positional payloads and
/// registering any labeled field schema in [`TypeEnv::atom_fields`].
#[must_use]
pub(crate) fn finish_atom_apply_type(
    env: &mut TypeEnv,
    tag: SymId,
    labels: Vec<Option<SymId>>,
    args: Vec<TypeId>,
) -> TypeId {
    env.atom_fields.register_type_fields(tag, &labels);
    let payload = match args.as_slice() {
        [] => env.arena.any,
        [only] => *only,
        _ => env.arena.tuple(args),
    };
    env.arena.atom_payload(tag, payload)
}

/// Binds one lambda parameter, destructuring any attached `TupleParam` pattern.
pub(crate) fn bind_lambda_param(
    env: &mut TypeEnv,
    inputs: &CheckInputs<'_>,
    lambda_id: ExprId,
    param_idx: usize,
    param: &Param,
    pty: TypeId,
) {
    let pidx = u32::try_from(param_idx).unwrap_or(u32::MAX);
    if let Some(pid) = inputs.ast.expr_param_pat(lambda_id, pidx) {
        bind_param_pat(env, inputs, pid, pty);
    } else if let Some(def_id) = env.binder_def(param.name, param.span) {
        env.set_def_type(def_id, pty);
        env.bind_scope_sym(param.name, def_id);
    }
}

/// Binds any destructuring `TupleParam` pattern attached to declaration `decl_id`.
pub(crate) fn bind_decl_param_pat(
    env: &mut TypeEnv,
    inputs: &CheckInputs<'_>,
    decl_id: DeclId,
    param_idx: usize,
    pty: TypeId,
) {
    let pidx = u32::try_from(param_idx).unwrap_or(u32::MAX);
    if let Some(pid) = inputs.ast.decl_param_pat(decl_id, pidx) {
        bind_param_pat(env, inputs, pid, pty);
    }
}

fn bind_param_pat(env: &mut TypeEnv, inputs: &CheckInputs<'_>, root: PatId, root_ty: TypeId) {
    let mut work = vec![(root, root_ty)];
    while let Some((pid, cur_ty)) = work.pop() {
        let Some(pat) = inputs.ast.pat(pid).cloned() else {
            continue;
        };
        let pspan = inputs.ast.pat_span(pid).unwrap_or_else(Span::synthetic);
        match pat {
            Pat::Wild | Pat::Error => {}
            Pat::Name(sym) => {
                let def_id = match inputs.resolved.pat_resolution(pid) {
                    Some(Resolution::Single(d)) => Some(*d),
                    _ => env.binder_def(sym, pspan),
                };
                if let Some(d) = def_id {
                    env.set_def_type(d, cur_ty);
                    env.bind_scope_sym(sym, d);
                }
            }
            Pat::Tuple(items) => {
                for (i, &sub) in items.iter().enumerate().rev() {
                    let ety = project_tuple_elem(&mut env.arena, cur_ty, items.len(), i);
                    work.push((sub, ety));
                }
            }
            Pat::Record(fields) => {
                for f in fields.iter().rev() {
                    let fty = project_record_field(&mut env.arena, cur_ty, f.name);
                    if let Some(sub) = f.pat {
                        work.push((sub, fty));
                    } else if let Some(d) = env.binder_def(f.name, f.span) {
                        env.set_def_type(d, fty);
                        env.bind_scope_sym(f.name, d);
                    }
                }
            }
            _ => {}
        }
    }
}

/// Classifies `expr is [not] T` when it reduces exactly to `IsAnyAtom` (`Some(false)`
/// for `x is #_`) or `!IsAnyAtom` (`Some(true)` for `x is T` on `T | #atoms` where
/// `T` contains no atoms and every non-atom inhabitant of `x` is a subtype of `T`).
pub(crate) fn classify_atom_complement_is(
    typed: &crate::TypedUnit,
    ast: &zed_syntax::ast::AstArena,
    eid: ExprId,
) -> Option<bool> {
    let test_ty = typed.is_test_type(eid)?;
    let test_head = crate::rec::peel_mu_head(&typed.arena, test_ty);
    if matches!(typed.arena.get(test_head), Some(TypeNode::AnyAtom)) {
        return Some(false);
    }
    if typed.arena.carriers(test_ty).contains(Carrier::Atom) {
        return None;
    }
    let Some(Expr::Is { expr: target, .. }) = ast.expr(eid) else {
        return None;
    };
    let target_ty = typed.expr_type(*target)?;
    let mut work = vec![target_ty];
    let mut saw_non_atom = false;
    while let Some(tid) = work.pop() {
        let head = crate::rec::peel_mu_head(&typed.arena, tid);
        match typed.arena.get(head)? {
            TypeNode::Never
            | TypeNode::Atom(_)
            | TypeNode::AtomPayload { .. }
            | TypeNode::AnyAtom => {}
            TypeNode::Union(arms) => work.extend(arms.iter().copied()),
            _ => {
                if is_subtype(&typed.arena, head, test_ty) != Ok(true) {
                    return None;
                }
                saw_non_atom = true;
            }
        }
    }
    saw_non_atom.then_some(true)
}

#[cfg(test)]
mod tests {
    use zed_intern::Interner;
    use zed_resolve::resolve_unit;
    use zed_span::FileId;
    use zed_syntax::{SyntaxMode, parse_module_with_mode};

    use crate::{check_unit, standard_prelude_with_collections};

    #[test]
    fn char32_lines_string_casts_and_tuple_params_check_cleanly() {
        let src = r#"
show_lines(ls: Lines) -> Lines = ls.map(l -> l);

use_all(s: Utf8String, n: int) -> (int, f64, int) {
  c1 = char32("%");
  c2 = char32(n) else #invalid -> 0;
  i1 = int("42");
  i2 = int(s) else #invalid -> 0;
  f1 = f64("3.5");
  f2 = f64(s) else #invalid -> 0.0;
  f3 = f64(n);
  xs = [1, 2, 3];
  sum_v, best_v = xs.foldl((0, 0), ((acc, best), x) -> (acc + x, max(best, acc + x)));
  (c1 + c2 + i1 + i2 + sum_v + best_v, f1 + f2 + f3, show_lines([s]).orderedValues::len)
}
"#;
        let mut interner = Interner::new();
        let parsed = parse_module_with_mode(FileId(0), src, &mut interner, SyntaxMode::DotAssign);
        assert!(
            parsed.errors.is_empty(),
            "parse errors: {:?}",
            parsed.errors
        );
        let prelude = standard_prelude_with_collections(&mut interner);
        let resolved = resolve_unit(&parsed.arena, &parsed.top_decls, &interner, &prelude);
        assert!(
            resolved.errors.is_empty(),
            "resolve errors: {:?}",
            resolved.errors
        );
        let typed = check_unit(
            &parsed.arena,
            &parsed.top_decls,
            &resolved,
            &mut interner,
            Some(src),
        );
        assert!(
            !typed.has_errors(),
            "unexpected check errors: {:?}",
            typed.diags
        );
    }

    #[test]
    fn defensive_guards_for_prelude_corpus_and_member_res() {
        use super::{
            ResolvedCallArg as Arg, classify_atom_complement_is, prune_const_cast_invalid,
            refine_corpus_prelude_return,
        };
        use crate::infer::CheckInputs;
        use crate::member_res::{
            record_field_projection as rec_fp, record_match_pat_origin as rec_mp,
        };
        use zed_span::Span;
        use zed_syntax::ast::{ExprId, PatId};
        let src = "struct Pt { x: int }\nf(p: Pt) -> int = match p { q -> q.x };\n";
        let mut it = Interner::new();
        let p = parse_module_with_mode(FileId(0), src, &mut it, SyntaxMode::DotAssign);
        assert!(p.errors.is_empty());
        let pre = standard_prelude_with_collections(&mut it);
        let res = resolve_unit(&p.arena, &p.top_decls, &it, &pre);
        let typed = check_unit(&p.arena, &p.top_decls, &res, &mut it, Some(src));
        assert!(classify_atom_complement_is(&typed, &p.arena, ExprId(999)).is_none());
        let x = it.intern("x");
        let mut env = crate::env::TypeEnv::new(&res, &mut it);
        let inp = CheckInputs {
            ast: &p.arena,
            resolved: &res,
            interner: &it,
            source: Some(src),
        };
        let ty = env.arena.int_ty;
        assert_eq!(
            prune_const_cast_invalid(&mut env, &inp, ExprId(999), ty),
            ty
        );
        let arg = Arg {
            label: None,
            ty,
            span: Span::synthetic(),
        };
        assert!(refine_corpus_prelude_return(&mut env, "mix", &[arg, arg]).is_none());
        rec_fp(&mut env, &inp, ExprId(999), x, ty, ty);
        rec_mp(&mut env, &inp, PatId(999), ExprId(999));
        let empty = resolve_unit(&p.arena, &[], &it, &pre);
        let u = CheckInputs {
            ast: &p.arena,
            resolved: &empty,
            interner: &it,
            source: Some(src),
        };
        for raw in 0..p.arena.pat_count() {
            rec_mp(
                &mut env,
                &u,
                PatId(u32::try_from(raw).unwrap_or(u32::MAX)),
                ExprId(0),
            );
        }
        for raw in 0..p.arena.expr_count() {
            rec_fp(
                &mut env,
                &u,
                ExprId(u32::try_from(raw).unwrap_or(u32::MAX)),
                x,
                ty,
                ty,
            );
        }
    }
}
