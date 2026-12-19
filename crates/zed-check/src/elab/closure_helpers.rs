//! Helpers closing remaining `ElabError::UnsupportedExpr` surface gaps in
//! `crates/zed-check/src/elab/`, including `RemapReducerKind::CustomFn`
//! (`>< f` / inline lambda) lowering for calculus-register `as`/`into` clauses.

use zed_intern::{Interner, SymId};
use zed_kernel::{FoldOp, FoldPolicy, Prim, Term, TermArena, TermId};
use zed_num::Int;
use zed_resolve::{ResolvedUnit, resolve_unit};
use zed_span::{FileId, Span};
use zed_syntax::ast::{AstArena, Decl, DeclId, ExprId, Param};
use zed_syntax::parse_module;
use zed_types::{TypeArena, TypeId, format_type};
use zed_zir::{
    ApplyTarget, ConstVal, EdgeFact, FuncId, NodeId, ParamSpec, PrimOp, RegionId, RegionKind,
    ValueId, ZirType,
};

use crate::elab::ElabError;
use crate::elab::lower_as_into_fold::ReducerOp;
use crate::elab::lower_as_into_fold_custom::emit_guarded_custom_folds;
use crate::elab::lower_expr_step::ZirLowerer;
use crate::env::TypedUnit;
use crate::group::CheckedAsInto;
use crate::infer_decl::check_unit;
use crate::standard_prelude_with_collections;

/// Reduction operator classified for a calculus-register `as`/`into` clause.
#[derive(Clone, Debug, PartialEq, Eq)]
pub(crate) enum AsIntoReducer {
    /// Built-in associative monoid operator (`+`, `*`, `++`, `&&`, `||`).
    Monoid(ReducerOp),
    /// User-supplied binary reducer function or inline lambda (`max`, `min`, `(a, b) => ...`).
    CustomFn(String),
}

/// Kernel-side reduction mode for `build_as_into_kernel_term`.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub(crate) enum KernelAsIntoReducer {
    /// Built-in `zed-kernel` primitive monoid operator.
    Prim(Prim),
    /// User-supplied binary reducer lowered as synthetic helper `__rfn`.
    CustomFn,
}

/// Resolved kernel fold dispatch mode after helper symbol lookup.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub(crate) enum KernelFoldMode {
    /// Built-in primitive fold operator.
    Prim(Prim),
    /// Synthetic custom binary reducer helper symbol.
    CustomFn(SymId),
}

impl AsIntoReducer {
    /// Converts to the corresponding kernel-side reduction mode.
    pub(crate) const fn to_kernel(&self) -> KernelAsIntoReducer {
        match self {
            Self::Monoid(op) => KernelAsIntoReducer::Prim(op.to_kernel_prim()),
            Self::CustomFn(_) => KernelAsIntoReducer::CustomFn,
        }
    }
}

/// Classifies an optional `as`/`into` `reduced_op` surface token into either a
/// built-in monoid [`ReducerOp`] or a custom reducer function expression.
pub(crate) fn classify_as_into_reducer(reduced_op: Option<&str>) -> Option<AsIntoReducer> {
    let raw = reduced_op?.trim();
    if let Some(op) = ReducerOp::parse(raw) {
        return Some(AsIntoReducer::Monoid(op));
    }
    Some(AsIntoReducer::CustomFn(raw.to_string()))
}

/// Formats synthetic helper functions `__kfn`, `__vfn`, and optional `__rkfn`.
pub(crate) fn format_helper_functions(
    checked: &CheckedAsInto,
    arena: &TypeArena,
    interner: &Interner,
    in_key_tys: &[TypeId],
    in_val_ty: TypeId,
    reduced: bool,
) -> String {
    let mut params = String::new();
    for (idx, &sym) in checked.clause.key_binders.iter().enumerate() {
        if idx > 0 {
            params.push_str(", ");
        }
        let pname = interner.resolve(sym).unwrap_or("_k");
        let kty = in_key_tys.get(idx).copied().unwrap_or(arena.any);
        params.push_str(&format!("{pname}: {}", format_type(arena, interner, kty)));
    }
    let vname = interner.resolve(checked.clause.val_binder).unwrap_or("_v");
    let vty = format_type(arena, interner, in_val_ty);
    if !params.is_empty() {
        params.push_str(", ");
    }
    params.push_str(&format!("{vname}: {vty}"));
    let key_parts: Vec<&str> = checked
        .clause
        .into_keys
        .iter()
        .map(|l| l.expr_src.as_str())
        .collect();
    let key_body = if key_parts.len() == 1 {
        key_parts[0].to_string()
    } else {
        format!("({})", key_parts.join(", "))
    };
    let val_body = &checked.clause.into_val_src;
    let (out_count, in_count) = (
        checked.clause.into_keys.len(),
        checked.clause.key_binders.len(),
    );
    if reduced && out_count < in_count {
        let mut red_parts: Vec<String> = key_parts.iter().map(|s| (*s).to_string()).collect();
        for &sym in &checked.clause.key_binders[out_count..] {
            red_parts.push(interner.resolve(sym).unwrap_or("_k").to_string());
        }
        return format!(
            "__kfn({params}) = {key_body};\n__vfn({params}) = {val_body};\n__rkfn({params}) = ({});\n",
            red_parts.join(", ")
        );
    }
    format!("__kfn({params}) = {key_body};\n__vfn({params}) = {val_body};\n")
}

/// Formats synthetic 2-argument helper `__rfn` invoking custom reducer `fn_src`
/// at leaf type `out_val_ty`.
pub(crate) fn format_custom_reducer_helper(
    fn_src: &str,
    out_val_ty: TypeId,
    arena: &TypeArena,
    interner: &Interner,
) -> String {
    let ty = format_type(arena, interner, out_val_ty);
    let trimmed = fn_src.trim();
    let is_ident = !trimmed.is_empty()
        && trimmed
            .chars()
            .all(|c| c.is_ascii_alphanumeric() || c == '_');
    if is_ident {
        format!("__rfn(__ra: {ty}, __rb: {ty}) -> {ty} = {trimmed}(__ra, __rb);\n")
    } else {
        format!("__rfn(__ra: {ty}, __rb: {ty}) -> {ty} = ({trimmed})(__ra, __rb);\n")
    }
}

/// Compiles synthetic `as`/`into` helper functions, mapping invalid custom
/// reducers to `ElabError::UnsupportedExpr` while preserving `UntypecheckedInput`
/// for malformed key/value expressions.
pub(crate) fn compile_as_into_helpers(
    base_src: &str,
    reducer: Option<&AsIntoReducer>,
    out_val_ty: TypeId,
    arena: &TypeArena,
    interner: &mut Interner,
    span: Span,
) -> Result<(zed_syntax::ParseOutput, ResolvedUnit, TypedUnit), ElabError> {
    let Some(AsIntoReducer::CustomFn(fn_src)) = reducer else {
        return compile_helper_unit(base_src, interner);
    };
    let mut full_src = base_src.to_string();
    full_src.push_str(&format_custom_reducer_helper(
        fn_src, out_val_ty, arena, interner,
    ));
    match compile_helper_unit(&full_src, interner) {
        Ok(unit) => Ok(unit),
        Err(err) => {
            if compile_helper_unit(base_src, interner).is_ok() {
                Err(ElabError::UnsupportedExpr {
                    kind: "unsupported `as`/`into` reduction operator",
                    span,
                })
            } else {
                Err(err)
            }
        }
    }
}

fn compile_helper_unit(
    helper_src: &str,
    interner: &mut Interner,
) -> Result<(zed_syntax::ParseOutput, ResolvedUnit, TypedUnit), ElabError> {
    let parsed = parse_module(FileId(0), helper_src, interner);
    let prelude = standard_prelude_with_collections(interner);
    let resolved = resolve_unit(&parsed.arena, &parsed.top_decls, interner, &prelude);
    let typed = check_unit(
        &parsed.arena,
        &parsed.top_decls,
        &resolved,
        interner,
        Some(helper_src),
    );
    if typed.has_errors() {
        return Err(ElabError::UntypecheckedInput {
            error_count: typed.diags.len(),
        });
    }
    Ok((parsed, resolved, typed))
}

/// Extracts the synthetic `__rfn` helper declaration `(params, body)` if present.
pub(crate) fn extract_custom_reducer_decl<'a>(
    ast: &'a AstArena,
    top_decls: &[DeclId],
    interner: &Interner,
) -> Option<(&'a [Param], ExprId)> {
    for &did in top_decls {
        if let Some(Decl::Function {
            name, params, body, ..
        }) = ast.decl(did)
            && interner.resolve(*name) == Some("__rfn")
        {
            return Some((params.as_slice(), *body));
        }
    }
    None
}

/// Emits ZIR custom-function reduction folds for an `as`/`into` clause.
#[expect(
    clippy::too_many_arguments,
    reason = "custom fold emission threads lowerer, region, reindexed/reducer values, level key types, counts, leaf/result facts, helper sym, and span"
)]
pub(crate) fn emit_as_into_custom_folds(
    ctx: &mut ZirLowerer<'_>,
    fn_rid: RegionId,
    reindexed: ValueId,
    red_val: ValueId,
    level_key_tys: &[ZirType],
    out_count: usize,
    in_count: usize,
    leaf_fact: &EdgeFact,
    res_fact: &EdgeFact,
    flat_sym: SymId,
    span: Span,
) -> ValueId {
    if out_count < in_count {
        let prev = ctx.cur_region;
        ctx.cur_region = fn_rid;
        let out = emit_guarded_custom_folds(
            ctx,
            ExprId(0),
            reindexed,
            red_val,
            level_key_tys,
            out_count,
            leaf_fact,
            res_fact,
            span,
        );
        ctx.cur_region = prev;
        return out;
    }
    let key_ty = level_key_tys.first().cloned().unwrap_or(ZirType::Unknown);
    let red_fact = ctx
        .builder
        .module()
        .edge_fact(red_val)
        .cloned()
        .unwrap_or_else(EdgeFact::unknown);
    let fid = emit_single_level_custom_fold(ctx, flat_sym, &key_ty, leaf_fact, &red_fact, span);
    ctx.emit_apply(
        fn_rid,
        ApplyTarget::Direct(fid),
        &[reindexed, red_val],
        leaf_fact,
        span,
    )
}

fn emit_single_level_custom_fold(
    ctx: &mut ZirLowerer<'_>,
    fn_sym: SymId,
    key_ty: &ZirType,
    leaf_fact: &EdgeFact,
    red_fact: &EdgeFact,
    span: Span,
) -> FuncId {
    let map_fact = EdgeFact::typed(ZirType::Map(
        Box::new(key_ty.clone()),
        Box::new(leaf_fact.ty.clone()),
    ));
    let arr_fact = EdgeFact::typed(ZirType::Array(Box::new(leaf_fact.ty.clone())));
    let int_fact = EdgeFact::typed(ZirType::Int);
    let bool_fact = EdgeFact::typed(ZirType::Bool);
    let (rid, params) = ctx.create_region(
        RegionKind::Function,
        &[ParamSpec::new(map_fact), ParamSpec::new(red_fact.clone())],
    );
    let vals = ctx.emit_prim(rid, PrimOp::MapValues, &[params[0]], arr_fact, span);
    let len = ctx.emit_prim(rid, PrimOp::ArrayLen, &[vals], int_fact.clone(), span);
    let zero = ctx.emit_const(rid, ConstVal::Int(Int::zero()), int_fact.clone(), span);
    let is_empty = ctx.emit_prim(rid, PrimOp::Eq, &[len, zero], bool_fact.clone(), span);

    let non_empty_rid = build_single_non_empty_branch(
        ctx,
        (vals, len, zero, params[1]),
        (&int_fact, &bool_fact, leaf_fact),
        span,
    );
    let (empty_rid, _) = ctx.create_region(RegionKind::GammaBranch, &[]);
    let empty_sym = ctx.interner.get("empty").unwrap_or(SymId(0));
    let empty_val = ctx.emit_const(
        empty_rid,
        ConstVal::Atom(empty_sym),
        EdgeFact::typed(ZirType::Atom(Some(empty_sym))),
        span,
    );
    ctx.set_region_results(empty_rid, &[empty_val]);
    let out = ctx.emit_gamma(
        rid,
        is_empty,
        &[],
        &[non_empty_rid, empty_rid],
        leaf_fact,
        span,
    );
    ctx.set_region_results(rid, &[out]);
    ctx.add_function(fn_sym, rid, false, span)
}

fn build_single_non_empty_branch(
    ctx: &mut ZirLowerer<'_>,
    base: (ValueId, ValueId, ValueId, ValueId),
    facts: (&EdgeFact, &EdgeFact, &EdgeFact),
    span: Span,
) -> RegionId {
    let ((vals, len, zero, red), (itf, bf, lf)) = (base, facts);
    let (ne, _) = ctx.create_region(RegionKind::GammaBranch, &[]);
    let first = ctx.emit_prim(ne, PrimOp::ArrayGet, &[vals, zero], lf.clone(), span);
    let one = ctx.emit_const(ne, ConstVal::Int(Int::one()), itf.clone(), span);
    let more = ctx.emit_prim(ne, PrimOp::Lt, &[one, len], bf.clone(), span);
    let (s_rid, _) = ctx.create_region(RegionKind::GammaBranch, &[]);
    ctx.set_region_results(s_rid, &[first]);
    let (l_rid, _) = ctx.create_region(RegionKind::GammaBranch, &[]);
    let (t_rid, tp) = ctx.create_region(
        RegionKind::ThetaBody,
        &[ParamSpec::new(itf.clone()), ParamSpec::new(lf.clone())],
    );
    let el = ctx.emit_prim(t_rid, PrimOp::ArrayGet, &[vals, tp[0]], lf.clone(), span);
    let acc = ctx.emit_apply(t_rid, ApplyTarget::Indirect, &[red, tp[1], el], lf, span);
    let ni = ctx.emit_prim(t_rid, PrimOp::Add, &[tp[0], one], itf.clone(), span);
    let go = ctx.emit_prim(t_rid, PrimOp::Lt, &[ni, len], bf.clone(), span);
    ctx.set_region_results(t_rid, &[go, ni, acc]);
    let tres = ctx.builder.emit_theta(
        l_rid,
        t_rid,
        &[one, first],
        &[itf.clone(), lf.clone()],
        span,
    );
    let touts = ctx.try_zir(tres, (NodeId(0), Vec::new())).1;
    ctx.set_region_results(l_rid, &[touts.get(1).copied().unwrap_or(first)]);
    let out = ctx.emit_gamma(ne, more, &[], &[s_rid, l_rid], lf, span);
    ctx.set_region_results(ne, &[out]);
    ne
}

/// Wraps a `zed-kernel` reindex body in nested `Term::Fold` nodes for either a
/// built-in primitive monoid or a custom binary reducer helper symbol.
pub(crate) fn wrap_kernel_as_into_folds(
    ka: &mut TermArena,
    mut body: TermId,
    mode: KernelFoldMode,
    out_count: usize,
    in_count: usize,
    span: Span,
) -> TermId {
    let fold_depths = if out_count < in_count {
        (out_count + 1)..=in_count
    } else {
        1..=1
    };
    for depth in fold_depths.rev() {
        let op = match mode {
            KernelFoldMode::Prim(prim) => FoldOp::Prim(prim),
            KernelFoldMode::CustomFn(red_fn_sym) => FoldOp::Func {
                func: ka.alloc_spanned(Term::Var(red_fn_sym), span),
                consumes_atoms: false,
            },
        };
        body = ka.alloc_spanned(
            Term::Fold {
                source: body,
                op,
                identity: None,
                depth: u32::try_from(depth).unwrap_or(1),
                policy: FoldPolicy::Default,
            },
            span,
        );
    }
    body
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::elab::lower_as_into_to_zir_and_kernel;
    use crate::{TypeEnv, check_as_into_source, infer_nested_morphism};
    use std::collections::BTreeMap;
    use zed_kernel::Value;
    use zed_resolve::PreludeConfig;

    #[test]
    fn custom_fn_as_into_reducers_full_coverage() -> Result<(), Box<dyn std::error::Error>> {
        let mut i = Interner::new();
        let p = parse_module(FileId(0), "", &mut i);
        let r = resolve_unit(&p.arena, &p.top_decls, &i, &PreludeConfig::default());
        let mut e = TypeEnv::new(&r, &mut i);
        let (it, nv) = (e.arena.int_ty, e.arena.never);
        let mt = infer_nested_morphism(&mut e.arena, &[(nv, it), (nv, it)], it, true);
        let ft = infer_nested_morphism(&mut e.arena, &[(nv, it)], it, true);
        let c1 = check_as_into_source(
            FileId(0),
            "m as r -> c -> v into r -> v >< max",
            mt,
            &mut e,
            &mut i,
        )?;
        let z1 = lower_as_into_to_zir_and_kernel(&c1, &e.arena, &mut i)?;
        let row0 = Value::Family(BTreeMap::from([
            (Value::Int(Int::from(1)), Value::Int(Int::from(7))),
            (Value::Int(Int::from(2)), Value::Int(Int::from(19))),
        ]));
        let m = Value::Family(BTreeMap::from([(Value::Int(Int::from(0)), row0)]));
        assert_eq!(
            z1.eval_on(m.clone(), &mut i)?,
            Value::Family(BTreeMap::from([(
                Value::Int(Int::from(0)),
                Value::Int(Int::from(19))
            )]))
        );
        let c2 = check_as_into_source(
            FileId(0),
            "m as r -> c -> v into r -> v >< ((a: int, b: int) -> a + b * 2)",
            mt,
            &mut e,
            &mut i,
        )?;
        assert_eq!(
            lower_as_into_to_zir_and_kernel(&c2, &e.arena, &mut i)?.eval_on(m, &mut i)?,
            Value::Family(BTreeMap::from([(
                Value::Int(Int::from(0)),
                Value::Int(Int::from(45))
            )]))
        );
        let mut c3 =
            check_as_into_source(FileId(0), "m as k -> v into k -> v", ft, &mut e, &mut i)?;
        c3.clause.reduced_op = Some("max".into());
        let z3 = lower_as_into_to_zir_and_kernel(&c3, &e.arena, &mut i)?;
        let fm = BTreeMap::from([
            (Value::Int(Int::from(1)), Value::Int(Int::from(5))),
            (Value::Int(Int::from(2)), Value::Int(Int::from(9))),
        ]);
        assert_eq!(
            z3.eval_on(Value::Family(fm), &mut i)?,
            Value::Int(Int::from(9))
        );
        let mut bad = c1.clone();
        bad.clause.reduced_op = Some("unknown_fn".into());
        assert!(matches!(
            lower_as_into_to_zir_and_kernel(&bad, &e.arena, &mut i),
            Err(ElabError::UnsupportedExpr { .. })
        ));
        let mut bv = c1;
        bv.clause.into_val_src = "1 + true".into();
        assert!(matches!(
            lower_as_into_to_zir_and_kernel(&bv, &e.arena, &mut i),
            Err(ElabError::UntypecheckedInput { .. })
        ));
        Ok(())
    }
}
