//! Calculus-register `as`/`into` elaboration into validated, RC-verified ZIR
//! modules (with real lowered key/value lambda bodies) and directly executable
//! `zed-kernel` reference terms (`R3-02a`).

use std::collections::BTreeMap;

use zed_intern::{Interner, SymId};
use zed_kernel::{
    BuiltinAtoms, EvalConfig, KernelError, MemoryPorts, Prim, TermArena, TermId, Value,
    eval_with_ports,
};
use zed_resolve::{ResolvedUnit, resolve_unit};
use zed_span::{FileId, Span};
use zed_syntax::ast::{AstArena, Decl, DeclId, ExprId, Param};
use zed_syntax::parse_module;
use zed_types::{TypeArena, TypeId, format_type};
use zed_zir::{
    EdgeFact, EmptyLevelPolicy, KeyPath, ModuleRcPlan, NodeId, OriginDescriptor, ParamSpec,
    RegionId, RegionKind, ReindexEmitSpec, RemapMoveKind, ValueId, ValueKeyPath, ZirModule,
    ZirType, plan_module_rc, validate_module, verify_rc_balance,
};

use crate::elab::ElabError;
use crate::elab::lower_as_into_kernel::build_as_into_kernel_term;
use crate::elab::lower_expr::lower_expr_iter;
use crate::elab::lower_expr_step::ZirLowerer;
use crate::elab::lower_remap::lower_cert_to_zir;
use crate::elab::lower_ty::lower_type_to_edge_fact;
use crate::env::TypedUnit;
use crate::group::CheckedAsInto;
use crate::infer_decl::check_unit;
use crate::remap_lit::synthesize_identity_cert;
use crate::standard_prelude_with_collections;

/// Verified ZIR module and runnable `zed-kernel` evaluator elaborated from a
/// checked calculus-register `as`/`into` remap clause.
#[derive(Clone, Debug)]
pub struct ElaboratedAsInto {
    /// Structurally validated, RC-verified RVSDG [`ZirModule`] carrying the `reindex` node.
    pub module: ZirModule,
    /// Verified static Perceus RC plan (`verify_rc_balance == Ok(())`).
    pub rc_plan: ModuleRcPlan,
    /// Executable `zed-kernel` arena implementing the exact `Term::Reindex` (+ optional `Term::Fold`).
    pub kernel: TermArena,
    /// Root kernel term reading `source_sym` and returning the remapped collection.
    pub entry: TermId,
    /// Environment variable bound to the input collection value when evaluating `entry`.
    pub source_sym: SymId,
    /// Structural conservation law move category (`Repack`, `Widen`, `Truncate`).
    pub move_kind: RemapMoveKind,
    /// Propagated canonical level and leaf names (`§6.3`).
    pub level_names: Vec<String>,
}

impl ElaboratedAsInto {
    /// Evaluates the elaborated `as`/`into` remap on concrete kernel collection `source_val`.
    pub fn eval_on(
        &self,
        source_val: Value,
        interner: &mut Interner,
    ) -> Result<Value, KernelError> {
        let mut env = BTreeMap::new();
        env.insert(self.source_sym, source_val);
        let atoms = BuiltinAtoms::from_interner(interner);
        let mut ports = MemoryPorts::new();
        eval_with_ports(
            &self.kernel,
            self.entry,
            &mut env,
            &mut ports,
            atoms,
            EvalConfig::default(),
        )
    }
}

/// Lowers a verified [`CheckedAsInto`] clause into both a validated/RC-balanced
/// [`ZirModule`] with real lowered key/value lambda bodies and an executable
/// `zed-kernel` [`zed_kernel::Term::Reindex`] (+ optional nested `Term::Fold`).
pub fn lower_as_into_to_zir_and_kernel(
    checked: &CheckedAsInto,
    arena: &TypeArena,
    interner: &mut Interner,
) -> Result<ElaboratedAsInto, ElabError> {
    let span = Span::synthetic();
    if !checked.diags.is_empty() {
        return Err(ElabError::UntypecheckedInput {
            error_count: checked.diags.len(),
        });
    }
    let reduced_prim = match &checked.clause.reduced_op {
        Some(op_str) => Some(
            reducer_op_to_prim(op_str).ok_or(ElabError::UnsupportedExpr {
                kind: "unsupported `as`/`into` reduction operator",
                span,
            })?,
        ),
        None => None,
    };

    let (in_key_tys, in_val_ty, input_is_flat_tuple) = peel_input_level_tys(arena, checked);
    let helper_src = format_helper_functions(checked, arena, interner, &in_key_tys, in_val_ty);
    let parsed = parse_module(FileId(0), &helper_src, interner);
    let prelude = standard_prelude_with_collections(interner);
    let resolved = resolve_unit(&parsed.arena, &parsed.top_decls, interner, &prelude);
    let typed = check_unit(
        &parsed.arena,
        &parsed.top_decls,
        &resolved,
        interner,
        Some(&helper_src),
    );
    if typed.has_errors() {
        return Err(ElabError::UntypecheckedInput {
            error_count: typed.diags.len(),
        });
    }

    let fn_name = interner.intern("as_into_remap");
    let module = build_as_into_zir_module(
        &parsed.arena,
        &parsed.top_decls,
        &resolved,
        &typed,
        checked,
        arena,
        interner,
        fn_name,
        span,
    )?;
    validate_module(&module)?;
    let rc_plan = plan_module_rc(&module)?;
    verify_rc_balance(&module, &rc_plan)?;

    let (kernel, entry, source_sym) = build_as_into_kernel_term(
        &parsed.arena,
        &parsed.top_decls,
        &resolved,
        &typed,
        checked,
        reduced_prim,
        input_is_flat_tuple,
        interner,
        span,
    )?;
    Ok(ElaboratedAsInto {
        module,
        rc_plan,
        kernel,
        entry,
        source_sym,
        move_kind: checked.move_kind,
        level_names: checked.level_names.clone(),
    })
}

#[expect(
    clippy::too_many_arguments,
    reason = "ZIR as/into lowering threads helper AST, resolved/typed units, checked clause, arena, interner, fn name, and span"
)]
fn build_as_into_zir_module(
    ast: &AstArena,
    top_decls: &[DeclId],
    resolved: &ResolvedUnit,
    typed: &TypedUnit,
    checked: &CheckedAsInto,
    arena: &TypeArena,
    interner: &Interner,
    fn_name: SymId,
    span: Span,
) -> Result<ZirModule, ElabError> {
    let mut ctx = ZirLowerer::new(ast, resolved, typed, interner);
    let src_fact = lower_type_to_edge_fact(arena, checked.source_ty);
    let res_fact = lower_type_to_edge_fact(arena, checked.result_ty);
    let (fn_rid, fn_params) = ctx.create_region(RegionKind::Function, &[ParamSpec::new(src_fact)]);
    let src_val = fn_params.first().copied().unwrap_or(ValueId(0));
    ctx.cur_region = fn_rid;

    let Some(((kp, kb), (vp, vb))) = extract_helper_decls(ast, top_decls) else {
        return Err(ElabError::UnsupportedExpr {
            kind: "missing or malformed helper functions for `as`/`into` ZIR lowering",
            span,
        });
    };
    let key_fn = lower_helper_lambda(&mut ctx, fn_rid, kp, kb, span)?;
    let val_fn = lower_helper_lambda(&mut ctx, fn_rid, vp, vb, span)?;

    let cert = match &checked.cert {
        Some(c) => lower_cert_to_zir(c),
        None => lower_cert_to_zir(&synthesize_identity_cert()),
    };
    let kp = ValueKeyPath::derived(
        ValueId(0),
        src_val,
        checked.lineage.clone(),
        KeyPath::root(),
        OriginDescriptor::with_span(span),
    );
    let spec = ReindexEmitSpec {
        move_kind: checked.move_kind,
        cert,
        lineage: checked.lineage.clone(),
        empty_level_policy: EmptyLevelPolicy::PreserveEmpty,
        may_collide: checked.may_collide,
        keypath: Some(kp),
    };
    let reindex_res =
        ctx.builder
            .emit_reindex(fn_rid, src_val, key_fn, Some(val_fn), spec, res_fact, span);
    let out_val = ctx.try_zir(reindex_res, (NodeId(0), ValueId(0))).1;
    ctx.set_region_results(fn_rid, &[out_val]);
    ctx.add_function(fn_name, fn_rid, true, span);
    ctx.take_err()?;
    Ok(ctx.finish().0)
}

type HelperFnSig<'a> = (&'a [Param], ExprId);

fn extract_helper_decls<'a>(
    ast: &'a AstArena,
    top_decls: &[DeclId],
) -> Option<(HelperFnSig<'a>, HelperFnSig<'a>)> {
    let &[kd, vd, ..] = top_decls else {
        return None;
    };
    let (
        Some(Decl::Function {
            params: kp,
            body: kb,
            ..
        }),
        Some(Decl::Function {
            params: vp,
            body: vb,
            ..
        }),
    ) = (ast.decl(kd), ast.decl(vd))
    else {
        return None;
    };
    Some(((kp.as_slice(), *kb), (vp.as_slice(), *vb)))
}

fn lower_helper_lambda(
    ctx: &mut ZirLowerer<'_>,
    parent: RegionId,
    params: &[Param],
    body: ExprId,
    span: Span,
) -> Result<ValueId, ElabError> {
    let mut specs = Vec::with_capacity(params.len());
    let mut param_tys = Vec::with_capacity(params.len());
    for p in params {
        let pf = ctx
            .binder_defs
            .get(&(p.name, p.span))
            .map_or_else(EdgeFact::unknown, |&d| ctx.def_fact(d));
        param_tys.push(pf.ty.clone());
        specs.push(ParamSpec::named(p.name, pf));
    }
    let (lam_rid, param_vids) = ctx.create_region(RegionKind::Lambda, &specs);
    let mark = ctx.mark_scope();
    let prev_region = ctx.cur_region;
    ctx.cur_region = lam_rid;
    for (p, &pvid) in params.iter().zip(&param_vids) {
        if let Some(&pdef) = ctx.binder_defs.get(&(p.name, p.span)) {
            ctx.bind_local(pdef, Some(p.name), pvid);
        }
    }
    let res_val = lower_expr_iter(ctx, body)?;
    let res_ty = ctx.expr_fact(body).ty;
    ctx.set_region_results(lam_rid, &[res_val]);
    ctx.cur_region = prev_region;
    ctx.rollback_scope(mark);
    let fn_ty = ZirType::Function {
        params: param_tys,
        results: vec![res_ty],
    };
    let param_count = u32::try_from(params.len()).unwrap_or(u32::MAX);
    Ok(ctx.emit_lambda(
        parent,
        lam_rid,
        param_count,
        1,
        &[],
        EdgeFact::typed(fn_ty),
        span,
    ))
}

fn peel_input_level_tys(arena: &TypeArena, checked: &CheckedAsInto) -> (Vec<TypeId>, TypeId, bool) {
    let mut clone_arena = arena.clone();
    if checked.clause.input_tupled {
        let (levels, leaf) =
            crate::group::peel_morphism_levels(&mut clone_arena, checked.source_ty, 1);
        if let Some(lv) = levels.first()
            && let Some(zed_types::TypeNode::Tuple(items)) = clone_arena.get(lv.permission).cloned()
            && items.len() == checked.clause.key_binders.len()
        {
            return (items.to_vec(), leaf, true);
        }
    }
    let (levels, leaf) = crate::group::peel_morphism_levels(
        &mut clone_arena,
        checked.source_ty,
        checked.clause.key_binders.len(),
    );
    let ks = levels.into_iter().map(|l| l.permission).collect();
    (ks, leaf, false)
}

fn format_helper_functions(
    checked: &CheckedAsInto,
    arena: &TypeArena,
    interner: &Interner,
    in_key_tys: &[TypeId],
    in_val_ty: TypeId,
) -> String {
    let mut params = String::new();
    for (idx, &sym) in checked.clause.key_binders.iter().enumerate() {
        if idx > 0 {
            params.push_str(", ");
        }
        let pname = interner.resolve(sym).unwrap_or("_k");
        let kty = in_key_tys.get(idx).copied().unwrap_or(arena.any);
        let pty = format_type(arena, interner, kty);
        params.push_str(&format!("{pname}: {pty}"));
    }
    let vname = interner.resolve(checked.clause.val_binder).unwrap_or("_v");
    let vty = format_type(arena, interner, in_val_ty);
    if !params.is_empty() {
        params.push_str(", ");
    }
    params.push_str(&format!("{vname}: {vty}"));

    let key_body = if checked.clause.into_keys.len() == 1 {
        checked.clause.into_keys[0].expr_src.clone()
    } else {
        let parts: Vec<&str> = checked
            .clause
            .into_keys
            .iter()
            .map(|l| l.expr_src.as_str())
            .collect();
        format!("({})", parts.join(", "))
    };
    let val_body = &checked.clause.into_val_src;
    format!("__kfn({params}) = {key_body};\n__vfn({params}) = {val_body};\n")
}

fn reducer_op_to_prim(op: &str) -> Option<Prim> {
    match op {
        "+" => Some(Prim::Add),
        "*" => Some(Prim::Mul),
        "++" => Some(Prim::Concat),
        "&&" => Some(Prim::And),
        "||" => Some(Prim::Or),
        _ => None,
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::group::{AsIntoClause, IntoKeyLevel};
    use zed_zir::LineageTransform;

    #[test]
    fn extract_and_build_zir_reject_missing_and_non_function_decls() {
        let mut interner = Interner::new();
        let empty = parse_module(FileId(0), "", &mut interner);
        assert!(extract_helper_decls(&empty.arena, &empty.top_decls).is_none());
        let binds = parse_module(FileId(0), "a = 1;\nb = 2;\n", &mut interner);
        assert!(extract_helper_decls(&binds.arena, &binds.top_decls).is_none());
        let resolved = resolve_unit(
            &empty.arena,
            &empty.top_decls,
            &interner,
            &zed_resolve::PreludeConfig::default(),
        );
        let typed = check_unit(
            &empty.arena,
            &empty.top_decls,
            &resolved,
            &mut interner,
            None,
        );
        let checked = CheckedAsInto {
            clause: AsIntoClause {
                source_src: "m".to_string(),
                key_binders: Vec::new(),
                val_binder: interner.intern("v"),
                into_keys: vec![IntoKeyLevel {
                    label: None,
                    expr_src: "0".to_string(),
                }],
                into_val_src: "v".to_string(),
                reduced_op: None,
                empty_level_policy: EmptyLevelPolicy::PreserveEmpty,
                input_tupled: false,
                output_tupled: false,
            },
            source_ty: typed.arena.int_ty,
            result_ty: typed.arena.int_ty,
            out_key_tys: vec![typed.arena.int_ty],
            out_val_ty: typed.arena.int_ty,
            move_kind: RemapMoveKind::Repack,
            cert: None,
            lineage: LineageTransform::Preserve,
            may_collide: false,
            level_names: Vec::new(),
            diags: Vec::new(),
        };
        assert!(
            format_helper_functions(&checked, &typed.arena, &interner, &[], typed.arena.int_ty)
                .contains("__kfn(v:")
        );
        let fn_name = interner.intern("bad");
        assert!(matches!(
            build_as_into_zir_module(
                &empty.arena,
                &empty.top_decls,
                &resolved,
                &typed,
                &checked,
                &typed.arena,
                &interner,
                fn_name,
                Span::synthetic(),
            ),
            Err(ElabError::UnsupportedExpr { .. })
        ));
    }
}
