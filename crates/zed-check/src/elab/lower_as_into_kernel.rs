//! `zed-kernel` reference term lowering for calculus-register `as`/`into`
//! remap clauses (`Term::Reindex` + optional multi-level nested `Term::Fold`).

use zed_domains::{CatalogEntry, WitnessDetail};
use zed_intern::{Interner, SymId};
use zed_kernel::{FoldOp, FoldPolicy, Prim, ReindexWitness, Term, TermArena, TermId, Value};
use zed_num::Int;
use zed_resolve::ResolvedUnit;
use zed_span::Span;
use zed_syntax::ast::{AstArena, DeclId};

use crate::elab::ElabError;
use crate::env::TypedUnit;
use crate::group::CheckedAsInto;

#[expect(
    clippy::too_many_arguments,
    reason = "kernel as/into lowering threads helper AST, resolved/typed units, checked clause, reducer prim, tuple-input flag, interner, and span"
)]
pub(crate) fn build_as_into_kernel_term(
    ast: &AstArena,
    top_decls: &[DeclId],
    resolved: &ResolvedUnit,
    typed: &TypedUnit,
    checked: &CheckedAsInto,
    reduced_prim: Option<Prim>,
    input_is_flat_tuple: bool,
    interner: &mut Interner,
    span: Span,
) -> Result<(TermArena, TermId, SymId), ElabError> {
    let oracle = crate::elab::lower_unit_to_kernel(ast, top_decls, resolved, typed, interner)?;
    let mut ka = oracle.arena;
    let source_sym = interner.intern("__as_into_src");
    let key_fn_sym = find_helper_sym(&oracle.functions, interner, "__kfn")?;
    let val_fn_sym = find_helper_sym(&oracle.functions, interner, "__vfn")?;
    let body = build_reindex_and_fold_body(
        &mut ka,
        checked,
        (reduced_prim, input_is_flat_tuple),
        (source_sym, key_fn_sym, val_fn_sym),
        &oracle.preamble,
        interner,
        span,
    );
    Ok((ka, body, source_sym))
}

fn build_reindex_and_fold_body(
    ka: &mut TermArena,
    checked: &CheckedAsInto,
    mode: (Option<Prim>, bool),
    syms: (SymId, SymId, SymId),
    preamble: &[(SymId, TermId)],
    interner: &mut Interner,
    span: Span,
) -> TermId {
    let (reduced_prim, input_is_flat_tuple) = mode;
    let (source_sym, key_fn_sym, val_fn_sym) = syms;
    let kp_sym = interner.intern("__as_into_kp");
    let val_sym = interner.intern("__as_into_val");
    let in_count = checked.clause.key_binders.len();
    let out_count = checked.clause.into_keys.len();
    let key_get_prim = if input_is_flat_tuple {
        Prim::TupleGet
    } else {
        Prim::PathGet
    };
    let arg_terms = build_param_extractors(ka, kp_sym, val_sym, in_count, key_get_prim, span);
    let raw_key_call = apply_helper(ka, key_fn_sym, arg_terms.clone(), span);
    let emit_flat_tuple_key = checked.clause.output_tupled
        && out_count == in_count
        && out_count >= 2
        && reduced_prim.is_none();
    let new_key = if reduced_prim.is_some() && out_count < in_count {
        build_reduced_keypath(
            ka,
            raw_key_call,
            kp_sym,
            key_get_prim,
            (out_count, in_count),
            interner,
            span,
        )
    } else if out_count <= 1 || emit_flat_tuple_key {
        raw_key_call
    } else {
        tuple_to_keypath(ka, raw_key_call, out_count, interner, span)
    };
    let new_val = apply_helper(ka, val_fn_sym, arg_terms, span);
    let witness = kernel_witness_for(checked, interner);
    let src_var = ka.alloc_spanned(Term::Var(source_sym), span);
    let mut body = ka.alloc_spanned(
        Term::Reindex {
            source: src_var,
            key_var: kp_sym,
            val_var: Some(val_sym),
            new_key,
            new_val: Some(new_val),
            witness,
        },
        span,
    );
    if let Some(prim) = reduced_prim {
        body = wrap_nested_folds(ka, body, prim, out_count, in_count, span);
    }
    for &(sym, val_term) in preamble.iter().rev() {
        body = ka.alloc_spanned(
            Term::Let {
                name: sym,
                value: val_term,
                body,
            },
            span,
        );
    }
    body
}

fn wrap_nested_folds(
    ka: &mut TermArena,
    mut body: TermId,
    prim: Prim,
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
        body = ka.alloc_spanned(
            Term::Fold {
                source: body,
                op: FoldOp::Prim(prim),
                identity: None,
                depth: u32::try_from(depth).unwrap_or(1),
                policy: FoldPolicy::Default,
            },
            span,
        );
    }
    body
}

fn find_helper_sym(
    functions: &[(SymId, zed_resolve::DefId, SymId)],
    interner: &Interner,
    target: &str,
) -> Result<SymId, ElabError> {
    functions
        .iter()
        .find(|&&(surf, _, _)| interner.resolve(surf) == Some(target))
        .map(|&(_, _, synth)| synth)
        .ok_or(ElabError::UnsupportedExpr {
            kind: "missing helper function for `as`/`into` lowering",
            span: Span::synthetic(),
        })
}

fn build_param_extractors(
    ka: &mut TermArena,
    kp_sym: SymId,
    val_sym: SymId,
    in_key_count: usize,
    key_get_prim: Prim,
    span: Span,
) -> Vec<TermId> {
    let mut args = Vec::with_capacity(in_key_count + 1);
    if in_key_count == 1 {
        args.push(ka.alloc_spanned(Term::Var(kp_sym), span));
    } else {
        for idx in 0..in_key_count {
            args.push(alloc_idx_get(ka, key_get_prim, kp_sym, idx, span));
        }
    }
    args.push(ka.alloc_spanned(Term::Var(val_sym), span));
    args
}

fn alloc_idx_get(ka: &mut TermArena, prim: Prim, sym: SymId, idx: usize, span: Span) -> TermId {
    let target = ka.alloc_spanned(Term::Var(sym), span);
    let i_lit = ka.alloc_spanned(Term::Lit(Value::Int(Int::from(idx as i64))), span);
    ka.alloc_spanned(
        Term::Prim {
            prim,
            args: vec![target, i_lit],
        },
        span,
    )
}

fn apply_helper(ka: &mut TermArena, fn_sym: SymId, args: Vec<TermId>, span: Span) -> TermId {
    let callee = ka.alloc_spanned(Term::Var(fn_sym), span);
    ka.alloc_spanned(Term::App { callee, args }, span)
}

fn tuple_to_keypath(
    ka: &mut TermArena,
    tup: TermId,
    count: usize,
    interner: &mut Interner,
    span: Span,
) -> TermId {
    let tmp = interner.intern("__as_into_tup");
    let elems: Vec<TermId> = (0..count)
        .map(|i| alloc_idx_get(ka, Prim::TupleGet, tmp, i, span))
        .collect();
    let kp = ka.alloc_spanned(Term::KeyPath(elems), span);
    ka.alloc_spanned(
        Term::Let {
            name: tmp,
            value: tup,
            body: kp,
        },
        span,
    )
}

fn build_reduced_keypath(
    ka: &mut TermArena,
    out_key: TermId,
    kp_sym: SymId,
    key_get_prim: Prim,
    counts: (usize, usize),
    interner: &mut Interner,
    span: Span,
) -> TermId {
    let (out_count, in_count) = counts;
    let dropped: Vec<TermId> = (out_count..in_count)
        .map(|idx| alloc_idx_get(ka, key_get_prim, kp_sym, idx, span))
        .collect();
    if out_count == 1 {
        let mut parts = Vec::with_capacity(1 + dropped.len());
        parts.push(out_key);
        parts.extend(dropped);
        return ka.alloc_spanned(Term::KeyPath(parts), span);
    }
    let tmp = interner.intern("__as_into_red_tup");
    let mut parts: Vec<TermId> = (0..out_count)
        .map(|i| alloc_idx_get(ka, Prim::TupleGet, tmp, i, span))
        .collect();
    parts.extend(dropped);
    let kp = ka.alloc_spanned(Term::KeyPath(parts), span);
    ka.alloc_spanned(
        Term::Let {
            name: tmp,
            value: out_key,
            body: kp,
        },
        span,
    )
}

fn kernel_witness_for(checked: &CheckedAsInto, interner: &mut Interner) -> ReindexWitness {
    match checked.cert.as_ref() {
        Some(c)
            if matches!(c.witness.detail, WitnessDetail::Identity)
                && checked.clause.key_binders.len() == 1
                && checked.clause.into_keys.len() == 1 =>
        {
            ReindexWitness::Identity
        }
        Some(c) if c.witness.entry == CatalogEntry::WideningResidue => ReindexWitness::Residue,
        Some(c) => ReindexWitness::Catalog(
            interner.intern(crate::witness::catalog_entry_name(c.witness.entry)),
        ),
        None => ReindexWitness::Residue,
    }
}

#[cfg(test)]
mod tests {
    use crate::{
        TypeEnv, check_as_into_source, infer_nested_morphism, lower_as_into_to_zir_and_kernel,
    };
    use zed_intern::Interner;
    use zed_resolve::{PreludeConfig, resolve_unit};
    use zed_span::FileId;
    use zed_syntax::parse_module;

    #[test]
    fn as_into_kernel_tuple_to_keypath_two_level() {
        let mut interner = Interner::new();
        let parsed = parse_module(FileId(0), "", &mut interner);
        let resolved = resolve_unit(
            &parsed.arena,
            &parsed.top_decls,
            &interner,
            &PreludeConfig::default(),
        );
        let mut env = TypeEnv::new(&resolved, &mut interner);
        let int_ty = env.arena.int_ty;
        let never = env.arena.never;
        let mat_ty = infer_nested_morphism(
            &mut env.arena,
            &[(never, int_ty), (never, int_ty)],
            int_ty,
            true,
        );
        let checked = check_as_into_source(
            FileId(0),
            "m as r -> c -> v into (r + 1) -> (c + 2) -> v",
            mat_ty,
            &mut env,
            &mut interner,
        )
        .expect("check_as_into");
        assert!(checked.diags.is_empty(), "{:?}", checked.diags);
        let _ = lower_as_into_to_zir_and_kernel(&checked, &env.arena, &mut interner)
            .expect("lower_as_into");
        let reduced = check_as_into_source(
            FileId(0),
            "m as r -> c -> v into r -> c -> v >< (+)",
            mat_ty,
            &mut env,
            &mut interner,
        )
        .expect("check_reduced");
        assert!(reduced.diags.is_empty());
        let _ =
            lower_as_into_to_zir_and_kernel(&reduced, &env.arena, &mut interner).expect("reduced");
        let tupled = check_as_into_source(
            FileId(0),
            "m as r -> c -> v into (r, c) -> v >< (+)",
            mat_ty,
            &mut env,
            &mut interner,
        )
        .expect("check_tupled");
        assert!(tupled.diags.is_empty());
        let _ =
            lower_as_into_to_zir_and_kernel(&tupled, &env.arena, &mut interner).expect("tupled");
    }
}

#[cfg(test)]
mod d1_cov_wave_b {
    use crate::elab::kernel_bridge::KernelLowerer;
    use crate::elab::lower_expr_pat_bind::bind_pat_value;
    use crate::elab::lower_expr_step::ZirLowerer;
    use crate::elab::lower_gen_branch::deps::TreeDepCache;
    use crate::elab::lower_gen_branch::{
        GenTreeState, TreeMode, enter_tree_node, resume_gen_tree_val,
    };
    use crate::elab::lower_interp::{
        KInterpStep, ZirInterpStep, finish_kernel_string_interp, finish_zir_string_interp,
    };
    use crate::elaborate_module_source;
    use zed_hash::FastHashMap;
    use zed_intern::Interner;
    use zed_span::{FileId, Span};
    use zed_syntax::ast::{Expr, ExprId, Pat, PatId, StringPart};
    use zed_zir::{ConstVal, EdgeFact, RegionKind, ZirType};

    #[test]
    fn d1_wave_b_interp_branch_pat_branches() {
        let mut interner = Interner::new();
        let (mut parsed, resolved, typed, _) =
            elaborate_module_source(FileId(0), "main() -> int = 1;", &mut interner).expect("elab");
        let sp = Span::synthetic();
        let sym_x = interner.intern("x");
        let int_e = parsed.arena.alloc_expr(Expr::Error, sp);
        let ann_e = parsed.arena.alloc_expr(
            Expr::Annotated {
                annots: Vec::new(),
                expr: int_e,
            },
            sp,
        );
        let brk_stmt = parsed.arena.alloc_stmt(zed_syntax::ast::Stmt::Break, sp);
        let blk_e = parsed.arena.alloc_expr(
            Expr::Block {
                stmts: vec![brk_stmt],
                tail: None,
            },
            sp,
        );
        let ann_active = parsed.arena.alloc_expr(
            Expr::Annotated {
                annots: Vec::new(),
                expr: blk_e,
            },
            sp,
        );
        let name_pat = parsed.arena.alloc_pat(Pat::Name(sym_x), sp);

        let mut zctx = ZirLowerer::new(&parsed.arena, &resolved, &typed, &interner);
        let (reg, _) = zctx.create_region(RegionKind::Function, &[]);
        zctx.cur_region = reg;
        let v_str = zctx.emit_const(
            reg,
            ConstVal::Str(String::new()),
            EdgeFact::typed(ZirType::Str),
            sp,
        );

        // lower_interp: empty StringInterp (ZIR + Kernel) + hole without plan
        let mut zvals = Vec::new();
        assert!(
            finish_zir_string_interp(
                &mut zctx,
                ZirInterpStep {
                    eid: int_e,
                    parts: Vec::new(),
                    total_vals: 0,
                    fact: EdgeFact::typed(ZirType::Str),
                    span: sp,
                },
                &mut zvals,
            )
            .is_ok()
        );
        zvals.push(v_str);
        assert!(
            finish_zir_string_interp(
                &mut zctx,
                ZirInterpStep {
                    eid: int_e,
                    parts: vec![StringPart::Hole(int_e)],
                    total_vals: 1,
                    fact: EdgeFact::typed(ZirType::Str),
                    span: sp,
                },
                &mut zvals,
            )
            .is_ok()
        );

        let mut kctx = KernelLowerer::new(&parsed.arena, &resolved, &typed, &interner);
        let mut kvals = Vec::new();
        assert!(
            finish_kernel_string_interp(
                &mut kctx,
                KInterpStep {
                    eid: int_e,
                    parts: Vec::new(),
                    total_terms: 0,
                    span: sp,
                },
                &mut kvals,
            )
            .is_ok()
        );

        // lower_gen_branch + deps: Annotated, missing ExprId, default_vals, empty frames
        let mut brk_levels = FastHashMap::default();
        brk_levels.insert(brk_stmt, 0u32);
        let mode = TreeMode::Break {
            target_level: Some(0),
        };
        let mut deps = TreeDepCache::default();
        let _ = deps.block_plan(
            &parsed.arena,
            &interner,
            &mode,
            &brk_levels,
            ExprId(u32::MAX),
        );
        let _ = deps.block_plan(&parsed.arena, &interner, &mode, &brk_levels, ann_e);
        let _ = deps.block_plan(&parsed.arena, &interner, &mode, &brk_levels, ann_active);
        let _ = deps.block_plan(&parsed.arena, &interner, &mode, &brk_levels, blk_e);
        let _ = deps.is_active(&parsed.arena, &interner, &mode, &brk_levels, ann_active);

        let mut st = GenTreeState::new_break(Some(0), sp);
        let _ = enter_tree_node(&mut zctx, &mut st, ann_e, &brk_levels);
        let _ = resume_gen_tree_val(&mut zctx, &mut st, v_str, &brk_levels);

        // lower_expr_pat_bind: missing PatId & unresolved Pat::Name
        assert!(bind_pat_value(&mut zctx, PatId(u32::MAX), v_str, typed.arena.any, sp).is_ok());
        assert!(bind_pat_value(&mut zctx, name_pat, v_str, typed.arena.any, sp).is_ok());
        let or_missing = parsed
            .arena
            .alloc_pat(Pat::Or(vec![PatId(u32::MAX), PatId(u32::MAX)]), sp);
        let or_empty = parsed.arena.alloc_pat(Pat::Or(Vec::new()), sp);
        let rec_pun = parsed.arena.alloc_pat(
            Pat::Record(vec![zed_syntax::ast::PatField {
                name: sym_x,
                pat: None,
                span: sp,
            }]),
            sp,
        );
        let or_unres = parsed.arena.alloc_pat(Pat::Or(vec![name_pat, rec_pun]), sp);
        let mut zctx2 = ZirLowerer::new(&parsed.arena, &resolved, &typed, &interner);
        let (reg2, _) = zctx2.create_region(RegionKind::Function, &[]);
        zctx2.cur_region = reg2;
        let v2 = zctx2.emit_const(
            reg2,
            ConstVal::Str(String::new()),
            EdgeFact::typed(ZirType::Str),
            sp,
        );
        for pid in [or_missing, or_empty, or_unres] {
            assert!(bind_pat_value(&mut zctx2, pid, v2, typed.arena.any, sp).is_ok());
        }
    }
}
