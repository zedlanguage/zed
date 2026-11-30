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
