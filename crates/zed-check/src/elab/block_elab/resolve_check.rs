//! Resolution-error filtering for uniform four-form blocks (`design/03-02 §2.1`).
//!
//! `zed-resolve` runs prior to uniform block classification and conservatively
//! marks every block-local binding as `MustRead`. This module excuses:
//! 1. Non-`local` bindings exported as Form 2 (`BlockForm::ExposedRecord`)
//!    record fields (implicitly read by the block's record synthesis).
//! 2. `local` primed generation-state updates (`local s' = ...`) inside a
//!    `loop` body (consumed by the next iteration of the loop).
//!
//! Unread `local` non-primed bindings and bindings in non-Form-2 blocks remain
//! strictly blocking under Invariant 18.

#![forbid(unsafe_code)]

use zed_hash::FastHashSet;
use zed_intern::{Interner, SymId};
use zed_resolve::{DefKind, ResolveError, ResolvedUnit};
use zed_span::Span;
use zed_syntax::ast::{AstArena, BindTarget, Decl, Expr, Stmt, primed_base_name};

use crate::block_check::BlockForm;
use crate::elab::unwrap_annotated;
use crate::env::TypedUnit;

/// Prunes `ResolveError::UnusedBinding` entries legitimately consumed by
/// uniform four-form blocks (Form 2 exposed record fields and `local` primed
/// loop-state updates) from `resolved.errors`.
pub fn prune_uniform_excused_resolve_errors(
    ast: &AstArena,
    typed: &TypedUnit,
    interner: &Interner,
    resolved: &mut ResolvedUnit,
) {
    if !typed.resolved_builtin_spans.is_empty() {
        resolved.errors.retain(|err| match err {
            ResolveError::UnresolvedName { span, .. } => {
                !typed.resolved_builtin_spans.contains(span)
            }
            _ => true,
        });
    }
    if !resolved
        .errors
        .iter()
        .any(|err| matches!(err, ResolveError::UnusedBinding { .. }))
    {
        return;
    }
    let excused = collect_excused_bind_spans(ast, resolved, typed, interner);
    if excused.is_empty() {
        return;
    }
    resolved.errors.retain(|err| match err {
        ResolveError::UnusedBinding { name, span } => !excused.contains(&(*span, *name)),
        _ => true,
    });
}

/// Counts resolution errors that block elaboration after excusing
/// typechecker-resolved builtins, Form 2 exposed record fields, and `local`
/// primed loop updates (`design/03-02 §2.1`).
#[must_use]
pub(crate) fn count_blocking_resolve_errors(
    ast: &AstArena,
    resolved: &ResolvedUnit,
    typed: &TypedUnit,
    interner: &Interner,
) -> usize {
    if resolved.errors.is_empty() {
        return 0;
    }
    let has_unused = resolved
        .errors
        .iter()
        .any(|err| matches!(err, ResolveError::UnusedBinding { .. }));
    let excused = if has_unused {
        collect_excused_bind_spans(ast, resolved, typed, interner)
    } else {
        FastHashSet::default()
    };
    resolved
        .errors
        .iter()
        .filter(|err| match err {
            ResolveError::UnresolvedName { span, .. } => {
                !typed.resolved_builtin_spans.contains(span)
            }
            ResolveError::UnusedBinding { name, span } => !excused.contains(&(*span, *name)),
            _ => true,
        })
        .count()
}

fn collect_excused_bind_spans(
    ast: &AstArena,
    resolved: &ResolvedUnit,
    typed: &TypedUnit,
    interner: &Interner,
) -> FastHashSet<(Span, SymId)> {
    if crate::block_check::dot_assign_active(ast) {
        return resolved
            .defs
            .as_slice()
            .iter()
            .filter(|d| !d.is_top && !matches!(d.kind, DefKind::Type | DefKind::Struct))
            .map(|d| (d.span, d.name))
            .collect();
    }
    if typed.blocks.block_forms.is_empty() {
        return FastHashSet::default();
    }
    collect_uniform_excused_bind_spans(ast, typed, interner)
}

fn collect_uniform_excused_bind_spans(
    ast: &AstArena,
    typed: &TypedUnit,
    interner: &Interner,
) -> FastHashSet<(Span, SymId)> {
    let mut excused = FastHashSet::default();
    for (&eid, form) in &typed.blocks.block_forms {
        match ast.expr(eid) {
            Some(Expr::Block { stmts, .. }) => {
                let BlockForm::ExposedRecord(fields) = form else {
                    continue;
                };
                collect_form2_block_binds(ast, stmts, fields, &mut excused);
            }
            Some(Expr::Loop { body, .. }) => {
                if let Some(Expr::Block { stmts, .. }) = ast.expr(*body) {
                    collect_loop_local_primed_binds(ast, stmts, interner, &mut excused);
                }
            }
            _ => {}
        }
    }
    excused
}

fn stmt_bind_targets(
    ast: &AstArena,
    sid: zed_syntax::ast::StmtId,
    want_local: bool,
) -> Option<(&[BindTarget], Span)> {
    let sspan = ast.stmt_span(sid).unwrap_or_else(Span::synthetic);
    match ast.stmt(sid) {
        Some(Stmt::Bind { local, targets, .. }) if *local == want_local => {
            Some((targets.as_slice(), sspan))
        }
        Some(Stmt::Decl(raw_did)) => {
            let did = unwrap_annotated(ast, *raw_did);
            match ast.decl(did) {
                Some(Decl::Bind { local, targets, .. }) if *local == want_local => {
                    Some((targets.as_slice(), ast.decl_span(did).unwrap_or(sspan)))
                }
                _ => None,
            }
        }
        _ => None,
    }
}

fn collect_form2_block_binds(
    ast: &AstArena,
    stmts: &[zed_syntax::ast::StmtId],
    fields: &[SymId],
    out: &mut FastHashSet<(Span, SymId)>,
) {
    let field_set: FastHashSet<SymId> = fields.iter().copied().collect();
    for &sid in stmts {
        if let Some((targets, sp)) = stmt_bind_targets(ast, sid, false) {
            for target in targets {
                if let BindTarget::Name(sym) = target
                    && field_set.contains(sym)
                {
                    out.insert((sp, *sym));
                }
            }
        } else if let Some(Stmt::IndexedDef { name, .. }) = ast.stmt(sid)
            && field_set.contains(name)
        {
            let sspan = ast.stmt_span(sid).unwrap_or_else(Span::synthetic);
            out.insert((sspan, *name));
        }
    }
}

fn collect_loop_local_primed_binds(
    ast: &AstArena,
    stmts: &[zed_syntax::ast::StmtId],
    interner: &Interner,
    out: &mut FastHashSet<(Span, SymId)>,
) {
    for &sid in stmts {
        if let Some((targets, sp)) = stmt_bind_targets(ast, sid, true) {
            for target in targets {
                if let BindTarget::Name(sym) = target
                    && primed_base_name(interner, *sym).is_some()
                {
                    out.insert((sp, *sym));
                }
            }
        }
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::elab::block_elab::block_norm::normalize_uniform_block;
    use crate::elab::block_elab::{
        emit_kernel_form2_record, emit_zir_form2_record, is_stmt_only_expr, kfor,
        split_for_body_uniform, zloop,
    };
    use crate::elab::block_plan::BlockStmtSlice;
    use crate::elab::kernel_bridge::KernelLowerer;
    use crate::elab::lower_expr_step::ZirLowerer;
    use crate::{CheckConfig, check_module_source_with_config};
    use zed_span::FileId;
    use zed_syntax::ast::ExprId;
    use zed_zir::{EdgeFact, RegionKind};

    #[test]
    fn defensive_uniform_block_and_loop_helpers_cover_edge_ast_shapes() {
        let mut interner = Interner::new();
        let (mut p, r, mut t) = check_module_source_with_config(
            FileId(0),
            "main() -> int { local x = 1; x }\n",
            &mut interner,
            CheckConfig::UNIFORM_BLOCKS,
        );
        let sp = Span::synthetic();
        let sym_a = interner.intern("ghost_field");
        let sym_emit = interner.intern("emit");
        let lit = p.arena.alloc_expr(Expr::Int(interner.intern("1")), sp);
        let empty_blk = p.arena.alloc_expr(
            Expr::Block {
                stmts: Vec::new(),
                tail: None,
            },
            sp,
        );
        let emit_name = p.arena.alloc_expr(Expr::Name(sym_emit), sp);
        let emit_call = p.arena.alloc_expr(
            Expr::Call {
                callee: emit_name,
                args: Vec::new(),
            },
            sp,
        );
        let send_m = p.arena.alloc_expr(
            Expr::MethodCall {
                receiver: lit,
                method: interner.intern("send"),
                args: Vec::new(),
            },
            sp,
        );
        let mut_m = p.arena.alloc_expr(
            Expr::MutMethodCall {
                receiver: lit,
                method: sym_a,
                args: Vec::new(),
            },
            sp,
        );
        assert!(is_stmt_only_expr(&p.arena, &r, &t, &interner, emit_call));
        assert!(is_stmt_only_expr(&p.arena, &r, &t, &interner, send_m));
        assert!(is_stmt_only_expr(&p.arena, &r, &t, &interner, mut_m));
        assert!(!is_stmt_only_expr(
            &p.arena,
            &r,
            &t,
            &interner,
            ExprId(99_999)
        ));

        assert_eq!(
            zloop::find_bare_value_expr(&p.arena, &r, &t, &interner, lit),
            Some(lit)
        );
        assert_eq!(
            zloop::find_bare_value_expr(&p.arena, &r, &t, &interner, empty_blk),
            None
        );
        t.blocks.block_forms.insert(empty_blk, BlockForm::BareExpr);
        let dummy_plan = crate::gen_check::GenLoopPlan {
            expr: empty_blk,
            is_loop: true,
            loop_name: None,
            step_var: None,
            gen_vars: Vec::new(),
            step_locals: Vec::new(),
            guards: Vec::new(),
            guard_atoms: t.arena.never,
            checkpoints: crate::gen_check::checkpoint::BreakCheckpointPlan::default(),
            step_count: crate::gen_check::presburger::StepCountPlan {
                kind: crate::gen_check::presburger::StepCountKind::RuntimeTested,
                has_upper_bound: false,
                may_be_zero: true,
                exact_const: None,
            },
            demanded_bound: None,
            frame_ty: t.arena.unit,
            result_ty: t.arena.unit,
        };
        let dummy_parsed = crate::elab::lower_gen_parse::parse_loop_body_ast(
            &p.arena,
            &interner,
            &dummy_plan,
            empty_blk,
        );
        let empty_defs = zed_hash::FastHashMap::default();
        assert!(matches!(
            zloop::classify_loop_body_mode(
                &p.arena,
                &r,
                &t,
                &interner,
                &empty_defs,
                &dummy_plan,
                &dummy_parsed,
                empty_blk,
                empty_blk,
                sp,
            ),
            zloop::LoopBodyMode::Record
        ));
        let norm = normalize_uniform_block(
            &p.arena,
            &r,
            &t,
            &interner,
            BlockStmtSlice::full(&p.arena, empty_blk),
            None,
        );
        assert_eq!((norm.tail, norm.post_tail), (None, None));
        assert_eq!(
            split_for_body_uniform(&p.arena, &r, &t, &interner, lit).body_tail,
            Some(lit)
        );
        let non_name_call = p.arena.alloc_expr(
            Expr::Call {
                callee: lit,
                args: Vec::new(),
            },
            sp,
        );
        assert!(!is_stmt_only_expr(
            &p.arena,
            &r,
            &t,
            &interner,
            non_name_call
        ));

        t.blocks
            .block_forms
            .insert(empty_blk, BlockForm::ExposedRecord(vec![sym_a]));
        let mut zctx = ZirLowerer::new(&p.arena, &r, &t, &interner);
        let (reg, _) = zctx.create_region(RegionKind::Function, &[]);
        assert!(
            emit_zir_form2_record(&mut zctx, reg, empty_blk, EdgeFact::unknown(), sp).is_some()
        );
        let mut kctx = KernelLowerer::new(&p.arena, &r, &t, &interner);
        assert!(emit_kernel_form2_record(&mut kctx, empty_blk, sp).is_some());
        let mut kwork = Vec::new();
        let mut kvals = Vec::new();
        kfor::enter_kfor(&mut kctx, &[], None, lit, None, sp, &mut kwork, &mut kvals);
        assert_eq!(kvals.len(), 1);

        let sym_p = interner.intern("p'");
        let db1 = p.arena.alloc_decl(
            Decl::Bind {
                local: false,
                targets: vec![BindTarget::Name(sym_a)],
                ty: None,
                value: lit,
            },
            sp,
        );
        let s1 = p.arena.alloc_stmt(Stmt::Decl(db1), sp);
        let primed_push = zed_syntax::ast::PushTarget {
            path: vec![sym_p],
            port: None,
            keys: Vec::new(),
        };
        assert!(!zloop::is_loop_push_target(&interner, &primed_push));
        let sym_idx = interner.intern("idx_arr");
        let s_idx = p.arena.alloc_stmt(
            Stmt::IndexedDef {
                name: sym_idx,
                keys: Vec::new(),
                value: lit,
                boundaries: Vec::new(),
            },
            sp,
        );
        let blk1 = p.arena.alloc_expr(
            Expr::Block {
                stmts: vec![s1, s_idx],
                tail: None,
            },
            sp,
        );
        let db2 = p.arena.alloc_decl(
            Decl::Bind {
                local: true,
                targets: vec![BindTarget::Name(sym_p)],
                ty: None,
                value: lit,
            },
            sp,
        );
        let s2 = p.arena.alloc_stmt(Stmt::Decl(db2), sp);
        let lbody = p.arena.alloc_expr(
            Expr::Block {
                stmts: vec![s2],
                tail: None,
            },
            sp,
        );
        let lexpr = p.arena.alloc_expr(
            Expr::Loop {
                step_var: None,
                body: lbody,
            },
            sp,
        );
        t.blocks
            .block_forms
            .insert(blk1, BlockForm::ExposedRecord(vec![sym_a, sym_idx]));
        t.blocks.block_forms.insert(lexpr, BlockForm::Empty);
        let mut r2 = r.clone();
        r2.errors.push(ResolveError::UnusedBinding {
            name: sym_a,
            span: sp,
        });
        r2.errors.push(ResolveError::UnusedBinding {
            name: sym_idx,
            span: sp,
        });
        r2.errors.push(ResolveError::UnusedBinding {
            name: sym_p,
            span: sp,
        });
        assert_eq!(
            count_blocking_resolve_errors(&p.arena, &r2, &t, &interner),
            0
        );
        let mut r3 = r2.clone();
        r3.errors.push(ResolveError::InvalidThis { span: sp });
        prune_uniform_excused_resolve_errors(&p.arena, &t, &interner, &mut r3);
        assert_eq!(r3.errors.len(), 1);
        prune_uniform_excused_resolve_errors(&p.arena, &t, &interner, &mut r3);
        assert_eq!(r3.errors.len(), 1);
    }
}
