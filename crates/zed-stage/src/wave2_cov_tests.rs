//! Targeted in-crate tests for `pub(crate)` paths in `unit_env_prune`
//! unreachable through public APIs alone.

use zed_hash::FastHashMap;
use zed_intern::Interner;
use zed_resolve::{Namespace, ResolveError};
use zed_span::{FileId, Span};
use zed_syntax::ast::{AstArena, BindTarget, Expr, ExprId, Stmt, StmtId};
use zed_syntax::{BindDestructShape, DotBindMeta, RecDestructField};
use zed_types::TypeNode;

use crate::unit_env_prune::{
    block_stmt_is_nonstatic, build_pruned_ast_for_elab, prune_resolved_builtin_method_errors,
};
use crate::{StageLimits, compile_unit_interleaved};

type TestRes = Result<(), Box<dyn std::error::Error>>;

#[test]
fn unit_env_prune_record_destruct_builtin_coll_fallback_and_dot_meta() -> TestRes {
    let mut interner = Interner::new();
    let s_a = interner.intern("a");

    // 1. block_stmt_is_nonstatic with BindDestructShape::Record (hits L57 closure!)
    let mut arena = AstArena::new();
    let val_e = arena.alloc_expr(Expr::Bool(true), Span::synthetic());
    let sid = arena.alloc_stmt(
        Stmt::Bind {
            local: false,
            targets: vec![BindTarget::Name(s_a)],
            ty: None,
            value: val_e,
        },
        Span::synthetic(),
    );
    let rec_meta = DotBindMeta {
        exposed_targets: vec![false],
        destruct: BindDestructShape::Record {
            whole_exposed: false,
            fields: vec![RecDestructField {
                field: s_a,
                target: BindTarget::Name(s_a),
                exposed: false,
                renamed: false,
                span: Span::synthetic(),
            }],
        },
        ack_target: None,
    };
    arena.set_stmt_dot_meta(sid, rec_meta.clone());
    assert!(block_stmt_is_nonstatic(&arena, sid, false));
    assert!(block_stmt_is_nonstatic(&arena, sid, true));
    let local_sid = arena.alloc_stmt(
        Stmt::Bind {
            local: true,
            targets: vec![BindTarget::Name(s_a)],
            ty: None,
            value: val_e,
        },
        Span::synthetic(),
    );
    assert!(!block_stmt_is_nonstatic(&arena, local_sid, true));

    // 2. prune_resolved_builtin_method_errors fallback (L96, L132, L140, L143-149!)
    //    AND build_pruned_ast_for_elab preserving stmt_dot_meta & decl_dot_meta (L259, L277!)
    let src = r#"
coll_fn() -> int = {
    a = [1, 2];
    b = a.push(3);
    c = b.count;
    d = if true { c } else { 0 };
    d
};
main() -> int = coll_fn();
"#;
    let mut staged =
        compile_unit_interleaved(FileId(0), src, &mut interner, StageLimits::default())?;

    // Fresh TypedUnit from a trivial module (empty `resolved_builtin_spans`) with collection receiver types
    // so `collect_resolved_builtin_spans` (L132, L140, L143-149) executes instead of
    // being pre-cleared by `prune_uniform_excused_resolve_errors`!
    let mut clean_intr = Interner::new();
    let mut clean_typed = compile_unit_interleaved(
        FileId(1),
        "main() -> int = 0;",
        &mut clean_intr,
        StageLimits::default(),
    )?
    .typed;
    let int_ty = clean_typed.arena.intern(TypeNode::Bool);
    let arr_ty = clean_typed.arena.intern(TypeNode::Set(int_ty));

    let mut if_eid = None;
    let mut injected = 0usize;
    for i in 0..staged.parsed.arena.expr_count() {
        let eid = ExprId(i as u32);
        let Some(span) = staged.parsed.arena.expr_span(eid) else {
            continue;
        };
        match staged.parsed.arena.expr(eid) {
            Some(Expr::MethodCall {
                receiver, method, ..
            }) => {
                let _ = clean_typed.expr_types.insert(receiver.0, arr_ty);
                let _ = clean_typed.expr_types.insert(eid.0, arr_ty);
                staged.resolved.errors.push(ResolveError::UnresolvedName {
                    name: *method,
                    namespace: Namespace::Value,
                    span,
                    suggestions: vec![],
                });
                injected += 1;
            }
            Some(Expr::Field {
                receiver, field, ..
            }) => {
                let _ = clean_typed.expr_types.insert(receiver.0, arr_ty);
                let _ = clean_typed.expr_types.insert(eid.0, int_ty);
                staged.resolved.errors.push(ResolveError::UnresolvedName {
                    name: *field,
                    namespace: Namespace::Value,
                    span,
                    suggestions: vec![],
                });
                injected += 1;
            }
            Some(Expr::If { .. }) => {
                if_eid = Some(eid);
            }
            _ => {}
        }
    }
    assert!(injected >= 2);
    prune_resolved_builtin_method_errors(
        &staged.parsed.arena,
        &clean_typed,
        &interner,
        &[],
        &mut staged.resolved,
    );
    assert!(staged.resolved.errors.is_empty());

    // Attach stmt_dot_meta & decl_dot_meta so build_pruned_ast_for_elab hits L259 & L277!
    if staged.parsed.arena.stmt_count() > 0 {
        staged
            .parsed
            .arena
            .set_stmt_dot_meta(StmtId(0), rec_meta.clone());
    }
    if let Some(&first_decl) = staged.parsed.top_decls.first() {
        staged.parsed.arena.set_decl_dot_meta(first_decl, rec_meta);
    }
    let mut pruned_arms = FastHashMap::default();
    if let Some(eid) = if_eid {
        pruned_arms.insert(eid, true);
    }
    let pruned = build_pruned_ast_for_elab(
        &staged.parsed.arena,
        &pruned_arms,
        &staged.known,
        &staged.typed,
    );
    assert!(pruned.is_some());
    Ok(())
}
