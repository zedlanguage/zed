//! Static purity and `@cryptosafe` admission checking for `@memoized`
//! declarations (`R5-02b/fact-cache`, `design/05-05 §4.1(4)`, `design/05-07 §5(2)`).
//!
//! Strictly iterative `O(|AST|)` traversal (explicit worklist, zero recursion):
//! - Rejects `@memoized` on any function or method carrying direct or transitive
//!   external reads/writes (`readsExternal || writesExternal`) or `@foreign`
//!   with [`E_MEMOIZED_IMPURE`].
//! - Rejects `@memoized` combined with `@cryptosafe` (cache hit/miss timing
//!   channel) with [`E_MEMOIZED_CRYPTOSAFE`].

#![forbid(unsafe_code)]

use zed_diag::DiagDoc;
use zed_intern::Interner;
use zed_resolve::ResolvedUnit;
use zed_span::Span;
use zed_syntax::ast::{AstArena, Decl, DeclId, Expr, ExprId, Stmt};

use crate::effects::ExternalEffects;
use crate::effects::walk::{push_non_block_children, push_stmt_body_exprs};
use crate::elab::lower_intrinsic::expr_contains_cryptosafe;
use crate::env::TypeEnv;
use crate::intrinsics::decl_has_cryptosafe_annot;

/// Permanent diagnostic code rejecting `@memoized` on impure or external-effect
/// declarations (`design/05-05 §4.1(4)`).
pub const E_MEMOIZED_IMPURE: &str = "E_MEMOIZED_IMPURE";

/// Permanent diagnostic code rejecting `@memoized` on `@cryptosafe` declarations
/// to prevent cache hit/miss timing side channels (`design/05-07 §5(2)`).
pub const E_MEMOIZED_CRYPTOSAFE: &str = "E_MEMOIZED_CRYPTOSAFE";

/// Returns the span of a `@memoized` annotation attached to `decl_id`, if any.
#[must_use]
pub fn decl_has_memoized_annot(
    ast: &AstArena,
    interner: &Interner,
    decl_id: DeclId,
) -> Option<Span> {
    decl_annot_span(ast, interner, decl_id, "memoized")
}

fn decl_annot_span(
    ast: &AstArena,
    interner: &Interner,
    mut decl_id: DeclId,
    target: &str,
) -> Option<Span> {
    while let Some(Decl::Annotated { annots, decl }) = ast.decl(decl_id) {
        if let Some(a) = annots
            .iter()
            .find(|a| interner.resolve(a.name) == Some(target))
        {
            return Some(a.span);
        }
        decl_id = *decl;
    }
    None
}

fn unwrap_decl(ast: &AstArena, mut decl_id: DeclId) -> DeclId {
    while let Some(Decl::Annotated { decl, .. }) = ast.decl(decl_id) {
        decl_id = *decl;
    }
    decl_id
}

/// Validates every `@memoized` declaration (top-level and local) in `top_decls`,
/// emitting [`E_MEMOIZED_IMPURE`] and/or [`E_MEMOIZED_CRYPTOSAFE`] fail-closed.
pub(crate) fn check_memoized_decls(
    env: &mut TypeEnv,
    ast: &AstArena,
    top_decls: &[DeclId],
    resolved: &ResolvedUnit,
    interner: &Interner,
) {
    let mut decl_work: Vec<DeclId> = top_decls.iter().rev().copied().collect();
    let mut expr_work: Vec<ExprId> = Vec::new();
    let mut kids: Vec<ExprId> = Vec::new();
    let mut diags: Vec<DiagDoc> = Vec::new();

    while !decl_work.is_empty() || !expr_work.is_empty() {
        while let Some(raw_id) = decl_work.pop() {
            inspect_decl(
                env,
                ast,
                resolved,
                interner,
                raw_id,
                &mut expr_work,
                &mut diags,
            );
        }
        while let Some(eid) = expr_work.pop() {
            let Some(expr) = ast.expr(eid) else {
                continue;
            };
            if let Expr::Block { stmts, tail } = expr {
                if let Some(t) = tail {
                    expr_work.push(*t);
                }
                for &sid in stmts {
                    if let Some(Stmt::Decl(did)) = ast.stmt(sid) {
                        decl_work.push(*did);
                    } else {
                        kids.clear();
                        push_stmt_body_exprs(ast, sid, &mut kids);
                        expr_work.extend(kids.iter().copied());
                    }
                }
            } else {
                kids.clear();
                push_non_block_children(expr, &mut kids);
                expr_work.extend(kids.iter().copied());
            }
        }
    }
    for d in diags {
        env.diags.push(d);
    }
}

fn inspect_decl(
    env: &TypeEnv,
    ast: &AstArena,
    resolved: &ResolvedUnit,
    interner: &Interner,
    raw_id: DeclId,
    expr_work: &mut Vec<ExprId>,
    diags: &mut Vec<DiagDoc>,
) {
    let inner_id = unwrap_decl(ast, raw_id);
    let body_opt = match ast.decl(inner_id) {
        Some(Decl::Function { body, .. } | Decl::Method { body, .. }) => {
            expr_work.push(*body);
            Some(*body)
        }
        Some(Decl::Bind { value, .. } | Decl::Expr(value) | Decl::IndexedDef { value, .. }) => {
            expr_work.push(*value);
            Some(*value)
        }
        _ => None,
    };

    let Some(memo_span) = decl_has_memoized_annot(ast, interner, raw_id) else {
        return;
    };
    let span = if memo_span.is_synthetic() {
        ast.decl_span(raw_id).unwrap_or_else(Span::synthetic)
    } else {
        memo_span
    };

    let eff = resolved
        .decl_def(inner_id)
        .map_or(ExternalEffects::PURE, |d| env.effects.def_effects(d));
    let is_foreign = decl_annot_span(ast, interner, raw_id, "foreign").is_some();
    if !eff.is_pure() || is_foreign {
        let reason = if is_foreign {
            "declares or wraps an external `@foreign` call"
        } else if eff.reads_external && eff.writes_external {
            "performs external port reads and writes (`readsExternal`, `writesExternal`)"
        } else if eff.writes_external {
            "performs external port writes (`writesExternal`)"
        } else {
            "performs external port reads (`readsExternal`)"
        };
        diags.push(DiagDoc::error(
            E_MEMOIZED_IMPURE,
            span,
            format!("`@memoized` requires a pure function, but this definition {reason}"),
        ));
    }

    let is_crypto = decl_has_cryptosafe_annot(ast, interner, raw_id)
        || body_opt.is_some_and(|b| expr_contains_cryptosafe(ast, interner, b));
    if is_crypto {
        diags.push(DiagDoc::error(
            E_MEMOIZED_CRYPTOSAFE,
            span,
            "`@memoized` cannot be combined with `@cryptosafe` (cache hit/miss timing side channel)",
        ));
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::check_module_source;
    use zed_span::FileId;

    #[test]
    fn memoized_purity_and_cryptosafe_admission_checks() {
        let pure_src = r#"
@memoized
fib(n: int) -> int = if n <= 1 { n } else { fib(n - 1) + fib(n - 2) };
main() -> int = fib(10);
"#;
        let mut i1 = Interner::new();
        let (p1, _, t1) = check_module_source(FileId(1), pure_src, &mut i1);
        assert!(p1.errors.is_empty() && !t1.has_errors(), "{:?}", t1.diags);

        // Impure direct write -> E_MEMOIZED_IMPURE.
        let write_src = r#"
@memoized
bad_write(m: MainArgs, x: int) -> int = {
    m.stdout <- "side-effect";
    x + 1
};
"#;
        let mut i2 = Interner::new();
        let (_, _, t2) = check_module_source(FileId(2), write_src, &mut i2);
        assert!(
            t2.diags
                .as_slice()
                .iter()
                .any(|d| d.code == E_MEMOIZED_IMPURE),
            "expected E_MEMOIZED_IMPURE, got {:?}",
            t2.diags
        );

        // Transitive external read -> E_MEMOIZED_IMPURE.
        let read_src = r#"
read_it(m: MainArgs) -> Utf8String = m.stdin[0] else #outOfBounds -> "";
@memoized
bad_read(m: MainArgs) -> Utf8String = read_it(m);
"#;
        let mut i3 = Interner::new();
        let (_, _, t3) = check_module_source(FileId(3), read_src, &mut i3);
        assert!(
            t3.diags
                .as_slice()
                .iter()
                .any(|d| d.code == E_MEMOIZED_IMPURE),
            "expected transitive E_MEMOIZED_IMPURE, got {:?}",
            t3.diags
        );

        // `@memoized` + `@cryptosafe` -> E_MEMOIZED_CRYPTOSAFE.
        let crypto_src = r#"
@memoized
@cryptosafe
bad_crypto(x: i64) -> i64 = x;
"#;
        let mut i4 = Interner::new();
        let (_, _, t4) = check_module_source(FileId(4), crypto_src, &mut i4);
        assert!(
            t4.diags
                .as_slice()
                .iter()
                .any(|d| d.code == E_MEMOIZED_CRYPTOSAFE),
            "expected E_MEMOIZED_CRYPTOSAFE, got {:?}",
            t4.diags
        );
    }
}
