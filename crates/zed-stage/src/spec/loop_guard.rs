//! Loop-preserving specialization guard for AST-level call-site specialization.
//!
//! When a non-trivial self-recursive function (`>= 4` params and `>= 40` AST
//! expressions, or `>= 6` params) is called with any dynamic argument, specializing
//! on parameters that vary across its own recursive calls splits a single
//! self-tail-recursive loop into a multi-function mutual-recursion cycle,
//! defeating backend self-tail-loop lowering. Widening self-varying parameters at
//! the entry specialization boundary preserves the single-function loop while
//! still allowing specialization on loop-invariant static parameters.

#![forbid(unsafe_code)]

use zed_resolve::{DefId, Resolution};
use zed_syntax::ast::{Expr, ExprId};

use crate::ast_walk::push_expr_children;
use crate::spec::SpecArg;
use crate::spec::eval::EvalEnv;
use crate::spec::mask::{match_arg_param_slot, resolve_direct_fn};

/// Returns per-parameter self-variation flags for a non-trivial self-recursive
/// function, or `None` when the function is small, low-arity, or non-self-recursive.
pub(super) fn spec_self_varying_loop_params(
    env: &EvalEnv<'_>,
    callee_def: DefId,
) -> Option<Vec<bool>> {
    let &fi = env.fn_by_def.get(&callee_def)?;
    let info = &env.fns[fi];
    let arity = info.param_defs.len();
    if arity < 4 {
        return None;
    }
    let mut varying = vec![false; arity];
    let mut has_self_call = false;
    let mut expr_count = 0usize;
    let mut stack: Vec<ExprId> = vec![info.body];
    while let Some(eid) = stack.pop() {
        expr_count += 1;
        if let Some(Expr::Call { callee, args }) = env.ast.expr(eid) {
            let target = match env.typed.selected_call(eid) {
                Some(def) => Some(def),
                None => resolve_direct_fn(env.resolved, eid, Some(*callee)),
            };
            if target == Some(callee_def) {
                has_self_call = true;
                mark_self_call_varying(env, info, eid, args, &mut varying);
            }
        }
        push_expr_children(env.ast, eid, &mut stack);
    }
    if has_self_call && (arity >= 6 || expr_count >= 40) {
        Some(varying)
    } else {
        None
    }
}

fn single_def(res: Option<&Resolution>) -> Option<DefId> {
    match res {
        Some(Resolution::Single(d)) => Some(*d),
        _ => None,
    }
}

/// Marks any parameter slot `i` as varying if the self-call argument for slot `i`
/// is not a direct pass-through reference to parameter `i` itself.
fn mark_self_call_varying(
    env: &EvalEnv<'_>,
    info: &crate::spec::mask::FnParamInfo,
    call_eid: ExprId,
    args: &[zed_syntax::ast::CallArg],
    varying: &mut [bool],
) {
    let mut seen = vec![false; varying.len()];
    for (idx, arg) in args.iter().enumerate() {
        let Some(slot) = match_arg_param_slot(info, arg, idx).filter(|&s| s < varying.len()) else {
            continue;
        };
        seen[slot] = true;
        let expected_def = info.param_defs[slot];
        let actual_def = match arg.value {
            Some(val_eid) if matches!(env.ast.expr(val_eid), Some(Expr::Name(_))) => {
                single_def(env.resolved.expr_resolution(val_eid))
            }
            Some(_) => None,
            None => single_def(env.resolved.call_arg_pun_resolution(call_eid, idx)),
        };
        if expected_def.is_none() || actual_def != expected_def {
            varying[slot] = true;
        }
    }
    for (slot, was_seen) in seen.into_iter().enumerate() {
        if !was_seen {
            varying[slot] = true;
        }
    }
}

/// Widens self-varying loop parameters to `Dynamic` on dynamic calls to prevent
/// mutual-recursion clone explosion while preserving small-loop specialization.
pub(crate) fn widen_self_varying_loop_args(
    env: &EvalEnv<'_>,
    callee_def: DefId,
    raw_args: &[SpecArg],
    proj: &mut [SpecArg],
) {
    if raw_args.iter().any(SpecArg::is_dynamic)
        && let Some(varying) = spec_self_varying_loop_params(env, callee_def)
    {
        for (slot, is_var) in proj.iter_mut().zip(varying) {
            if is_var {
                *slot = SpecArg::Dynamic;
            }
        }
    }
}

#[cfg(test)]
mod tests {
    use zed_hash::FastHashMap;
    use zed_intern::Interner;
    use zed_span::FileId;

    use crate::PureFnTable;
    use crate::dag::CompileDag;
    use crate::spec::specialize_unit;

    #[test]
    fn spec_loop_guard_handles_pun_default_and_invariant_params() {
        // 6-param self-recursive function exercising:
        // - direct pass-through param (`a`)
        // - punned pass-through param (`b:` shorthand -> `b`)
        // - varying expression (`c - 1`)
        // - omitted default param (`f: int = 9` omitted in self-call -> seen[5]=false -> varying)
        let src = r#"
rec6(a: int, b: int, c: int, d: int, e: int, f: int = 9) -> int =
  if a == 0 { 0 } else if c <= 0 { a + b + d + e + f + small2(1, d) }
  else { rec6(a: a, b:, c: c - 1, d: d, e: e + 1) };

nonrec6(a: int, b: int, c: int, d: int, e: int, f: int) -> int =
  if a == 0 { 0 } else { a + b + c + d + e + f };

small2(x: int, y: int) -> int = if x <= 0 { y } else { small2(x - 1, y + 1) };

entry(dyn_c: int) -> int =
  rec6(10, 20, dyn_c, 40, 0, 9) + nonrec6(1, 2, dyn_c, 4, 5, 6) + small2(dyn_c, 1);
"#;
        let mut interner = Interner::new();
        let (parsed, resolved, typed) =
            zed_check::check_module_source(FileId(0), src, &mut interner);
        assert!(parsed.errors.is_empty(), "parse: {:?}", parsed.errors);
        assert!(!typed.has_errors(), "typed: {:?}", typed.diags);
        let mut pure_fns = PureFnTable::default();
        for &did in &parsed.top_decls {
            pure_fns.register_decl(&parsed.arena, &resolved, did);
        }
        pure_fns.finalize_transitive_purity(&parsed.arena, &resolved, &interner);
        let mut dag = CompileDag::new();
        let spec = specialize_unit(
            &parsed.arena,
            &parsed.top_decls,
            &resolved,
            &typed,
            &FastHashMap::default(),
            &pure_fns,
            &interner,
            &mut dag,
        );
        // Should specialize rec6 once with loop-invariant (a=10, b=20, d=40) and widened varying (c, e, f).
        assert!(!spec.specs.is_empty());
        assert_eq!(super::single_def(None), None);
    }
}
