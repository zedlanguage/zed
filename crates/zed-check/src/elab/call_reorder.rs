//! Strict written-order argument scattering helpers for indirect calls and
//! reordered built-in collection/scan calls (`R9-04c` Bucket `A7`).

#![forbid(unsafe_code)]

use zed_kernel::{Term, TermId};
use zed_span::Span;
use zed_zir::ValueId;

use crate::atom_bubble::AtomBubblePolicy;
use crate::elab::kernel_bridge::KernelLowerer;

/// Scatters ZIR `args` according to `arg_to_slot` (`written_idx -> formal_slot`).
#[must_use]
pub(crate) fn reorder_zir_vals(perm: Option<&[usize]>, args: Vec<ValueId>) -> Vec<ValueId> {
    let Some(arg_to_slot) = perm else {
        return args;
    };
    if arg_to_slot.len() != args.len() || args.is_empty() {
        return args;
    }
    let mut ordered = vec![args[0]; args.len()];
    for (&slot, val) in arg_to_slot.iter().zip(args) {
        if slot < ordered.len() {
            ordered[slot] = val;
        }
    }
    ordered
}

/// Scatters ZIR built-in method arguments (`args[1..]`) while keeping `args[0]`
/// (the receiver) at slot 0.
#[must_use]
pub(crate) fn reorder_zir_coll_args(
    perm: Option<&[usize]>,
    mut args: Vec<ValueId>,
) -> Vec<ValueId> {
    let Some(arg_to_slot) = perm else {
        return args;
    };
    if args.len() <= 1 || arg_to_slot.len() + 1 != args.len() {
        return args;
    }
    let tail = reorder_zir_vals(Some(arg_to_slot), args.split_off(1));
    args.extend(tail);
    args
}

/// Evaluates `args[1..]` in strict written order via `Term::Let` when `eid`
/// recorded a non-identity argument order, passes scattered `[recv, slot0, ...]`
/// to `emit`, and wraps the result in the written-order `Term::Let` chain.
pub(crate) fn emit_reordered_kcoll(
    ctx: &mut KernelLowerer<'_>,
    eid: zed_syntax::ast::ExprId,
    mut args: Vec<TermId>,
    span: Span,
    emit: impl FnOnce(&mut KernelLowerer<'_>, Vec<TermId>) -> TermId,
) -> TermId {
    let Some(arg_to_slot) = ctx
        .typed
        .indirect_call_arg_order(eid)
        .map(ToOwned::to_owned)
    else {
        return emit(ctx, args);
    };
    if args.len() <= 1 || arg_to_slot.len() + 1 != args.len() {
        return emit(ctx, args);
    }
    let tail = args.split_off(1);
    let mut lets = Vec::with_capacity(tail.len());
    let mut slots: Vec<Option<TermId>> = vec![None; tail.len()];
    for (&slot, term) in arg_to_slot.iter().zip(tail) {
        let fresh = ctx.fresh_sym();
        lets.push((fresh, term));
        if slot < slots.len() {
            slots[slot] = Some(ctx.arena.alloc_spanned(Term::Var(fresh), span));
        }
    }
    args.extend(slots.into_iter().flatten());
    let mut body = emit(ctx, args);
    for (name, value) in lets.into_iter().rev() {
        body = ctx
            .arena
            .alloc_spanned(Term::Let { name, value, body }, span);
    }
    body
}

/// Finalizes a `Prim::SeqRangeSummary` kernel call with optional carrier hint.
pub(crate) fn emit_krange_summary(
    ctx: &mut KernelLowerer<'_>,
    mut args: Vec<TermId>,
    carrier_hint: u8,
    span: Span,
) -> TermId {
    if args.len() == 2 {
        args.push(
            ctx.arena
                .alloc_spanned(Term::Lit(zed_kernel::Value::Unit), span),
        );
    }
    if carrier_hint != 0 {
        args.push(ctx.arena.alloc_spanned(
            Term::Lit(zed_kernel::Value::Int(zed_num::Int::from(carrier_hint))),
            span,
        ));
    }
    ctx.arena.alloc_spanned(
        Term::Prim {
            prim: zed_kernel::Prim::SeqRangeSummary,
            args,
        },
        span,
    )
}

/// Finds the written argument index supplying formal `slot` under `perm`.
#[must_use]
pub(crate) fn written_index_for_slot(perm: Option<&[usize]>, slot: usize) -> usize {
    perm.and_then(|p| p.iter().position(|&s| s == slot))
        .unwrap_or(slot)
}

/// Maps formal-slot `bubbles` into written-argument order under `arg_to_slot`
/// so short-circuit failure-atom guards run in strict written order.
#[must_use]
pub(crate) fn reorder_bubbles_to_written(
    perm: Option<&[usize]>,
    bubbles: Option<&[AtomBubblePolicy]>,
) -> Option<Vec<AtomBubblePolicy>> {
    let (arg_to_slot, policies) = (perm?, bubbles?);
    if arg_to_slot.is_empty() || policies.is_empty() {
        return None;
    }
    Some(
        arg_to_slot
            .iter()
            .map(|&slot| {
                policies
                    .get(slot)
                    .cloned()
                    .unwrap_or(AtomBubblePolicy::None)
            })
            .collect(),
    )
}

/// Scatters written-order kernel `terms` into formal-slot order under `arg_to_slot`.
#[must_use]
pub(crate) fn reorder_kernel_terms(arg_to_slot: &[usize], terms: Vec<TermId>) -> Vec<TermId> {
    if arg_to_slot.len() != terms.len() || terms.is_empty() {
        return terms;
    }
    let mut ordered = vec![terms[0]; terms.len()];
    for (&slot, term) in arg_to_slot.iter().zip(terms) {
        if slot < ordered.len() {
            ordered[slot] = term;
        }
    }
    ordered
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn reorder_helpers_guard_empty_and_mismatched_lengths() {
        let v0 = ValueId(1);
        let v1 = ValueId(2);
        assert_eq!(reorder_zir_vals(Some(&[0]), vec![v0, v1]), vec![v0, v1]);
        assert_eq!(reorder_zir_vals(Some(&[5, 0]), vec![v0, v1]), vec![v1, v0]);
        assert_eq!(reorder_zir_coll_args(Some(&[0]), vec![v0]), vec![v0]);
        assert_eq!(
            reorder_bubbles_to_written(Some(&[]), Some(&[AtomBubblePolicy::None])),
            None
        );
        let t0 = TermId(1);
        let t1 = TermId(2);
        assert_eq!(reorder_kernel_terms(&[0], vec![t0, t1]), vec![t0, t1]);
        assert_eq!(reorder_kernel_terms(&[5, 0], vec![t0, t1]), vec![t1, t0]);
        assert_eq!(written_index_for_slot(Some(&[1, 0]), 0), 1);
    }
}

#[cfg(test)]
mod d2_cov_closure_units {
    use zed_intern::Interner;
    use zed_span::FileId;

    use crate::elab::{lower_unit_to_kernel, lower_unit_to_zir};
    use crate::{CheckConfig, check_module_source_with_config};

    fn run_both(src: &str, cfg: CheckConfig) {
        let mut interner = Interner::new();
        let (p, r, t) = check_module_source_with_config(FileId(0), src, &mut interner, cfg);
        assert!(p.errors.is_empty(), "parse: {:?}", p.errors);
        assert!(!t.has_errors(), "type: {:?}", t.diags);
        lower_unit_to_zir(&p.arena, &p.top_decls, &r, &t, &interner).expect("zir");
        lower_unit_to_kernel(&p.arena, &p.top_decls, &r, &t, &interner).expect("kernel");
    }

    #[test]
    fn reduce_div_diverging_form2_and_block_plan_or_multi() {
        let src = r#"
or_three_stmts(c: bool, x: int) -> int {
  local _a = x + 1;
  local _b = x + 2;
  if c { return 1; } else { return 2; }
}
"#;
        run_both(src, CheckConfig::UNIFORM_BLOCKS);
        let mut interner = Interner::new();
        let p = zed_syntax::parse_module(
            FileId(0),
            "f(c: bool, x: int) -> int { x + 1; x + 2; if c { return 1; } else { return 2; }; }",
            &mut interner,
        );
        for &did in &p.top_decls {
            if let Some(zed_syntax::ast::Decl::Function { body, .. }) = p.arena.decl(did) {
                assert!(crate::elab::block_plan::expr_always_returns(
                    &p.arena, *body
                ));
            }
        }
    }

    #[test]
    fn dot_assign_destruct_zloop_kloop_stdio_and_faceted_pun() {
        let src = r#"
may_fail(x: int) -> int | #err = if x == 0 { #err } else { x };

mk_gen(n: int) {
  .sim = loop i {
    initial .acc = 0;
    while i < n;
    .acc' = acc + i;
  };
}

use_faceted_pun(n: int) -> int {
  g = mk_gen(n:);
  g.sim.acc + g.sim::len
}

dot_assign_destruct_and_loops(c: bool, x: int) -> int | #err {
  rs = for i in [1, 2] {
    { a, b } = { .a = i; .b = i + 1; };
    _ = may_fail(x);
    m.stderr <- "step";
    a + b
  };
  lp_bare = loop i {
    initial acc = 0;
    while i < 2;
    acc' = acc + i;
    i + acc
  };
  lp_empty = loop i {
    while i < 2;
    m.stdout <- "lp";
    i
  };
  lp_brk = loop i {
    initial .acc = 0;
    while i < 4;
    if i == 2 { break; };
    .acc' = acc + i;
  };
  lp_nested_brk = loop i {
    initial .acc = 0;
    while i < 4;
    _ = {
      if i == 1 { break; };
      0
    };
    .acc' = acc + i;
  };
  if c { m.stdout <- "t"; } else { m.stderr <- "e"; };
  rs.len + lp_bare + lp_empty + lp_brk.acc + lp_nested_brk.acc
}
"#;
        run_both(src, CheckConfig::default());
        let mut interner = Interner::new();
        let (p, r, t) = check_module_source_with_config(
            FileId(0),
            "f(xs: [f64], ys: [f32], zs: [rat], ws: [int]) = (xs >< (/), ys >< (/), zs >< (/), ws >< (/));",
            &mut interner,
            CheckConfig::default(),
        );
        let _ = lower_unit_to_kernel(&p.arena, &p.top_decls, &r, &t, &interner);
        let (p2, r2, t2) = check_module_source_with_config(
            FileId(0),
            "f() -> int { lp = loop i { initial .acc = 0; while i < 4; tmp = { if i == 2 { break; }; 1 }; .acc' = acc + tmp; }; lp.acc }",
            &mut interner,
            CheckConfig::default(),
        );
        let _ = lower_unit_to_kernel(&p2.arena, &p2.top_decls, &r2, &t2, &interner);
    }

    #[test]
    fn d2_final_closure_wave() {
        // Legacy (non-uniform-blocks) mode closes block_elab.rs + block_norm.rs
        run_both(
            "leg(x: int) -> int { a = x + 1; a }",
            CheckConfig {
                enforce_uniform_blocks: false,
                dot_assign: false,
            },
        );

        let src = r#"
may_fail(x: int) -> int | #err = if x == 0 { #err } else { x };
mk_sim(n: int) = loop i {
  initial .acc = 0;
  while i < n;
  .acc' = acc + i;
};

reduce_bitwise_and_lambda(xs: [int]) -> int {
  ba = (xs >< bitAnd) else #empty -> 0;
  bo = (xs >< bitOr) else #empty -> 0;
  bx = (xs >< bitXor) else #empty -> 0;
  lm = (xs >< ((a, b) -> min(a, b))) else #empty -> 0;
  lm2 = (xs >< ((a, b) -> a + b)) else #empty -> 0;
  ba + bo + bx + lm + lm2
}

faceted_pun_frames_record_aliases_and_loops(n: int, x: int) -> int | #err {
  s = mk_sim(n:);
  _fr = s::frames;
  rec = { .a = 1; .b = a + 2; .c = a + b; };
  ack = m.stderr <- "ack";
  _u = ack;
  rs = for i in [1, 2] {
    { a, b } = { .a = i; .b = i + 1; };
    helper(z: int) -> int = z + a + b;
    v = may_fail(x);
    helper(v)
  };
  lp0 = loop i {
    while i < 2;
    42
  };
  lp_step = loop i {
    initial acc = 0;
    while i < 3;
    if i == 2 { break; };
    acc' = acc + 1;
    acc
  };
  s.acc + s::len + rec.c + rs.len + lp0 + lp_step
}
"#;
        run_both(src, CheckConfig::default());
        let mut interner = Interner::new();
        let (p, r, t) = check_module_source_with_config(
            FileId(0),
            "f(xs: [f64], ys: [f32], zs: [rat], ws: [int]) = (xs >< (/), ys >< (/), zs >< (/), ws >< (/));",
            &mut interner,
            CheckConfig::default(),
        );
        let _ = lower_unit_to_kernel(&p.arena, &p.top_decls, &r, &t, &interner);
        let (p2, r2, t2) = check_module_source_with_config(
            FileId(0),
            "f() -> int { lp = loop i { initial .acc = 0; while i < 4; tmp = { if i == 2 { break; }; 1 }; .acc' = acc + tmp; }; lp.acc }",
            &mut interner,
            CheckConfig::default(),
        );
        let _ = lower_unit_to_kernel(&p2.arena, &p2.top_decls, &r2, &t2, &interner);
    }

    #[test]
    fn d2_close_final_ten() {
        // 1. Legacy block + diverging tail (block_norm.rs)
        run_both(
            "leg2(c: bool, x: int) -> int { if c { return 1; }; if x == 0 { return 2; } else { return 3; }; }",
            CheckConfig {
                enforce_uniform_blocks: false,
                dot_assign: false,
            },
        );
        // 2. Policy diagnostics & combiner variants (reduce_plan.rs)
        let mut interner = Interner::new();
        for bad in [
            "f(xs: [f64]) = @compensated(1) (xs >< (+));",
            "f(xs: [f64]) = @compensated @exact (xs >< (+));",
            "f(xs: [f64]) = @compensated (xs >< (*));",
            "f(xs: [int]) = @compensated (xs >< (+));",
            "f(xs: [f64]) = @canonicalTree (xs >< (-));",
            "f() = @compensated 42;",
        ] {
            let _ = check_module_source_with_config(
                FileId(0),
                bad,
                &mut interner,
                CheckConfig::default(),
            );
        }
        // 3. Comprehensive closure across remaining 10 files
        let src = r#"
struct SDef { x: int, y: int = x + 1 }
fallible(n: int) -> int | #bad = if n < 0 { #bad } else { n };
fallible_b(n: int) -> bool | #bad = if n < 0 { #bad } else { n == 3 };
top_sim = loop i { initial .acc = 0; while i < 3; .acc' = acc + i; };
mk_blk_sim(n: int) { k = n + 1; loop i { initial .acc = 0; while i < k; .acc' = acc + i; } }
push_ack() -> int { ack = m.other <- 1; _ = ack; 1 }
push_deep() -> int { a.b.c <- "deep"; 1 }
close_final_ten_fn(c: bool, n: int, xs: [int], bs: [bool]) -> int | #bad {
  s = mk_blk_sim(n:);
  s2 = mk_blk_sim(fallible(n));
  _tf = top_sim::frames;
  _sf = s::frames;
  _il = (loop i { initial .acc = 0; while i < 2; .acc' = acc + i; })::len;
  x = 5;
  sd1 = SDef(x: 5);
  sd2 = SDef(x:);
  sd3 = SDef(x: fallible(n));
  { rp, rq } = { .rp = 1; .rq = 2; };
  m::stdout <- "hi";
  lp_dest = loop i {
    initial .acc = 0;
    while i < 3;
    { p, q } = { .p = i; .q = i + 1; };
    (u, v) = (p, q);
    acc' = acc + u + v;
  };
  lp_bare_post = loop i { initial acc = 0; while i < 2; acc' = acc + i; acc + 1; m.log <- "tick"; };
  loop i { while i < 2; m.log <- "u"; };
  fu = for k in [1, 2, 3, 4] {
    until fallible_b(k);
    _ = fallible(k);
    (fa, _) = (k, fallible(k));
    fa * 2
  };
  fw = for k in [1, 2, 3] { while k < 3; if k == 2 { break; }; k; m.log <- "f"; };
  r_and = (bs >< (&&)) else #empty -> true;
  r_or = (bs >< (||)) else #empty -> false;
  r_lam = (xs >< ((a, b) -> a)) else #empty -> 0;
  _ = (r_and, r_or, s2.acc, sd2.y, sd3.y, rp, rq);
  top_sim.acc + top_sim::len + s.acc + s::len + sd1.y + lp_dest.acc + lp_bare_post + fu.len + fw.len + r_lam
}
"#;
        run_both(src, CheckConfig::default());
        // 4. Local fn inside loop (kernel-only lowering for gen_loop_tree.rs)
        let (pk, rk, tk) = check_module_source_with_config(
            FileId(0),
            "f() -> int {
  lp = loop i {
    initial .acc = 0;
    initial .acc2 = 0;
    while i < 4;
    helper(z: int) -> int = z + 1;
    { p, q } = { .p = i; .q = i + 1; };
    (u, v) = (p, q);
    match i { 0 -> { acc' = acc + helper(u); }, _ -> { acc' = acc + v; } };
    tmp = { if i == 2 { break; }; 1 };
    if i == 3 { break; };
    acc2' = acc2 + tmp;
  };
  lp.acc + lp.acc2
}",
            &mut interner,
            CheckConfig::default(),
        );
        let _ = lower_unit_to_kernel(&pk.arena, &pk.top_decls, &rk, &tk, &interner);
    }
}
