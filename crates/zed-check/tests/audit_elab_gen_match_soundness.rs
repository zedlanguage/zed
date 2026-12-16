//! Adversarial soundness regression tests for `zed-check` core ZIR elaboration,
//! `loop`/`for`/`gen` must-assign analysis, and pattern-match interval-set handling.
#![forbid(unsafe_code)]

use zed_check::elab::elaborate_module_source;
use zed_check::{analyze_must_assign, check_module_source};
use zed_intern::Interner;
use zed_kernel::Value;
use zed_num::Int;
use zed_span::FileId;
use zed_syntax::ast::{Decl, Expr};
use zed_syntax::parse_module;
use zed_zir::{ConstVal, NodeKind, PrimOp, validate_module};

type TestRes = Result<(), Box<dyn std::error::Error>>;

fn elab_eval(src: &str) -> Result<(Option<Value>, zed_zir::ZirModule), Box<dyn std::error::Error>> {
    let mut interner = Interner::new();
    let (_, _, _, unit) = elaborate_module_source(FileId(0), src, &mut interner).map_err(|e| {
        let mut i2 = Interner::new();
        let (p, r, u) = check_module_source(FileId(0), src, &mut i2);
        let ds: Vec<_> = u
            .diags
            .as_slice()
            .iter()
            .map(|d| format!("{}: {}", d.code.0, d.headline))
            .collect();
        format!(
            "elaborate failed: {e}\nparse_errs: {:?}\nres_errs: {:?}\ndiags: {ds:?}\nsource:\n{src}",
            p.errors, r.errors
        )
    })?;
    validate_module(&unit.module)
        .map_err(|e| format!("ZIR validation failed: {e}\nsource:\n{src}"))?;
    let val = unit.kernel.eval_entry(&mut interner)?;
    Ok((val, unit.module))
}

fn zir_has_prim(module: &zed_zir::ZirModule, pred: impl Fn(&PrimOp) -> bool) -> bool {
    module.nodes.as_slice().iter().any(|n| match &n.kind {
        NodeKind::Prim(op) => pred(op),
        _ => false,
    })
}

fn zir_has_const_magic(module: &zed_zir::ZirModule, magic: &[u8]) -> bool {
    module.consts.as_slice().iter().any(|c| match c {
        ConstVal::Bytes(b) => b.starts_with(magic),
        _ => false,
    })
}

fn first_loop_body_must_assign(src: &str) -> Result<Vec<String>, Box<dyn std::error::Error>> {
    let mut interner = Interner::new();
    let parsed = parse_module(FileId(0), src, &mut interner);
    assert!(
        parsed.errors.is_empty(),
        "unexpected parse errors: {:?}",
        parsed.errors
    );
    let mut body = None;
    for &did in &parsed.top_decls {
        if let Some(Decl::Function { body: fb, .. }) = parsed.arena.decl(did) {
            if let Some(Expr::Loop { body: lb, .. }) = parsed.arena.expr(*fb) {
                body = Some(*lb);
            } else if let Some(Expr::Field { receiver, .. }) = parsed.arena.expr(*fb)
                && let Some(Expr::Loop { body: lb, .. }) = parsed.arena.expr(*receiver)
            {
                body = Some(*lb);
            }
        }
    }
    let lb = body.ok_or("no loop body found in test source")?;
    let res = analyze_must_assign(&parsed.arena, &interner, lb);
    let mut names: Vec<String> = res
        .definitely_updated
        .iter()
        .filter_map(|&sym| interner.resolve(sym).map(str::to_owned))
        .collect();
    names.sort();
    Ok(names)
}

#[test]
fn must_assign_respects_until_in_inner_for_and_emit_push_updates() -> TestRes {
    // Inner `for` with `until c;` before `x' = i;` may exit early before assigning `x'`,
    // so `x` MUST NOT be reported in `definitely_updated`.
    let until_src = "\
f(c: bool) -> int = loop {
  initial .x = 0;
  for i in [1, 2, 3] {
    until c;
    x' = i;
  };
  if x > 10 { break; };
}.x;
";
    let updated_until = first_loop_body_must_assign(until_src)?;
    assert!(
        !updated_until.iter().any(|s| s == "x"),
        "expected `x` NOT to be definitely_updated when inner `for` has `until c;` before `x' = i;`, got: {updated_until:?}"
    );

    // Negative control: without `until c;`, the statically non-empty `for` definitely updates `x`.
    let no_until_src = "\
f() -> int = loop {
  initial .x = 0;
  for i in [1] {
    x' = x + i;
  };
  if x >= 6 { break; };
}.x;
";
    let updated_no_until = first_loop_body_must_assign(no_until_src)?;
    assert!(
        updated_no_until.iter().any(|s| s == "x"),
        "expected `x` to be definitely_updated in non-empty `for` without `until`, got: {updated_no_until:?}"
    );

    // Conservative soundness: any `until` in an inner `for` sets `may_break_inner`,
    // matching `Stmt::While` behavior.
    let until_after_src = "\
f(c: bool) -> int = loop {
  initial .x = 0;
  for i in [1, 2] {
    x' = i;
    until c;
  };
  break;
}.x;
";
    let updated_after = first_loop_body_must_assign(until_after_src)?;
    assert!(
        !updated_after.iter().any(|s| s == "x"),
        "expected `until` in inner `for` to conservatively clear `definitely_updated`, got: {updated_after:?}"
    );

    // `emit x' <- 1;` inside loop body definitely updates `x`.
    let emit_src = "\
f() -> int = loop {
  initial .x = 0;
  emit x' <- 1;
  break;
}.x;
";
    let updated_emit = first_loop_body_must_assign(emit_src)?;
    assert!(
        updated_emit.iter().any(|s| s == "x"),
        "expected `emit x' <- 1;` to mark `x` as definitely_updated, got: {updated_emit:?}"
    );

    // `x' <- 1;` (Decl::Push) inside loop body definitely updates `x`.
    let push_src = "\
f() -> int = loop {
  initial .x = 0;
  x' <- 1;
  break;
}.x;
";
    let updated_push = first_loop_body_must_assign(push_src)?;
    assert!(
        updated_push.iter().any(|s| s == "x"),
        "expected `x' <- 1;` (Decl::Push) to mark `x` as definitely_updated, got: {updated_push:?}"
    );

    // Type-annotated expression inside loop body unwraps transparently (`Expr::Annotated`).
    let annotated_src = "\
f() -> int = loop {
  initial .x = 0;
  @inline { x' = 1; 0 };
  break;
}.x;
";
    let updated_annotated = first_loop_body_must_assign(annotated_src)?;
    assert!(
        updated_annotated.iter().any(|s| s == "x"),
        "expected `Expr::Annotated` block to preserve definite update of `x`, got: {updated_annotated:?}"
    );
    Ok(())
}

#[test]
fn must_assign_until_guard_preserves_end_to_end_loop_semantics() -> TestRes {
    // End-to-end elaboration + kernel evaluation of a loop with carry-forward and `until`.
    let src = "\
f(c: bool) -> int = loop {
  initial .x = 7;
  if !c {
    x' = x + 1;
  };
  until true;
}.x;
main() -> int = f(true) * 100 + f(false);
";
    let (val, _) = elab_eval(src)?;
    assert_eq!(val, Some(Value::Int(Int::from(708))));
    Ok(())
}

#[test]
fn boxed_union_interval_sets_and_is_predicates_evaluate_safely() -> TestRes {
    // Boxed union Pat::Or interval sets safely return false on non-int values in ZIR + Kernel.
    let or_pat_src = "\
f_str(x: int | Utf8String) -> int = match x {
  ((0..=5) | (10..=20)) -> 1,
  _ -> 0,
};
f_err(x: int | #err) -> int = match x {
  ((0..=5) | (10..=20)) -> 1,
  #err -> 2,
  _ -> 0,
};
main() -> int = f_str(\"hello\") * 1000 + f_str(15) * 100 + f_err(#err) * 10 + f_err(3);
";
    let (val, module) = elab_eval(or_pat_src)?;
    assert_eq!(val, Some(Value::Int(Int::from(121))));
    assert!(zir_has_prim(&module, |op| matches!(
        op,
        PrimOp::RangeContains
    )));
    assert!(zir_has_const_magic(&module, b"ZEDIS"));

    // Expr::Is and Pat::Is over int | #err and int | Utf8String safely return false on non-ints.
    let is_src = "\
g(x: int | #err) -> int = if x is (int[0..=5] | int[10..=20]) then 1 else 0;
h(x: int | Utf8String) -> int = if x is int[0..=5] then 1 else 0;
p(x: int | #err) -> int = match x {
  (n is (int[0..=5] | int[10..=20])) -> n,
  #err -> 9,
  _ -> 0,
};
main() -> int = g(#err) * 1000 + g(15) * 100 + h(\"hi\") * 10 + p(#err);
";
    let (val2, _) = elab_eval(is_src)?;
    assert_eq!(val2, Some(Value::Int(Int::from(109))));
    Ok(())
}
