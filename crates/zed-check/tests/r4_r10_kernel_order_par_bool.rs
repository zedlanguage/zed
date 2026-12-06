//! Ring-`R4` Round-10 (`R4-R10-U3`) direct regression for
//! `crates/zed-check/src/elab/lower_local_decl/order/kernel_order.rs:402`:
//! `collect_kterm_def_refs` must traverse `Term::ParBool { operands, .. }` so
//! local indexed definitions referencing a later local function or indexed
//! family inside `&&&` / `|||` are topologically ordered after their callee in
//! `lower_unit_to_kernel`.

#![forbid(unsafe_code)]

use std::error::Error;

use zed_check::check_module_source;
use zed_check::elab::{lower_unit_to_kernel, lower_unit_to_zir};
use zed_intern::Interner;
use zed_kernel::Value;
use zed_span::FileId;

type TestRes = Result<(), Box<dyn Error>>;

fn eval_kernel_int(tag: &str, src: &str) -> Result<i64, Box<dyn Error>> {
    let mut interner = Interner::new();
    let (parsed, resolved, typed) = check_module_source(FileId(0), src, &mut interner);
    assert!(
        parsed.errors.is_empty(),
        "{tag}: parse errors: {:?}",
        parsed.errors
    );
    assert!(
        resolved.errors.is_empty(),
        "{tag}: resolve errors: {:?}",
        resolved.errors
    );
    assert!(
        !typed.has_errors(),
        "{tag}: type errors: {:?}",
        typed.diags.as_slice()
    );
    let _zir = lower_unit_to_zir(
        &parsed.arena,
        &parsed.top_decls,
        &resolved,
        &typed,
        &interner,
    )?;
    let kprog = lower_unit_to_kernel(
        &parsed.arena,
        &parsed.top_decls,
        &resolved,
        &typed,
        &interner,
    )?;
    let val = kprog
        .eval_entry(&mut interner)?
        .ok_or_else(|| format!("{tag}: missing main() kernel result"))?;
    match &val {
        Value::Int(n) => Ok(n.to_i64().ok_or("int out of i64 range")?),
        other => Err(format!("{tag}: expected Int, got {other:?}").into()),
    }
}

/// Directly kills reverting `| Term::ParBool { operands: xs, .. }` at
/// `kernel_order.rs:402`: an indexed local definition (`local flags[i in ...]`)
/// is lowered through `ctx.def_terms` and ordered exclusively via
/// `collect_kterm_def_refs`. Without traversing `Term::ParBool`, `flags` is
/// bound before `later` and kernel evaluation fails with `EvalError::UnboundVar`.
#[test]
fn r4_r10_u3_kernel_order_indexed_def_par_bool_forward_refs() -> TestRes {
    let and_src = r#"
main() -> int = {
    local flags[i in 0..<2] = true &&& later(i + 1);
    local later(x: int) -> bool = x > 0;
    if (flags[0] else #outOfBounds -> false) { 1 } else { 0 }
};
"#;
    assert_eq!(
        eval_kernel_int("indexed_def_par_and_forward_fn", and_src)?,
        1
    );

    let or_src = r#"
main() -> int = {
    local flags[i in 0..<2] = false ||| later(i + 1);
    local later(x: int) -> bool = x > 0;
    if (flags[1] else #outOfBounds -> false) { 1 } else { 0 }
};
"#;
    assert_eq!(eval_kernel_int("indexed_def_par_or_forward_fn", or_src)?, 1);

    let nested_src = r#"
main() -> int = {
    local flags[i in 0..<2] = true &&& (false ||| check(i + 2));
    local check(v: int) -> bool = v >= 2;
    (if (flags[0] else #outOfBounds -> false) { 1 } else { 0 })
        + (if (flags[1] else #outOfBounds -> false) { 1 } else { 0 })
};
"#;
    assert_eq!(
        eval_kernel_int("indexed_def_nested_par_bool_forward_fn", nested_src)?,
        2
    );
    Ok(())
}
