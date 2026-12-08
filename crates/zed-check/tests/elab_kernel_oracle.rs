//! Differential kernel-oracle execution tests (`R1-07b`): verifies that
//! typechecked R1 programs translated via `kernel_bridge` evaluate directly in
//! `zed-kernel` to exact expected semantic [`zed_kernel::Value`]s.

use std::error::Error;

use zed_intern::Interner;
use zed_kernel::Value;
use zed_num::{CanonF64, Int, Rat};
use zed_span::FileId;

type TestRes = Result<(), Box<dyn Error>>;

fn call_fn(src: &str, func_name: &str, args: &[Value]) -> Result<Value, Box<dyn Error>> {
    let mut interner = Interner::new();
    let (p, r, t) = zed_check::check_module_source(FileId(0), src, &mut interner);
    if !p.errors.is_empty() || r.has_errors() || t.has_errors() {
        return Err(format!(
            "check failed: parse={:?} resolve={:?} type={:?}",
            p.errors,
            r.errors,
            t.diags
                .as_slice()
                .iter()
                .map(|d| &d.headline)
                .collect::<Vec<_>>()
        )
        .into());
    }
    let elab = zed_check::elaborate_unit_checked(&p.arena, &p.top_decls, &r, &t, &interner)?;
    let sym = interner.intern(func_name);
    Ok(elab.kernel.eval_call(sym, args, &mut interner)?)
}

#[test]
fn kernel_oracle_evaluates_arithmetic_short_circuit_and_control_flow() -> TestRes {
    let src = r#"
arith(a: int, b: int) -> (int, int, int, int, bool, f64, rat, Utf8String) = {
    local s = a + b * 2 - 1;
    local p = 2 ^ 5;
    local q = (17 div 5) else #divByZero -> -1;
    local r = (17 mod 5) else #divByZero -> -1;
    local c = (a < b) && (b >= 3);
    local f = 3.0 / 2.0;
    local rt = 0.5r + 1r;
    local st = "zed" ++ "!" ;
    (s, p, q, r, c, f, rt, st)
};

short_and_safe(flag: bool, d: int) -> bool = flag && (((10 div d) > 0) else #divByZero -> false);
short_or_safe(flag: bool, d: int) -> bool = flag || (((10 div d) > 0) else #divByZero -> false);

// Proves true short-circuit: `10 div 0` would bubble `#divByZero` if RHS ran!
short_and_no_bubble(d: int) -> bool | #divByZero = false && ((10 div d) > 0);
short_or_no_bubble(d: int) -> bool | #divByZero = true || ((10 div d) > 0);

early_ret(x: int) -> int {
    if x < 0 {
        return -x;
    } else {
        local a, b = (x, x + 1);
        a + b
    }
}
"#;
    let res = call_fn(
        src,
        "arith",
        &[Value::Int(Int::from(2)), Value::Int(Int::from(4))],
    )?;
    let expected_rat = Rat::new(Int::from(3), Int::from(2))?;
    assert_eq!(
        res,
        Value::Tuple(vec![
            Value::Int(Int::from(9)),
            Value::Int(Int::from(32)),
            Value::Int(Int::from(3)),
            Value::Int(Int::from(2)),
            Value::Bool(true),
            Value::F64(CanonF64::new(1.5)),
            Value::Rat(expected_rat),
            Value::Str("zed!".to_owned()),
        ])
    );

    assert_eq!(
        call_fn(
            src,
            "short_and_safe",
            &[Value::Bool(false), Value::Int(Int::from(0))]
        )?,
        Value::Bool(false)
    );
    assert_eq!(
        call_fn(
            src,
            "short_or_safe",
            &[Value::Bool(true), Value::Int(Int::from(0))]
        )?,
        Value::Bool(true)
    );
    assert_eq!(
        call_fn(src, "short_and_no_bubble", &[Value::Int(Int::from(0))])?,
        Value::Bool(false)
    );
    assert_eq!(
        call_fn(src, "short_or_no_bubble", &[Value::Int(Int::from(0))])?,
        Value::Bool(true)
    );
    assert_eq!(
        call_fn(src, "early_ret", &[Value::Int(Int::from(-9))])?,
        Value::Int(Int::from(9))
    );
    assert_eq!(
        call_fn(src, "early_ret", &[Value::Int(Int::from(5))])?,
        Value::Int(Int::from(11))
    );
    Ok(())
}

#[test]
fn kernel_oracle_evaluates_overloads_ufcs_closures_and_prelude() -> TestRes {
    let src = r#"
pick(x: int[0..=10]) -> bool = true;
pick(x: int) -> int = x * 2;

sub_labeled(a: int, b: int = 1) -> int = a - b;
int.double() -> int = this + this;
triple(x: int) -> int = x * 3;
apply(f: int -> int, v: int) -> int = f(v);

make_adder(a: int) -> (int -> (int -> int)) = (b: int) -> (c: int) -> a + b + c;

run_all(n: int) -> (bool, int, int, int, int, int, int, int, int) = {
    local a: bool = pick(5);
    local b: int = pick(100);
    local c: int = sub_labeled(b: 2, a: 10);
    local d: int = sub_labeled(10);
    local u: int = n.double() + n.triple();
    local h: int = apply((k) -> k + 2, 10);
    local f1 = make_adder(10);
    local f2 = f1(20);
    local nested: int = f2(12);
    local pr: int = abs(-n) + min(n, 3) + max(n, 10);
    local sl: int = len("hello");
    (a, b, c, d, u, h, nested, pr, sl)
};
"#;
    let res = call_fn(src, "run_all", &[Value::Int(Int::from(7))])?;
    assert_eq!(
        res,
        Value::Tuple(vec![
            Value::Bool(true),
            Value::Int(Int::from(200)),
            Value::Int(Int::from(8)),
            Value::Int(Int::from(9)),
            Value::Int(Int::from(35)),
            Value::Int(Int::from(12)),
            Value::Int(Int::from(42)),
            Value::Int(Int::from(20)),
            Value::Int(Int::from(5)),
        ])
    );
    Ok(())
}

#[test]
fn kernel_oracle_evaluates_else_handlers_match_and_self_mutual_recursion() -> TestRes {
    let src = r#"
top_base = 40;

safe_div(a: int, b: int) -> int = (a div b) else #divByZero -> 0;

payload_else(x: int) -> int =
    (if x < 0 { #bad(-x) } else { x }) else #bad(v) -> v + 100 else _ -> -1;

catch_all_else(b: int) -> int = (10 div b) else _ -> 999;

match_num(n: int) -> int = match n {
    0 -> 10,
    1 -> 20,
    k -> k + 30,
};

fact(n: int) -> int = if n <= 1 { 1 } else { n * fact(n - 1) };

is_even(n: int) -> bool = if n == 0 { true } else { is_odd(n - 1) };
is_odd(n: int) -> bool = if n == 0 { false } else { is_even(n - 1) };

main() -> int = top_base + safe_div(10, 5);
"#;
    let mut interner = Interner::new();
    let (p, r, t) = zed_check::check_module_source(FileId(0), src, &mut interner);
    if !p.errors.is_empty() || r.has_errors() || t.has_errors() {
        return Err(format!(
            "check failed: parse={:?} resolve={:?} type={:?}",
            p.errors,
            r.errors,
            t.diags
                .as_slice()
                .iter()
                .map(|d| &d.headline)
                .collect::<Vec<_>>()
        )
        .into());
    }
    let elab = zed_check::elaborate_unit_checked(&p.arena, &p.top_decls, &r, &t, &interner)?;

    assert_eq!(
        elab.kernel.eval_entry(&mut interner)?,
        Some(Value::Int(Int::from(42)))
    );

    let s_div = interner.intern("safe_div");
    assert_eq!(
        elab.kernel.eval_call(
            s_div,
            &[Value::Int(Int::from(10)), Value::Int(Int::from(0))],
            &mut interner
        )?,
        Value::Int(Int::from(0))
    );
    assert_eq!(
        elab.kernel.eval_call(
            s_div,
            &[Value::Int(Int::from(10)), Value::Int(Int::from(2))],
            &mut interner
        )?,
        Value::Int(Int::from(5))
    );

    let p_else = interner.intern("payload_else");
    assert_eq!(
        elab.kernel
            .eval_call(p_else, &[Value::Int(Int::from(-7))], &mut interner)?,
        Value::Int(Int::from(107))
    );
    assert_eq!(
        elab.kernel
            .eval_call(p_else, &[Value::Int(Int::from(4))], &mut interner)?,
        Value::Int(Int::from(4))
    );

    let ca = interner.intern("catch_all_else");
    assert_eq!(
        elab.kernel
            .eval_call(ca, &[Value::Int(Int::from(0))], &mut interner)?,
        Value::Int(Int::from(999))
    );

    let mn = interner.intern("match_num");
    assert_eq!(
        elab.kernel
            .eval_call(mn, &[Value::Int(Int::from(0))], &mut interner)?,
        Value::Int(Int::from(10))
    );
    assert_eq!(
        elab.kernel
            .eval_call(mn, &[Value::Int(Int::from(1))], &mut interner)?,
        Value::Int(Int::from(20))
    );
    assert_eq!(
        elab.kernel
            .eval_call(mn, &[Value::Int(Int::from(5))], &mut interner)?,
        Value::Int(Int::from(35))
    );

    let fact = interner.intern("fact");
    assert_eq!(
        elab.kernel
            .eval_call(fact, &[Value::Int(Int::from(6))], &mut interner)?,
        Value::Int(Int::from(720))
    );

    let even = interner.intern("is_even");
    let odd = interner.intern("is_odd");
    assert_eq!(
        elab.kernel
            .eval_call(even, &[Value::Int(Int::from(6))], &mut interner)?,
        Value::Bool(true)
    );
    assert_eq!(
        elab.kernel
            .eval_call(odd, &[Value::Int(Int::from(6))], &mut interner)?,
        Value::Bool(false)
    );
    assert_eq!(
        elab.kernel
            .eval_call(even, &[Value::Int(Int::from(7))], &mut interner)?,
        Value::Bool(false)
    );
    Ok(())
}
