//! End-to-end differential oracle tests (`R1-08a`): compiles real Zed source
//! programs through `zed-check` elaboration into `JitModule` and asserts
//! bit-for-bit parity (`Cranelift JIT == zed-kernel`) plus zero RC heap leaks
//! (`ctx.heap.live_objects() == 0`) across opts ON/OFF and Fast/Speed.

use std::error::Error;

use zed_codegen::{AtomTable, JitConfig, JitModule, OptLevel, rt_arith, rt_atoms, rt_shims};
use zed_intern::{Interner, SymId};
use zed_kernel::Value;
use zed_num::{CanonF64, Int, Rat};
use zed_rt::{ObjTag, RtContext, Word};
use zed_span::FileId;

type TestRes = Result<(), Box<dyn Error>>;

#[expect(unsafe_code, reason = "test exercises unsafe raw-Word RtHeap/JIT APIs")]
fn kernel_to_word(ctx: &mut RtContext, val: &Value) -> Result<Word, Box<dyn Error>> {
    // SAFETY: Test operates on live Words allocated in this test's RtHeap.
    unsafe {
        Ok(match val {
            Value::Unit => Word::unit(),
            Value::Bool(b) => Word::bool(*b),
            Value::Int(n) => rt_arith::int_to_word(ctx, n),
            Value::Rat(r) => rt_arith::rat_to_word(ctx, r),
            Value::F64(f) => Word::f64(f.get()),
            Value::Str(s) => ctx.heap.alloc_rope_str(s)?,
            Value::Atom { name, payload } => {
                let items: Vec<Word> = payload
                    .iter()
                    .map(|v| kernel_to_word(ctx, v))
                    .collect::<Result<_, _>>()?;
                let out = rt_atoms::encode_atom_payload(ctx, name.0, &items)?;
                for w in items {
                    ctx.heap.dec_rc(w)?;
                }
                out
            }
            Value::Tuple(xs) => {
                let items: Vec<Word> = xs
                    .iter()
                    .map(|v| kernel_to_word(ctx, v))
                    .collect::<Result<_, _>>()?;
                let out = ctx.heap.alloc_tuple(&items)?;
                for w in items {
                    ctx.heap.dec_rc(w)?;
                }
                out
            }
            other => return Err(format!("unsupported kernel arg conversion: {other:?}").into()),
        })
    }
}

#[expect(unsafe_code, reason = "test exercises unsafe raw-Word RtHeap/JIT APIs")]
fn word_to_kernel(ctx: &RtContext, word: Word) -> Result<Value, Box<dyn Error>> {
    // SAFETY: Test operates on live Words allocated in this test's RtHeap.
    unsafe {
        if word.is_unit() {
            return Ok(Value::Unit);
        }
        if let Some(b) = word.as_bool() {
            return Ok(Value::Bool(b));
        }
        if let Some(n) = rt_arith::word_to_int(ctx, word) {
            return Ok(Value::Int(n));
        }
        if let Some(f) = word.as_f64() {
            return Ok(Value::F64(CanonF64::new(f)));
        }
        if let Some(r) = rt_arith::word_to_rat(ctx, word) {
            return Ok(Value::Rat(r));
        }
        if let Some(id) = word.as_atom() {
            return Ok(Value::atom(SymId(id)));
        }
        if let Some(id) = rt_shims::user_atom_id_of(ctx, word) {
            let (_, payload_words) =
                rt_atoms::decode_atom_payload(ctx, word).ok_or("invalid atom payload")?;
            let payload = payload_words
                .into_iter()
                .map(|w| word_to_kernel(ctx, w))
                .collect::<Result<Vec<_>, _>>()?;
            return Ok(Value::Atom {
                name: SymId(id),
                payload,
            });
        }
        if word.is_small_str() {
            return Ok(Value::Str(ctx.heap.rope_to_string(word)?));
        }
        if word.is_small_bytes() {
            return Ok(Value::Bytes(ctx.heap.bytes_as_slice(word)?.to_vec()));
        }
        let hdr = ctx.heap.header(word)?;
        Ok(match hdr.tag {
            ObjTag::RopeLeaf | ObjTag::RopeConcat => Value::Str(ctx.heap.rope_to_string(word)?),
            ObjTag::Tuple => {
                let xs = ctx.heap.tuple_items(word)?;
                Value::Tuple(
                    xs.iter()
                        .map(|&w| word_to_kernel(ctx, w))
                        .collect::<Result<_, _>>()?,
                )
            }
            ObjTag::Array => {
                let xs = ctx.heap.array_items(word)?;
                Value::Tuple(
                    xs.iter()
                        .map(|&w| word_to_kernel(ctx, w))
                        .collect::<Result<_, _>>()?,
                )
            }
            ObjTag::PVecRoot | ObjTag::FlatI64 | ObjTag::FlatF64 => {
                let xs = ctx.heap.pvec_to_vec(word)?;
                Value::Tuple(
                    xs.iter()
                        .map(|&w| word_to_kernel(ctx, w))
                        .collect::<Result<_, _>>()?,
                )
            }
            other => return Err(format!("unexpected heap tag in word_to_kernel: {other:?}").into()),
        })
    }
}

fn assert_bit_identical(jit: &Value, kernel: &Value) {
    match (jit, kernel) {
        (Value::F64(a), Value::F64(b)) => {
            assert_eq!(
                a.get().to_bits(),
                b.get().to_bits(),
                "f64 bit mismatch: jit={} ({:#x}) vs kernel={} ({:#x})",
                a.get(),
                a.get().to_bits(),
                b.get(),
                b.get().to_bits()
            );
        }
        (Value::Tuple(xs), Value::Tuple(ys)) => {
            assert_eq!(xs.len(), ys.len(), "tuple length mismatch");
            for (x, y) in xs.iter().zip(ys.iter()) {
                assert_bit_identical(x, y);
            }
        }
        (
            Value::Atom {
                name: na,
                payload: pa,
            },
            Value::Atom {
                name: nb,
                payload: pb,
            },
        ) => {
            assert_eq!(na, nb, "atom tag mismatch");
            assert_eq!(pa.len(), pb.len(), "atom payload len mismatch");
            for (x, y) in pa.iter().zip(pb.iter()) {
                assert_bit_identical(x, y);
            }
        }
        _ => assert_eq!(jit, kernel, "JIT != kernel"),
    }
}

#[expect(unsafe_code, reason = "test exercises unsafe raw-Word RtHeap/JIT APIs")]
fn check_parity(src: &str, calls: &[(&str, Vec<Value>)]) -> TestRes {
    // SAFETY: Test operates on live Words allocated in this test's RtHeap.
    unsafe {
        let mut interner = Interner::new();
        let atoms = AtomTable::from_interner(&mut interner);
        let (p, r, t) = zed_check::check_module_source(FileId(0), src, &mut interner);
        assert!(
            p.errors.is_empty() && !r.has_errors() && !t.has_errors(),
            "check failed: parse={:?} resolve={:?} type={:?}",
            p.errors,
            r.errors,
            t.diags
                .as_slice()
                .iter()
                .map(|d| &d.headline)
                .collect::<Vec<_>>()
        );
        let elab = zed_check::elaborate_unit_checked(&p.arena, &p.top_decls, &r, &t, &interner)?;

        let configs = [
            JitConfig {
                opt_level: OptLevel::Fast,
                enable_proof_opts: true,
                atoms,
            },
            JitConfig {
                opt_level: OptLevel::Speed,
                enable_proof_opts: true,
                atoms,
            },
            JitConfig {
                opt_level: OptLevel::Fast,
                enable_proof_opts: false,
                atoms,
            },
        ];

        for cfg in configs {
            let jit = JitModule::compile(&elab.module, &elab.rc_plan, cfg)?;
            for (fname, args) in calls {
                let sym = interner.intern(fname);
                let k_val = elab.kernel.eval_call(sym, args, &mut interner)?;
                let mut rt = RtContext::default();
                let rt_args: Vec<Word> = args
                    .iter()
                    .map(|v| kernel_to_word(&mut rt, v))
                    .collect::<Result<_, _>>()?;
                let ret_word = jit.call_by_name(sym, &mut rt, &rt_args)?;
                let j_val = word_to_kernel(&rt, ret_word)?;
                for w in rt_args {
                    rt.heap.dec_rc(w)?;
                }
                rt.heap.dec_rc(ret_word)?;
                assert_eq!(
                    rt.heap.live_objects(),
                    0,
                    "RC heap leak after {fname}({args:?}) with cfg={cfg:?}: stats={:?}",
                    rt.heap.stats()
                );
                assert_bit_identical(&j_val, &k_val);
            }
        }
        Ok(())
    }
}

#[test]
fn differential_arithmetic_floats_rats_strings_and_short_circuit() -> TestRes {
    let src = r#"
arith(a: int, b: int) -> (int, int, int, int, bool, f64, rat, Utf8String) = {
    s = a + b * 2 - 1;
    p = 2 ^ 5;
    q = (17 div 5) else #divByZero -> -1;
    r = (17 mod 5) else #divByZero -> -1;
    c = (a < b) && (b >= 3);
    f = 3.0 / 2.0;
    rt = 0.5r + 1r;
    st = "zed" ++ "!";
    (s, p, q, r, c, f, rt, st)
};

neg_div_mod(a: int, b: int) -> (int, int) = {
    q = (a div b) else #divByZero -> -999;
    r = (a mod b) else #divByZero -> -888;
    (q, r)
};

float_edge(x: f64, y: f64) -> (f64, f64, bool, bool, bool) = {
    z = x + y;
    q = x / y;
    eq = x == y;
    lt = x < y;
    ne = q != q;
    (z, q, eq, lt, ne)
};

short_and_no_bubble(d: int) -> bool | #divByZero = false && ((10 div d) > 0);
short_or_no_bubble(d: int) -> bool | #divByZero = true || ((10 div d) > 0);

early_ret(x: int) -> int {
    if x < 0 {
        return -x;
    } else {
        a, b = (x, x + 1);
        a + b
    }
}

str_ops(a: Utf8String, b: Utf8String) -> (Utf8String, int, bool, bool) = {
    c = a ++ "-" ++ b;
    (c, len(c), c == "hi-zed", a < b)
};

big_overflow(x: int) -> int = x * x + 1;
"#;

    check_parity(
        src,
        &[
            (
                "arith",
                vec![Value::Int(Int::from(2)), Value::Int(Int::from(4))],
            ),
            (
                "neg_div_mod",
                vec![Value::Int(Int::from(-7)), Value::Int(Int::from(2))],
            ),
            (
                "neg_div_mod",
                vec![Value::Int(Int::from(7)), Value::Int(Int::from(0))],
            ),
            (
                "float_edge",
                vec![
                    Value::F64(CanonF64::new(-0.0)),
                    Value::F64(CanonF64::new(0.0)),
                ],
            ),
            (
                "float_edge",
                vec![
                    Value::F64(CanonF64::new(0.0)),
                    Value::F64(CanonF64::new(0.0)),
                ],
            ),
            (
                "float_edge",
                vec![
                    Value::F64(CanonF64::new(-0.0)),
                    Value::F64(CanonF64::new(-0.0)),
                ],
            ),
            ("short_and_no_bubble", vec![Value::Int(Int::from(0))]),
            ("short_or_no_bubble", vec![Value::Int(Int::from(0))]),
            ("early_ret", vec![Value::Int(Int::from(-9))]),
            ("early_ret", vec![Value::Int(Int::from(5))]),
            (
                "str_ops",
                vec![Value::Str("hi".to_owned()), Value::Str("zed".to_owned())],
            ),
            ("big_overflow", vec![Value::Int(Int::from(i64::MAX))]),
        ],
    )
}

#[test]
fn differential_closures_recursion_failure_atoms_and_match() -> TestRes {
    let src = r#"
top_base = 40;

fact(n: int) -> int = if n <= 1 { 1 } else { n * fact(n - 1) };
is_even(n: int) -> bool = if n == 0 { true } else { is_odd(n - 1) };
is_odd(n: int) -> bool = if n == 0 { false } else { is_even(n - 1) };

make_adder(base: int, tag: Utf8String) -> (int -> (int, Utf8String)) =
    (x: int) -> (base + x, tag ++ "!");

apply_twice(f: int -> int, x: int) -> int = f(f(x));

closure_test(a: int, s: Utf8String) -> (int, Utf8String, int) = {
    add = make_adder(a, s);
    v1, s1 = add(10);
    nested = (k: int) -> {
        inner = (m: int) -> m + k + a;
        inner(3)
    };
    v2 = apply_twice(nested, 2);
    (v1, s1, v2)
};

safe_div(a: int, b: int) -> int | #divByZero = a div b;

handle_div(a: int, b: int) -> int =
    safe_div(a, b) else #divByZero -> -42;

payload_fail(flag: bool) -> int | #bad(Utf8String) =
    if flag { #bad("oops") } else { 77 };

handle_payload(flag: bool) -> Utf8String =
    (if flag { #bad("oops") } else { "ok" }) else #bad(msg) -> msg ++ "!";

handle_bare_drop(flag: bool) -> int =
    payload_fail(flag) else #bad -> 99;

catch_all_else(b: int) -> int = (10 div b) else _ -> 999;

classify(x: int) -> Utf8String = match x {
    0 -> "zero",
    1 -> "one",
    n -> if n < 0 { "neg" } else { "many" },
};

arr_pick(i: int) -> int = {
    xs = [10, 20, 30];
    xs[i] else #outOfBounds -> -1
};

main() -> int = top_base + handle_div(10, 5);
"#;

    check_parity(
        src,
        &[
            ("main", vec![]),
            ("fact", vec![Value::Int(Int::from(6))]),
            ("is_even", vec![Value::Int(Int::from(6))]),
            ("is_odd", vec![Value::Int(Int::from(6))]),
            ("is_even", vec![Value::Int(Int::from(7))]),
            (
                "closure_test",
                vec![Value::Int(Int::from(5)), Value::Str("ok".to_owned())],
            ),
            (
                "handle_div",
                vec![Value::Int(Int::from(20)), Value::Int(Int::from(4))],
            ),
            (
                "handle_div",
                vec![Value::Int(Int::from(20)), Value::Int(Int::from(0))],
            ),
            ("handle_payload", vec![Value::Bool(true)]),
            ("handle_payload", vec![Value::Bool(false)]),
            ("handle_bare_drop", vec![Value::Bool(true)]),
            ("handle_bare_drop", vec![Value::Bool(false)]),
            ("catch_all_else", vec![Value::Int(Int::from(0))]),
            ("classify", vec![Value::Int(Int::from(0))]),
            ("classify", vec![Value::Int(Int::from(1))]),
            ("classify", vec![Value::Int(Int::from(-5))]),
            ("classify", vec![Value::Int(Int::from(42))]),
            ("arr_pick", vec![Value::Int(Int::from(0))]),
            ("arr_pick", vec![Value::Int(Int::from(1))]),
            ("arr_pick", vec![Value::Int(Int::from(9))]),
            ("arr_pick", vec![Value::Int(Int::from(-1))]),
        ],
    )
}

#[test]
fn stack_guard_catches_deep_recursion_with_zero_leaks() -> TestRes {
    let src = r#"
recurse(n: int, s: Utf8String) -> int =
    if n <= 0 { len(s) } else { 1 + recurse(n - 1, s) };
"#;
    let mut interner = Interner::new();
    let atoms = AtomTable::from_interner(&mut interner);
    let (p, r, t) = zed_check::check_module_source(FileId(0), src, &mut interner);
    assert!(p.errors.is_empty() && !r.has_errors() && !t.has_errors());
    let elab = zed_check::elaborate_unit_checked(&p.arena, &p.top_decls, &r, &t, &interner)?;
    let jit = JitModule::compile(
        &elab.module,
        &elab.rc_plan,
        JitConfig {
            opt_level: OptLevel::Fast,
            enable_proof_opts: true,
            atoms,
        },
    )?;
    let sym = interner.intern("recurse");
    let mut rt = RtContext::new(4);
    let s = rt.heap.alloc_rope_str("abc")?;
    #[expect(unsafe_code, reason = "test calls unsafe raw-Word JIT and dec_rc APIs")]
    // SAFETY: `s` was just allocated in `rt.heap` and `res` is returned owned in `rt.heap`.
    unsafe {
        let res = jit.call_by_name(sym, &mut rt, &[Word::int(50), s])?;
        assert_eq!(res, Word::atom(atoms.stack_overflow));
        rt.heap.dec_rc(s)?;
        rt.heap.dec_rc(res)?;
    }
    assert_eq!(rt.heap.live_objects(), 0);
    Ok(())
}

#[test]
fn differential_rat_div_zero_and_overloads_ufcs_atom_is() -> TestRes {
    let src = r#"
pick(x: int[0..=10]) -> bool = true;
pick(x: int) -> int = x * 2;
int.double() -> int = this + this;
triple(x: int) -> int = x * 3;
rat_div(x: rat, y: rat) -> rat | #divByZero = x / y;
check_atom(flag: bool) -> (bool, bool) = {
    a = (if flag { #ok } else { #err }) else #ok -> true else _ -> false;
    b = (if flag { #ok } else { #err }) else #err -> true else _ -> false;
    (a, b)
};
run_misc(n: int) -> (bool, int, int, int) =
    (pick(5), pick(100), n.double() + n.triple(), abs(-n) + min(n, 3) + max(n, 10));
"#;
    check_parity(
        src,
        &[
            (
                "rat_div",
                vec![
                    Value::Rat(Rat::new(Int::from(3), Int::from(4))?),
                    Value::Rat(Rat::new(Int::from(1), Int::from(2))?),
                ],
            ),
            (
                "rat_div",
                vec![
                    Value::Rat(Rat::new(Int::from(3), Int::from(4))?),
                    Value::Rat(Rat::new(Int::from(0), Int::from(1))?),
                ],
            ),
            ("check_atom", vec![Value::Bool(true)]),
            ("check_atom", vec![Value::Bool(false)]),
            ("run_misc", vec![Value::Int(Int::from(7))]),
        ],
    )
}
