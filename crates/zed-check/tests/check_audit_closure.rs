//! Adversarial regression tests for pre-v0.0.1 `zed-check` soundness closure:
//! - Port-threaded `GammaBranch` early `return` + discard-guard `State(port)` threading.
//! - Signed-MIN exponent/overflow guards in `@approx`, `error_bounds`, `inexact`, and `gen`.
//! - Adversarial checker edge cases (`i64::MIN`, empty loops, shadowed bindings, `acc'` DAG reads).
#![forbid(unsafe_code)]

use zed_check::check_module_source;
use zed_check::elab::elaborate_module_source;
use zed_intern::Interner;
use zed_kernel::Value;
use zed_num::Int;
use zed_span::FileId;
use zed_zir::validate_module;

type TestRes = Result<(), Box<dyn std::error::Error>>;

fn elab_and_validate(src: &str) -> Result<Option<Value>, Box<dyn std::error::Error>> {
    let mut interner = Interner::new();
    let (_, _, _, unit) = elaborate_module_source(FileId(0), src, &mut interner).map_err(|e| {
        let mut i2 = Interner::new();
        let (_, _, u) = check_module_source(FileId(0), src, &mut i2);
        let ds: Vec<_> = u
            .diags
            .as_slice()
            .iter()
            .map(|d| format!("{}: {}", d.code.0, d.headline))
            .collect();
        format!("elaborate failed: {e}\ndiags: {ds:?}\nsource:\n{src}")
    })?;
    validate_module(&unit.module)
        .map_err(|e| format!("ZIR validation failed: {e}\nsource:\n{src}"))?;
    Ok(unit.kernel.eval_entry(&mut interner)?)
}

#[test]
fn port_threaded_early_return_and_discard_guard_zir_validates_all_shapes() -> TestRes {
    let cases: &[(&str, &str, i64)] = &[
        (
            "helper_early_return_with_sibling_discard_and_stderr",
            "f(c: bool, x: int) = {\n\
                if c { return 1; } else { _ = 1 div x; stderr <- Utf8String(x); };\n\
                7\n\
            };\n\
            main() -> int = f(false, 0) else #divByZero -> 77;",
            77,
        ),
        (
            "helper_early_return_port_push_after_if",
            "f(c: bool, x: int) -> int = {\n\
                if c { return 1; };\n\
                stderr <- Utf8String(x);\n\
                7\n\
            };\n\
            main() -> int = f(true, 3);",
            1,
        ),
        (
            "helper_two_ports_only_one_touched_in_if_with_early_return",
            "f(c: bool, x: int) -> int = {\n\
                if c { return 1; } else { stderr <- Utf8String(x); };\n\
                stdout <- Utf8String(x);\n\
                7\n\
            };\n\
            main() -> int = f(true, 5);",
            1,
        ),
        (
            "main_discard_guard_followed_by_stderr_push",
            "main() -> int = {\n\
                _ = 1 div 0;\n\
                stderr <- Utf8String(1);\n\
                7\n\
            } else #divByZero -> 77;",
            77,
        ),
        (
            "main_early_return_in_if_with_sibling_stderr_push",
            "main() -> int = {\n\
                c = true; if c { return 11; } else { stderr <- Utf8String(1); return 99; };\n\
            };",
            11,
        ),
        (
            "tuple_wildcard_discard_guard_followed_by_stderr_push",
            "f(x: int) = {\n\
                a, _ = (3, 1 div x);\n\
                stderr <- Utf8String(a);\n\
                a\n\
            };\n\
            main() -> int = f(0) else #divByZero -> 42;",
            42,
        ),
    ];

    for &(name, src, expected) in cases {
        let val = elab_and_validate(src)?;
        assert_eq!(
            val,
            Some(Value::Int(Int::from(expected))),
            "unexpected kernel result for `{name}`"
        );
    }
    Ok(())
}

#[test]
fn signed_min_exponents_do_not_panic_or_hang() {
    // Regression for i64::MIN.abs() panic/wrap in approx::spec::parse_tolerance_literal
    // and i32::MIN.abs() panic/wrap in error_bounds::lower_util::parse_decimal_rat.
    for src in [
        "@approx(absErr: 1.0e-9223372036854775808)\nf(x: f64) -> f64 = x;\nmain() -> int = 0;",
        "f() -> f64 = 1.0e-2147483648;\nmain() -> int = 0;",
    ] {
        let mut interner = Interner::new();
        let _ = check_module_source(FileId(0), src, &mut interner);
    }
}

#[test]
fn adversarial_checker_edges_never_panic_and_preserve_semantics() -> TestRes {
    // Empty loop, shadowed bindings, i64::MIN arithmetic, and Form 3 acc' reads.
    let cases: &[(&str, &str, i64)] = &[
        (
            "i64_min_neg_and_div",
            "main() -> int = {\n\
                m = -9223372036854775807 - 1;\n\
                (m div -1) else #divByZero -> 0\n\
            };",
            9_223_372_036_854_775_807_i64,
        ),
        (
            "empty_loop_returns_initial_acc",
            "main() -> int = {\n\
                n = 0;\n\
                loop i {\n\
                    initial .acc = 17;\n\
                    while i < n;\n\
                    acc' = acc + 1;\n\
                }.acc\n\
            };",
            17,
        ),
        (
            "shadowed_outer_binding_preserved",
            "main() -> int = {\n\
                x = 10;\n\
                y = { x = 3; x + 1 };\n\
                x + y\n\
            };",
            14,
        ),
        (
            "form3_trailing_acc_prime_reads_updated_value",
            "main() -> int = loop i {\n\
                initial .acc = 0;\n\
                while i < 4;\n\
                acc' = acc + i;\n\
            }.acc;",
            6,
        ),
    ];

    for &(name, src, expected) in cases {
        let val = elab_and_validate(src)?;
        if name == "i64_min_neg_and_div" {
            // Arbitrary-precision Zed int yields +2^63 (9223372036854775808), not overflow!
            assert_eq!(
                val,
                Some(Value::Int(Int::from(9_223_372_036_854_775_808_i128))),
                "unexpected result for `{name}`"
            );
        } else {
            assert_eq!(
                val,
                Some(Value::Int(Int::from(expected))),
                "unexpected result for `{name}`"
            );
        }
    }

    // Malformed syntax / empty input must produce diagnostics cleanly without panicking.
    for bad in [
        "",
        "f(x: ) -> = { if { return } else ; };",
        "loop i { initial acc = ; while ; acc' = acc + ; }",
        "main() -> int = 1 div 0 + ;",
    ] {
        let mut interner = Interner::new();
        let _ = check_module_source(FileId(0), bad, &mut interner);
    }
    Ok(())
}
