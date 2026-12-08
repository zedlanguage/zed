//! Hardware-PMU `1x -> 8x` scaling benchmarks and negative controls for
//! `R7-03b/user-grammar` (`zed_syntax::user_grammar`).
//!
//! Compile in `zed-build` (`--profile bench-test --all-features --no-run`) and
//! run under `ZED_BENCH_REQUIRE_PMU=1 --test-threads=1` on isolated CPUs.

#![forbid(unsafe_code)]

use std::error::Error;
use std::fmt::Write;

use zed_benchkit::{
    BenchError, BytesExpectation, CountingAllocator, PREFERRED_RATIO, ScalingReport,
    WorkExpectation, black_box, check_scaling,
};
use zed_syntax::user_grammar::{
    CompiledUserGrammar, UserGrammarSpec, compile_corpus_json_grammar, parse_user_grammar_spec,
    verify_user_grammar,
};

#[global_allocator]
static ALLOC: CountingAllocator = CountingAllocator;

type TestRes = Result<(), Box<dyn Error>>;

const RUNS: usize = 5;

fn assert_linear_report(report: &ScalingReport) -> TestRes {
    eprintln!(
        "{}: work={:.2}x ({}->{}) bytes={:?} ({}->{}) metric={:?}",
        report.name,
        report.work_ratio,
        report.work_small,
        report.work_large,
        report.bytes_ratio,
        report.bytes_small,
        report.bytes_large,
        report.metric,
    );
    report.assert_work(WorkExpectation::Linear { min_ratio: 4.0 })?;
    assert!(
        report.work_ratio <= PREFERRED_RATIO,
        "{} work {:.2}x",
        report.name,
        report.work_ratio
    );
    report.assert_bytes(BytesExpectation::MustAllocate)?;
    let br = report
        .bytes_ratio
        .ok_or("expected measurable bytes ratio")?;
    assert!(br <= PREFERRED_RATIO, "{} bytes {:.2}x", report.name, br);
    Ok(())
}

fn build_wide_json(n: usize) -> String {
    let mut out = String::with_capacity(n * 44 + 4);
    out.push('[');
    for i in 0..n {
        if i > 0 {
            out.push(',');
        }
        let num = 1_000 + i;
        let _ = write!(
            out,
            r#"{{"k{i:04}":{num},"v":[true,false,null],"s":"item {i:04}"}}"#
        );
    }
    out.push(']');
    out
}

fn build_deep_json(depth: usize) -> String {
    let mut out = String::with_capacity(depth * 2 + 2);
    for _ in 0..depth {
        out.push('[');
    }
    out.push('0');
    for _ in 0..depth {
        out.push(']');
    }
    out
}

fn build_lr_sum(n: usize) -> String {
    let mut out = String::with_capacity(n * 4);
    out.push('1');
    for i in 1..n {
        out.push(if i % 2 == 0 { '+' } else { '-' });
        let _ = write!(out, "{}", (i % 9) + 1);
    }
    out
}

fn build_mixed_recovery_stream(n: usize) -> String {
    let mut out = String::with_capacity(n * 24);
    for i in 0..n {
        let num = 1_000 + i;
        if i % 3 == 0 {
            let _ = writeln!(out, r#"{{"a": {num},}}"#);
        } else {
            let _ = writeln!(out, r#"{{"a": {num}, "b": [1, true]}}"#);
        }
    }
    out
}

fn run_roundtrip_scaling(
    name: &str,
    g: &CompiledUserGrammar,
    root: &str,
    small_n: usize,
    build: impl Fn(usize) -> String,
) -> TestRes {
    let probe = build(small_n);
    assert_eq!(g.serialize_text(&g.parse_text(root, &probe)?)?, probe);
    let report = check_scaling(name, small_n, RUNS, build, |src| {
        let doc = g.parse_text(root, black_box(src.as_str())).ok()?;
        let printed = g.serialize_text(&doc).ok()?;
        Some((doc, printed))
    })?;
    assert_linear_report(&report)
}

#[test]
fn json_parse_and_print_wide_linear_scaling() -> TestRes {
    let json = compile_corpus_json_grammar()?;
    run_roundtrip_scaling(
        "user_grammar_json_wide_roundtrip",
        &json,
        "Json",
        64,
        build_wide_json,
    )
}

#[test]
fn json_deep_nesting_linear_scaling() -> TestRes {
    let json = compile_corpus_json_grammar()?;
    run_roundtrip_scaling(
        "user_grammar_json_deep_nesting",
        &json,
        "Json",
        500,
        build_deep_json,
    )
}

#[test]
fn squirrel_lr_expr_linear_scaling() -> TestRes {
    let src = "type Num = Utf8String matching grammar { digit+ };\n\
        struct AddExpr grammar { lhs: Expr \"+\" rhs: Atom }\n\
        struct SubExpr grammar { lhs: Expr \"-\" rhs: Atom }\n\
        struct Atom grammar { n: Num }\n\
        type Expr = AddExpr | SubExpr | Atom;";
    let compiled = CompiledUserGrammar::compile(&parse_user_grammar_spec(src)?)?;
    run_roundtrip_scaling(
        "user_grammar_squirrel_lr_roundtrip",
        &compiled,
        "Expr",
        128,
        build_lr_sum,
    )
}

#[test]
fn error_recovery_stream_linear_scaling() -> TestRes {
    let json = compile_corpus_json_grammar()?;
    let probe = build_mixed_recovery_stream(64);
    assert_eq!(
        json.parse_text_recovering("Json", &probe, b'\n')?
            .records
            .len(),
        64
    );
    let report = check_scaling(
        "user_grammar_recovery_stream",
        64,
        RUNS,
        build_mixed_recovery_stream,
        |inp| {
            json.parse_text_recovering("Json", black_box(inp.as_str()), b'\n')
                .ok()
        },
    )?;
    assert_linear_report(&report)
}

#[test]
fn binary_length_valid_o1_zero_alloc_scaling() -> TestRes {
    let src = "struct Elem grammar { v: u32 with endian(#little) }\n\
        struct Frame grammar { count: u32 with endian(#big) items: Elem* with length(count) }";
    let g = CompiledUserGrammar::compile(&parse_user_grammar_spec(src)?)?;
    let report = check_scaling(
        "user_grammar_binary_length_o1_zero_alloc",
        1_024,
        RUNS,
        |n| {
            let mut buf = Vec::with_capacity(4 + n * 4);
            buf.extend_from_slice(&(u32::try_from(n).unwrap_or(u32::MAX)).to_be_bytes());
            buf.resize(4 + n * 4, 0x11);
            buf
        },
        |buf| {
            let mut total = 0usize;
            for _ in 0..256 {
                total = total.wrapping_add(g.validate_bytes("Frame", black_box(buf)).unwrap_or(0));
            }
            black_box(total)
        },
    )?;
    report.assert_work(WorkExpectation::Sublinear { max_ratio: 1.5 })?;
    report.assert_bytes(BytesExpectation::ExpectZero)?;
    Ok(())
}

#[test]
fn binary_tagged_union_ologk_zero_alloc_scaling() -> TestRes {
    let build_tagged = |k: usize| -> Result<CompiledUserGrammar, Box<dyn Error>> {
        let arms = vec!["u8"; k].join(" | ");
        let tags: Vec<String> = (0..k).map(|i| ((i as i64) * 3 + 1).to_string()).collect();
        let src = format!(
            "struct Pkt grammar {{ tag: u16 with endian(#big) body: ({arms}) with tagged(tag, {}) }}",
            tags.join(", ")
        );
        Ok(CompiledUserGrammar::compile(&parse_user_grammar_spec(
            &src,
        )?)?)
    };
    let (g_small, g_large) = (build_tagged(16)?, build_tagged(128)?);
    let report = check_scaling(
        "user_grammar_binary_tagged_ologk",
        16,
        RUNS,
        |n| n,
        |&n| {
            let g = if n == 16 { &g_small } else { &g_large };
            let mut acc = 0u32;
            for i in 0..512usize {
                let tag = ((i % n) as i64) * 3 + 1;
                acc = acc.wrapping_add(
                    g.lookup_tagged_alt("Pkt", "body", black_box(tag))
                        .unwrap_or(0),
                );
            }
            black_box(acc)
        },
    )?;
    report.assert_work(WorkExpectation::Sublinear { max_ratio: 2.0 })?;
    report.assert_bytes(BytesExpectation::ExpectZero)?;
    Ok(())
}

#[test]
fn packrat_zero_or_more_backtracking_linear_scaling() -> TestRes {
    let src = "struct A grammar { \"(\" e: Exp \"+\" }\n\
        struct B grammar { \"(\" e: Exp \"-\" }\n\
        struct Wrap grammar { xs: A* b: B }\n\
        struct Zero grammar { \"0\" }\n\
        type Exp = Wrap | Zero;";
    let compiled = CompiledUserGrammar::compile(&parse_user_grammar_spec(src)?)?;
    let build_input = |n: usize| format!("{}0{}", "(".repeat(n), "-".repeat(n));
    let (doc, stats) = compiled.parse_text_with_stats("Exp", &build_input(32))?;
    let printed = compiled.serialize_text(&doc)?;
    assert!(zed_syntax::user_grammar::documents_equal(
        &doc,
        &compiled.parse_text("Exp", &printed)?
    ));
    assert!(stats.cache_hits > 0);
    let report = check_scaling(
        "user_grammar_packrat_repeat_memo_linear",
        64,
        RUNS,
        build_input,
        |inp| compiled.parse_text("Exp", black_box(inp.as_str())).ok(),
    )?;
    assert_linear_report(&report)
}

#[test]
fn negative_controls_prove_every_scaling_and_bytes_check_can_fail() -> TestRes {
    let quad = check_scaling(
        "neg_quadratic",
        64,
        RUNS,
        |n| n,
        |&n| {
            let mut acc = 0u64;
            for i in 0..n {
                for j in 0..n {
                    acc = acc.wrapping_add(black_box((i ^ j) as u64));
                }
            }
            black_box(acc)
        },
    );
    assert!(matches!(quad, Err(BenchError::WorkLimitExceeded { .. })));
    let constant = check_scaling(
        "neg_const_as_linear",
        64,
        RUNS,
        |n| n,
        |_| {
            let mut acc = 0u64;
            for i in 0..1_000u64 {
                acc = acc.wrapping_add(black_box(i));
            }
            black_box(acc)
        },
    )?;
    assert!(
        constant
            .assert_work(WorkExpectation::Linear { min_ratio: 4.0 })
            .is_err()
    );
    let linear = check_scaling(
        "neg_linear_as_sublinear",
        1_000,
        RUNS,
        |n| n,
        |&n| {
            let mut acc = 0u64;
            for i in 0..n {
                acc = acc.wrapping_add(black_box(i as u64));
            }
            black_box(acc)
        },
    )?;
    assert!(
        linear
            .assert_work(WorkExpectation::Sublinear { max_ratio: 1.5 })
            .is_err()
    );
    assert!(linear.assert_bytes(BytesExpectation::MustAllocate).is_err());
    let alloc_rep = check_scaling(
        "neg_alloc_as_zero",
        64,
        RUNS,
        |n| n,
        |&n| (0..n as u64).map(black_box).collect::<Vec<u64>>(),
    )?;
    assert!(
        alloc_rep
            .assert_bytes(BytesExpectation::ExpectZero)
            .is_err()
    );
    Ok(())
}

fn build_rule_chain_spec(n: usize, reverse: bool) -> Option<UserGrammarSpec> {
    let half = (n / 2).max(2);
    let mut decls = Vec::with_capacity(half * 2 + 1);
    decls.push(String::from("struct Root grammar { a: R0 \";\" }\n"));
    for i in 0..half {
        let body = if i + 1 < half {
            format!("R{}", i + 1)
        } else {
            String::from("T0")
        };
        decls.push(format!("struct R{i} grammar {{ x: {body} }}\n"));
    }
    for i in 0..half {
        let body = if i + 1 < half {
            format!("T{}", i + 1)
        } else {
            String::from("digit+")
        };
        decls.push(format!(
            "type T{i} = Utf8String matching grammar {{ {body} }};\n"
        ));
    }
    if reverse {
        decls.reverse();
    }
    parse_user_grammar_spec(&decls.concat()).ok()
}

fn build_r5_verify_spec(kind: u8, n: usize) -> Option<UserGrammarSpec> {
    let mut s = String::new();
    match kind {
        0 | 1 => {
            s.push_str("struct Root grammar { r: S1 }\nstruct A1 grammar { \"b\" q: S1? \"!\" }\n");
            let q = if kind == 1 { "?" } else { "" };
            for i in 1..=n {
                let tail = if i < n {
                    format!(" y: S{}? \".\"", i + 1)
                } else {
                    String::new()
                };
                let sep = if kind == 1 && i == n { "#" } else { ";" };
                let _ = writeln!(
                    s,
                    "struct S{i} grammar {{ \"s\" x: A{i}? \"{sep}\"{tail} }}"
                );
                if i >= 2 {
                    let _ = writeln!(s, "struct A{i} grammar {{ \"a\" p: A{}{q} }}", i - 1);
                }
            }
        }
        2 => {
            let alts: Vec<String> = (0..n).map(|i| format!("\"k{i:05}\"")).collect();
            let _ = writeln!(
                s,
                "type T = Utf8String matching grammar {{ {} }};\nstruct Root grammar {{ t: T }}",
                alts.join(" | ")
            );
        }
        3 => {
            for i in 0..n {
                let _ = writeln!(s, "struct V{i} grammar {{ \"k{i:05}\" x: int }}");
            }
            let alts: Vec<String> = (0..n).map(|i| format!("V{i}")).collect();
            let _ = writeln!(
                s,
                "type U = {};\nstruct Root grammar {{ u: U \";\" }}",
                alts.join(" | ")
            );
        }
        4 => {
            let _ = writeln!(s, "struct S grammar {{ \"x\" {}\"y\" }}", "\"\" ".repeat(n));
        }
        5 => {
            for i in 0..n {
                let _ = writeln!(
                    s,
                    "struct In{i} grammar {{ \"(\" x: int \")\" }}\n\
                     struct ArmA{i} grammar {{ p: In{i} \"+\" }}\n\
                     struct ArmB{i} grammar {{ p: In{i} \"-\" }}\n\
                     struct C{i} grammar {{ a: ArmA{i} | b: ArmB{i} with alt(w) }}"
                );
            }
        }
        _ => {
            s.push_str("type Num = Utf8String matching grammar { digit+ };\n\
                struct Add grammar { l: E \"+\" r: Num }\nstruct Base grammar { n: Num }\ntype E = Add | Base;\n");
            for i in 0..n {
                let _ = writeln!(
                    s,
                    "struct ArmA{i} grammar {{ e: E \";\" }}\n\
                     struct ArmB{i} grammar {{ e: E \":\" }}\n\
                     struct C{i} grammar {{ a: ArmA{i} | b: ArmB{i} with alt(w) }}"
                );
            }
        }
    }
    parse_user_grammar_spec(&s).ok()
}

#[test]
fn verify_rule_chain_and_r5_shapes_linear_scaling() -> TestRes {
    for (name, reverse) in [
        ("user_grammar_verify_rule_chain_forward_128_to_1024", false),
        ("user_grammar_verify_rule_chain_reverse_128_to_1024", true),
    ] {
        let probe = build_rule_chain_spec(32, reverse).ok_or("chain spec parse failed")?;
        assert!(verify_user_grammar(&probe).is_ok());
        let report = check_scaling(
            name,
            128,
            RUNS,
            |n| build_rule_chain_spec(n, reverse),
            |s| {
                s.as_ref()
                    .and_then(|sp| verify_user_grammar(black_box(sp)).ok())
            },
        )?;
        assert_linear_report(&report)?;
    }
    for (kind, small_n, name) in [
        (0u8, 128usize, "user_grammar_verify_cyc_prod_128_to_1024"),
        (1, 128, "user_grammar_verify_cyc_follow_128_to_1024"),
        (2, 128, "user_grammar_verify_wide_tok_choice_128_to_1024"),
        (3, 128, "user_grammar_verify_wide_union_128_to_1024"),
        (4, 256, "user_grammar_verify_empty_lits_256_to_2048"),
        (5, 128, "user_grammar_verify_pf_alloc_128_to_1024"),
        (6, 128, "user_grammar_verify_lr_delim_128_to_1024"),
    ] {
        let probe = build_r5_verify_spec(kind, 16).ok_or("r5 probe parse failed")?;
        assert!(
            verify_user_grammar(&probe).is_ok(),
            "{name} probe must verify"
        );
        let rep = check_scaling(
            name,
            small_n,
            3,
            |n| build_r5_verify_spec(kind, n),
            |s| {
                s.as_ref()
                    .and_then(|sp| verify_user_grammar(black_box(sp)).ok())
            },
        )?;
        assert_linear_report(&rep)?;
    }
    Ok(())
}
