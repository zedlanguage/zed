//! Regression and hardware-PMU scaling tests for:
//! - `CHK-T-01`: loop generator & `initial` state shadowing in descent facts.
//! - `CHK-T-02`: excluding `f64`/`f32`/`rat` from integer UTvPI descent.
//! - `CHK-T-03`: zero-arg UFCS `Field`/`SafeField` calls in cost derivation & SCC.
//! - `CHK-I-B-1`: nested container `where` refinements & first-class escape checks.
//! - `CHK-S-06`: `@cryptosafe` secret propagation through `type` aliases & `struct` fields.
//! - `CHK-S-07`: `@cryptosafe` primed loop state (`s' = secret`) propagation.
//! - `CHK-S-10`: inbound network/process/stdin port reads tainted as `#external`.

#![forbid(unsafe_code)]

use std::error::Error;
use std::fmt::Write as _;

use zed_benchkit::{
    BenchError, BytesExpectation, CountingAllocator, PREFERRED_RATIO, ScalingReport,
    WorkExpectation, black_box, check_scaling,
};
use zed_check::cost_check::{CostCheckConfig, E_COST_CLAIM_EXCEEDED, check_unit_cost_plan};
use zed_check::effects::{E_CRYPTOSAFE_SECRET_INDEX, E_CRYPTOSAFE_SECRET_LOOP};
use zed_check::taint::{E_TAINT_PARAM_VIOLATION, check_typed_unit_taint};
use zed_check::{
    CheckConfig, E_TOTAL_UNPROVED_TERMINATION, E_WHERE_REFINEMENT_UNPROVED,
    check_module_source_with_config, standard_prelude_with_collections,
};
use zed_intern::Interner;
use zed_resolve::resolve_unit;
use zed_span::FileId;
use zed_syntax::{SyntaxMode, parse_module_with_mode};

#[global_allocator]
static ALLOC: CountingAllocator = CountingAllocator;

type TestRes = Result<(), Box<dyn Error>>;

type CheckOut = (
    zed_syntax::ParseOutput,
    zed_resolve::ResolvedUnit,
    zed_check::TypedUnit,
    Interner,
);
fn check_src(src: &str) -> CheckOut {
    let mut interner = Interner::new();
    let (parsed, resolved, typed) =
        check_module_source_with_config(FileId(0), src, &mut interner, CheckConfig::UNIFORM_BLOCKS);
    assert!(
        parsed.errors.is_empty(),
        "parse errors: {:?}",
        parsed.errors
    );
    (parsed, resolved, typed, interner)
}

fn diag_codes(typed: &zed_check::TypedUnit) -> Vec<&'static str> {
    typed.diags.as_slice().iter().map(|d| d.code.0).collect()
}

#[test]
fn chk_t01_loop_generator_and_initial_shadowing_blocks_stale_descent() -> TestRes {
    let bad_gen = r#"
@total
f(n: int) -> int {
    if n <= 0 { return 0; };
    local k = n - 1;
    local xs = for k in [n, n + 1] { f(k) };
    xs::len
}
"#;
    let (_, _, typed_gen, _) = check_src(bad_gen);
    assert!(
        diag_codes(&typed_gen).contains(&E_TOTAL_UNPROVED_TERMINATION),
        "expected E_TOTAL_UNPROVED_TERMINATION on shadowed loop generator, got: {:?}",
        diag_codes(&typed_gen)
    );
    let bad_init = r#"
@total
f(n: int) -> int {
    if n <= 0 { return 0; };
    local k = n - 1;
    local res = loop i { initial k = n; while i < 2; k' = f(k) + 1; };
    res.k
}
"#;
    let (_, _, typed_init, _) = check_src(bad_init);
    assert!(
        diag_codes(&typed_init).contains(&E_TOTAL_UNPROVED_TERMINATION),
        "expected E_TOTAL_UNPROVED_TERMINATION on shadowed initial var, got: {:?}",
        diag_codes(&typed_init)
    );
    let ok_src = r#"
@total
f(n: int) -> int {
    if n <= 0 { return 0; };
    local k = n - 1;
    local xs = for i in [0, 1] { f(k) };
    xs::len
}
"#;
    let (_, _, typed_ok, _) = check_src(ok_src);
    assert!(
        diag_codes(&typed_ok).is_empty(),
        "got: {:?}",
        diag_codes(&typed_ok)
    );
    Ok(())
}

#[test]
fn chk_t02_float_and_rat_excluded_from_int_utvpi_descent() -> TestRes {
    let bad_f64 = r#"
@total
loop_f64(x: f64) -> f64 = if x <= 0.0 { 0.0 } else { loop_f64(x - 1.0) };
"#;
    let (_, _, typed_f64, _) = check_src(bad_f64);
    assert!(
        diag_codes(&typed_f64).contains(&E_TOTAL_UNPROVED_TERMINATION),
        "expected E_TOTAL_UNPROVED_TERMINATION on f64 recursion, got: {:?}",
        diag_codes(&typed_f64)
    );
    let bad_rat = r#"
@total
loop_rat(x: rat) -> rat = if x <= 0 { 0 } else { loop_rat(x - 1) };
"#;
    let (_, _, typed_rat, _) = check_src(bad_rat);
    assert!(
        diag_codes(&typed_rat).contains(&E_TOTAL_UNPROVED_TERMINATION),
        "expected E_TOTAL_UNPROVED_TERMINATION on rat recursion, got: {:?}",
        diag_codes(&typed_rat)
    );
    let ok_int = r#"
@total
loop_int(x: int) -> int = if x <= 0 { 0 } else { loop_int(x - 1) };
"#;
    let (_, _, typed_int, _) = check_src(ok_int);
    assert!(
        diag_codes(&typed_int).is_empty(),
        "got: {:?}",
        diag_codes(&typed_int)
    );
    Ok(())
}

#[test]
fn chk_t03_zero_arg_ufcs_field_calls_counted_in_cost_and_scc() -> TestRes {
    let src = r#"
@cost(O(n))
linear_work(xs: [int]) -> [int] = for x in xs { x + 1 };

@cost(O(1))
bad_claim(xs: [int]) -> [int] = xs.linear_work;
"#;
    let mut interner = Interner::new();
    let parsed = parse_module_with_mode(FileId(0), src, &mut interner, SyntaxMode::Legacy);
    assert!(
        parsed.errors.is_empty(),
        "parse errors: {:?}",
        parsed.errors
    );
    let prelude = standard_prelude_with_collections(&mut interner);
    let resolved = resolve_unit(&parsed.arena, &parsed.top_decls, &interner, &prelude);
    let plan = check_unit_cost_plan(
        &parsed.arena,
        &parsed.top_decls,
        &resolved,
        &interner,
        CostCheckConfig::default(),
    );
    assert!(
        plan.refusals
            .iter()
            .any(|d| d.code() == E_COST_CLAIM_EXCEEDED),
        "expected E_COST_CLAIM_EXCEEDED for zero-arg UFCS field call, got: {:?}",
        plan.refusals
    );
    let rec_src = r#"
@cost(O(1))
bad_rec(n: int) -> int = if n <= 0 { 0 } else { (n - 1).bad_rec };
"#;
    let mut i2 = Interner::new();
    let p2 = parse_module_with_mode(FileId(0), rec_src, &mut i2, SyntaxMode::Legacy);
    assert!(p2.errors.is_empty(), "parse errors: {:?}", p2.errors);
    let pre2 = standard_prelude_with_collections(&mut i2);
    let r2 = resolve_unit(&p2.arena, &p2.top_decls, &i2, &pre2);
    let plan2 = check_unit_cost_plan(
        &p2.arena,
        &p2.top_decls,
        &r2,
        &i2,
        CostCheckConfig::default(),
    );
    assert!(
        !plan2.refusals.is_empty(),
        "expected cost refusal for self-recursive zero-arg UFCS field call"
    );
    Ok(())
}

#[test]
fn chk_ib1_nested_container_where_and_first_class_fn_escape() -> TestRes {
    let escape_cases = [
        r#"
type NonEmpty = (s: Utf8String where !s.contains("\n"));
need_pos(x: NonEmpty) -> Utf8String = x;
g = need_pos;
"#,
        r#"
type NonEmpty = (s: Utf8String where !s.contains("\n"));
need_pos(x: NonEmpty) -> Utf8String = x;
f() -> Utf8String {
    local g = need_pos; g("a\nb")
}
"#,
        r#"
type NonEmpty = (s: Utf8String where !s.contains("\n"));
need_pos(x: NonEmpty) -> Utf8String = x;
ret_fn() -> (Utf8String) -> Utf8String = need_pos;
"#,
        r#"
type NonEmpty = (s: Utf8String where !s.contains("\n"));
need_pos(x: NonEmpty) -> Utf8String = x;
apply(h: (Utf8String) -> Utf8String, v: Utf8String) -> Utf8String = h(v);
bad() -> Utf8String = apply(need_pos, "a\nb");
"#,
        r#"
type NonEmpty = (s: Utf8String where !s.contains("\n"));
need_pos(x: NonEmpty) -> Utf8String = x;
bad_map() -> [Utf8String] = ["a\nb"].map(need_pos);
"#,
    ];
    for (idx, src) in escape_cases.iter().enumerate() {
        let (_, _, typed, _) = check_src(src);
        assert!(
            diag_codes(&typed).contains(&E_WHERE_REFINEMENT_UNPROVED),
            "case {idx} should reject refined fn escape, got: {:?}",
            diag_codes(&typed)
        );
    }
    let bad_arr = r#"
type RawLine = (s: Utf8String where !s.contains("\n"));
need_lines(xs: [RawLine]) -> int = xs::len;
bad() -> int = need_lines(["ok", "bad\nline"]);
"#;
    let (_, _, typed_arr, _) = check_src(bad_arr);
    assert!(
        diag_codes(&typed_arr).contains(&E_WHERE_REFINEMENT_UNPROVED),
        "expected E_WHERE_REFINEMENT_UNPROVED on array element, got: {:?}",
        diag_codes(&typed_arr)
    );
    let ok_arr = r#"
type RawLine = (s: Utf8String where !s.contains("\n"));
need_lines(xs: [RawLine]) -> int = xs::len;
good() -> int = need_lines(["alpha", "beta"]);
"#;
    let (_, _, typed_ok_arr, _) = check_src(ok_arr);
    assert!(
        diag_codes(&typed_ok_arr).is_empty(),
        "got: {:?}",
        diag_codes(&typed_ok_arr)
    );
    let bad_set = r#"
type RawLine = (s: Utf8String where !s.contains("\n"));
need_set(xs: Set(RawLine)) -> int = xs::card;
bad() -> int = need_set({ "ok", "bad\nline" });
"#;
    let (_, _, typed_set, _) = check_src(bad_set);
    assert!(
        diag_codes(&typed_set).contains(&E_WHERE_REFINEMENT_UNPROVED),
        "expected E_WHERE_REFINEMENT_UNPROVED on set element, got: {:?}",
        diag_codes(&typed_set)
    );
    let ok_set = r#"
type RawLine = (s: Utf8String where !s.contains("\n"));
need_set(xs: Set(RawLine)) -> int = xs::card;
good() -> int = need_set({ "alpha", "beta" });
"#;
    let (_, _, typed_ok_set, _) = check_src(ok_set);
    assert!(
        diag_codes(&typed_ok_set).is_empty(),
        "got: {:?}",
        diag_codes(&typed_ok_set)
    );
    let bad_tup = r#"
type RawLine = (s: Utf8String where !s.contains("\n"));
type Tag = (s: Utf8String where s.startsWith("ok"));
need_pair(p: (RawLine, Tag)) -> Utf8String = match p { (a, _) -> a };
bad() -> Utf8String = need_pair(("clean", "nope"));
"#;
    let (_, _, typed_tup, _) = check_src(bad_tup);
    assert!(
        diag_codes(&typed_tup).contains(&E_WHERE_REFINEMENT_UNPROVED),
        "expected E_WHERE_REFINEMENT_UNPROVED on tuple element, got: {:?}",
        diag_codes(&typed_tup)
    );
    let ok_tup = r#"
type RawLine = (s: Utf8String where !s.contains("\n"));
type Tag = (s: Utf8String where s.startsWith("ok"));
need_pair(p: (RawLine, Tag)) -> Utf8String = match p { (a, _) -> a };
good() -> Utf8String = need_pair(("clean", "ok_tag"));
"#;
    let (_, _, typed_ok_tup, _) = check_src(ok_tup);
    assert!(
        diag_codes(&typed_ok_tup).is_empty(),
        "got: {:?}",
        diag_codes(&typed_ok_tup)
    );
    Ok(())
}

#[test]
fn chk_s06_s07_cryptosafe_alias_struct_and_primed_loop_secret() -> TestRes {
    // CHK-S-06: `#secret` through `type` alias.
    let alias_src = r#"
type SecretWord = int with taint(#secret);

@cryptosafe
leak_alias(k: SecretWord, table: [int]) -> int {
    table[bitAnd(k, 3)] else #outOfBounds -> 0
}
"#;
    let (_, _, typed_alias, _) = check_src(alias_src);
    assert!(
        diag_codes(&typed_alias).contains(&E_CRYPTOSAFE_SECRET_INDEX),
        "expected E_CRYPTOSAFE_SECRET_INDEX via type alias, got: {:?}",
        diag_codes(&typed_alias)
    );
    // CHK-S-06: `#secret` through `struct` field.
    let struct_src = r#"
struct KeyBox { raw: int with taint(#secret), }

@cryptosafe
leak_struct(b: KeyBox, table: [int]) -> int {
    table[bitAnd(b.raw, 3)] else #outOfBounds -> 0
}
"#;
    let (_, _, typed_struct, _) = check_src(struct_src);
    assert!(
        diag_codes(&typed_struct).contains(&E_CRYPTOSAFE_SECRET_INDEX),
        "expected E_CRYPTOSAFE_SECRET_INDEX via struct field, got: {:?}",
        diag_codes(&typed_struct)
    );
    // CHK-S-07: `#secret` flowing into `initial` loop state via primed binding `s' = secret`.
    let primed_src = r#"
@cryptosafe
leak_primed(secret: int with taint(#secret)) -> int {
    loop i { initial s = 0; while i < 4 && s == 0; s' = bitAnd(secret, 1); }.s
}
"#;
    let (_, _, typed_primed, _) = check_src(primed_src);
    assert!(
        diag_codes(&typed_primed).contains(&E_CRYPTOSAFE_SECRET_LOOP),
        "expected E_CRYPTOSAFE_SECRET_LOOP on primed loop state, got: {:?}",
        diag_codes(&typed_primed)
    );
    Ok(())
}

#[test]
fn chk_s10_inbound_network_process_stdin_tainted_external() -> TestRes {
    let src = r#"
sink(clean: int with taint(#clean)) -> int = clean;

@foreign
recv: (int) -> int;

net_p = 0 with net();

handle() -> int {
    sink(recv(net_p))
}
"#;
    let (parsed, resolved, typed, interner) = check_src(src);
    let table = check_typed_unit_taint(
        &parsed.arena,
        &parsed.top_decls,
        &resolved,
        &typed,
        &interner,
    );
    assert!(
        table
            .diags
            .as_slice()
            .iter()
            .any(|d| d.code == E_TAINT_PARAM_VIOLATION),
        "expected E_TAINT_PARAM_VIOLATION for recv(net_p) -> clean sink, got: {:?}",
        table.diags.as_slice()
    );
    Ok(())
}

fn build_scaling_src(n: usize) -> String {
    let mut s = String::with_capacity(n * 240);
    s.push_str("type SecInt = int with taint(#secret);\n");
    s.push_str("struct SecBox { raw: SecInt, }\n");
    s.push_str("type Even = (x: int where x mod 2 == 0);\n");
    for i in 0..n {
        let _ = writeln!(
            s,
            "fn_{i}(x: Even) -> int {{\n\
             \tif x <= 0 {{ return 0; }};\n\
             \tlocal r = loop j {{\n\
             \t\tinitial a = 0;\n\
             \t\twhile j < 2;\n\
             \t\ta' = a + j;\n\
             \t}};\n\
             \tr.a + x\n\
             }}\n\
             @cryptosafe\n\
             cs_{i}(b: SecBox) -> int = bitAnd(b.raw, 255);"
        );
    }
    s
}

fn assert_linear(rep: &ScalingReport) -> TestRes {
    rep.assert_work(WorkExpectation::Linear { min_ratio: 4.0 })?;
    rep.assert_bytes(BytesExpectation::MustAllocate)?;
    if rep.work_ratio > PREFERRED_RATIO {
        return Err(format!(
            "{} work ratio {:.2}x exceeded preferred {:.1}x",
            rep.name, rep.work_ratio, PREFERRED_RATIO
        )
        .into());
    }
    if let Some(br) = rep.bytes_ratio
        && br > PREFERRED_RATIO
    {
        return Err(format!(
            "{} bytes ratio {:.2}x exceeded preferred {:.1}x",
            rep.name, br, PREFERRED_RATIO
        )
        .into());
    }
    Ok(())
}

#[test]
fn pmu_scaling_1x_to_8x_and_quadratic_negative_control() -> TestRes {
    let rep = check_scaling(
        "audit_term_where_sec_check_unit",
        8,
        2,
        build_scaling_src,
        |src| {
            let mut interner = Interner::new();
            let (p, _r, typed) = check_module_source_with_config(
                FileId(0),
                src,
                &mut interner,
                CheckConfig::UNIFORM_BLOCKS,
            );
            assert!(p.errors.is_empty(), "parse errors: {:?}", p.errors);
            black_box(typed.diags.as_slice().len())
        },
    )?;
    eprintln!(
        "[PMU] {} metric={:?} work={:.2}x ({}->{}) bytes={:?} ({}->{})",
        rep.name,
        rep.metric,
        rep.work_ratio,
        rep.work_small,
        rep.work_large,
        rep.bytes_ratio,
        rep.bytes_small,
        rep.bytes_large
    );
    assert_linear(&rep)?;
    let quad_res = check_scaling(
        "audit_quadratic_negative_control",
        128,
        2,
        |n| n,
        |&n| {
            let mut acc = 0u64;
            for i in 0u64..n as u64 {
                for j in 0u64..n as u64 {
                    acc = acc.wrapping_add(black_box(i ^ j));
                }
            }
            black_box(acc)
        },
    );
    match quad_res {
        Err(BenchError::WorkLimitExceeded { ratio, .. }) => {
            eprintln!("[PMU] quadratic negative control rejected at {ratio:.2}x");
            Ok(())
        }
        Ok(r) => Err(format!("quadratic negative control passed at {:.2}x", r.work_ratio).into()),
        Err(other) => Err(other.into()),
    }
}
