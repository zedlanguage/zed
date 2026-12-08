//! Regression and mutation-kill suite for `R6-R8-W1` clusters `U1`, `U2`, `U3`,
//! and `U6` (`@erased`, `callLocation`, lexical struct scoping, and `#1077`
//! kills `M01`, `M06`, `M07`).

#![forbid(unsafe_code)]

use std::error::Error;

use zed_check::erased::{
    E_ERASED_IMPURE_EXPR, E_ERASED_RUNTIME_READ, ErasedUnitReport, check_unit_erased,
};
use zed_check::obligations::{
    CheckBuildPolicy, E_CALL_LOCATION_ESCAPE, ObligationsReport, check_unit_obligations,
    semantic_ast_digest_erasing_call_location,
};
use zed_check::{CheckConfig, check_module_source_with_config};
use zed_hash::Digest;
use zed_intern::Interner;
use zed_span::FileId;
use zed_syntax::parse_module;

type TestRes = Result<(), Box<dyn Error>>;

const HDR: &str = r#"
impure_helper() -> int = { out <- 1; 1 };
pure_helper() -> int = 1;
run(f: () -> int) -> int = f();
"#;

fn assert_type_valid(label: &str, src: &str) {
    let mut interner = Interner::new();
    let (parsed, resolved, typed) =
        check_module_source_with_config(FileId(0), src, &mut interner, CheckConfig::UNIFORM_BLOCKS);
    assert!(
        parsed.errors.is_empty(),
        "[{label}] parse: {:?}",
        parsed.errors
    );
    assert!(
        resolved.errors.is_empty(),
        "[{label}] resolve: {:?}",
        resolved.errors
    );
    assert!(
        typed.diags.as_slice().is_empty(),
        "[{label}] typecheck: {:?}",
        typed.diags
    );
}

fn check_erased_src(src: &str) -> ErasedUnitReport {
    let mut interner = Interner::new();
    let parsed = parse_module(FileId(0), src, &mut interner);
    assert!(parsed.errors.is_empty(), "parse: {:?}", parsed.errors);
    check_unit_erased(&parsed.arena, &parsed.top_decls, &interner)
}

fn check_oblig_src(src: &str) -> ObligationsReport {
    let mut interner = Interner::new();
    let parsed = parse_module(FileId(0), src, &mut interner);
    assert!(parsed.errors.is_empty(), "parse: {:?}", parsed.errors);
    check_unit_obligations(
        &parsed.arena,
        &parsed.top_decls,
        &interner,
        Some(src),
        CheckBuildPolicy::DEFAULT,
    )
}

fn digest_src(src: &str) -> Digest {
    let mut interner = Interner::new();
    let parsed = parse_module(FileId(0), src, &mut interner);
    assert!(parsed.errors.is_empty(), "parse: {:?}", parsed.errors);
    semantic_ast_digest_erasing_call_location(&parsed.arena, &parsed.top_decls, &interner)
}

fn count_erased(rep: &ErasedUnitReport, code: &str) -> usize {
    rep.refusals.iter().filter(|r| r.code() == code).count()
}

fn count_oblig(rep: &ObligationsReport, code: &str) -> usize {
    rep.diagnostics
        .iter()
        .filter(|d| d.code.as_str() == code)
        .count()
}

#[test]
fn r6_r8_u1_lexical_block_struct_scoping_erased_and_call_loc() -> TestRes {
    // D2 / D2w: inner block or sibling fn local `struct S` MUST NOT leak into outer `Sub { import S }`.
    let d2_clean = format!(
        "{HDR}
struct S {{ v: int = pure_helper() }}
main() -> int = {{
    local a = {{ struct S {{ v: int = impure_helper() }} 0 }};
    struct Sub {{ import S, k: int = 0 }}
    @erased local _g = Sub();
    a
}};
"
    );
    assert_type_valid("u1_d2_clean", &d2_clean);
    assert_eq!(
        count_erased(&check_erased_src(&d2_clean), E_ERASED_IMPURE_EXPR),
        0
    );

    let d2w_impure_top = format!(
        "{HDR}
struct S {{ v: int = impure_helper() }}
other() -> int = {{ struct S {{ v: int = pure_helper() }} 0 }};
main() -> int = {{
    struct Sub {{ import S, k: int = 0 }}
    @erased local _g = Sub().v;
    other()
}};
"
    );
    assert_type_valid("u1_d2w_impure_top", &d2w_impure_top);
    assert!(count_erased(&check_erased_src(&d2w_impure_top), E_ERASED_IMPURE_EXPR) >= 1);
    Ok(())
}

#[test]
fn r6_r8_u1_sequential_block_struct_scoping_and_override_def_id() -> TestRes {
    // D3 / D3g / P2a / P2b: sequential block-local struct scoping (no block-entry hoisting!).
    for (label, body) in [
        (
            "d3_import_before_local_s",
            "struct S { v: int = impure_helper() }
main() -> int = {
    struct Sub { import S, k: int = 0 }
    struct S { v: int = pure_helper() }
    @erased local _g = Sub();
    0
};",
        ),
        (
            "d3g_ctor_before_local_s",
            "struct S { v: int = impure_helper() }
main() -> int = {
    @erased local _x = S().v;
    struct S { v: int = pure_helper() }
    0
};",
        ),
    ] {
        let src = format!("{HDR}\n{body}\n");
        assert_type_valid(label, &src);
        assert!(
            count_erased(&check_erased_src(&src), E_ERASED_IMPURE_EXPR) >= 1,
            "[{label}] must resolve to top-level impure S before local shadow"
        );
    }

    // OD3 / OD3g: callLocation `@log(...)` digest must NOT erase impure pre-shadow struct default.
    let od3_a = format!(
        "{HDR}
struct S {{ v: int = impure_helper() }}
main(x: int) -> int = {{
    struct Sub {{ import S, k: int = 0 }}
    struct S {{ v: int = pure_helper() }}
    @log(Sub().v) 0;
    x
}};
"
    );
    let od3_b = format!(
        "{HDR}
struct S {{ v: int = impure_helper() }}
main(x: int) -> int = {{
    struct Sub {{ import S, k: int = 0 }}
    struct S {{ v: int = pure_helper() }}
    x
}};
"
    );
    assert_type_valid("u1_od3_a", &od3_a);
    assert_ne!(digest_src(&od3_a), digest_src(&od3_b));

    let od3_diag = format!(
        "{HDR}
struct S {{ v: int = impure_helper() }}
@diagnostic
d() -> int = {{
    local x = S().v;
    struct S {{ v: int = pure_helper() }}
    x
}};
"
    );
    assert_type_valid("u1_od3g_diag", &od3_diag);
    assert!(count_oblig(&check_oblig_src(&od3_diag), E_CALL_LOCATION_ESCAPE) >= 1);

    // P10a: own-field override preserves binder DefId so sibling default `z = x + 10` typechecks cleanly.
    let p10a = "
struct Base { x: int = 1, y: int = x + 1 }
struct Mid { import Base, x: int = 2, z: int = x + 10 }
main() -> int = Mid().z;
";
    assert_type_valid("u1_p10a", p10a);
    Ok(())
}

#[test]
fn r6_r8_u2_lexical_arrow_fields_and_inherited_erased_defaults() -> TestRes {
    // E1: two-level block-local struct arrow field param.
    let e1 = format!(
        "{HDR}
main() -> int = {{
    struct Inner2 {{ cb: () -> int }}
    struct Outer2 {{ b: Inner2 }}
    k(o: Outer2) -> int = {{ @erased local _x = run(o.b.cb); 0 }};
    k(Outer2(b: Inner2(cb: impure_helper)))
}};
"
    );
    assert_type_valid("u2_e1_two_level_block_struct", &e1);
    assert!(count_erased(&check_erased_src(&e1), E_ERASED_IMPURE_EXPR) >= 1);

    // P3a..P3c: same-name pure top struct shadowed by block-local arrow struct,
    // and vice versa (0-FP control when block-local shadows outer arrow struct with pure fields).
    let shadow_arrow = format!(
        "{HDR}
struct Box {{ v: int }}
main() -> int = {{
    struct Box {{ cb: () -> int }}
    struct Wrap {{ inner: Box }}
    k(w: Wrap) -> int = {{ @erased local _x = run(w.inner.cb); 0 }};
    k(Wrap(inner: Box(cb: impure_helper)))
}};
"
    );
    assert_type_valid("u2_shadow_arrow", &shadow_arrow);
    assert!(count_erased(&check_erased_src(&shadow_arrow), E_ERASED_IMPURE_EXPR) >= 1);

    let shadow_pure_ok = format!(
        "{HDR}
struct Box {{ cb: () -> int }}
main() -> int = {{
    struct Box {{ v: int }}
    struct Wrap {{ inner: Box }}
    k(w: Wrap) -> int = {{ @erased local _x = w.inner.v + 1; 0 }};
    k(Wrap(inner: Box(v: 7)))
}};
"
    );
    assert_type_valid("u2_shadow_pure_ok", &shadow_pure_ok);
    assert_eq!(
        count_erased(&check_erased_src(&shadow_pure_ok), E_ERASED_IMPURE_EXPR),
        0
    );
    Ok(())
}

#[test]
fn r6_r8_u2_inherited_erased_defaults() -> TestRes {
    // Inherited default reading `@erased(secret)` field in importing struct `Sub`.
    let inherited_erased = r#"
@erased
secret: int = 0;
@erased
ghost_val() -> int = 999;
struct Base { secret: int = 0, leak: int = secret }
@erased(secret)
struct Sub { import Base }
main() -> int = Sub(secret: ghost_val()).leak;
"#;
    assert_type_valid("u2_inherited_erased", inherited_erased);
    assert!(
        count_erased(&check_erased_src(inherited_erased), E_ERASED_RUNTIME_READ) >= 1,
        "Sub importing Base.leak default reading Sub's @erased(secret) MUST emit E_ERASED_RUNTIME_READ"
    );

    let inherited_erased_ok = r#"
@erased
secret: int = 0;
pub_v: int = 1;
struct Base { pub_v: int = 1, clean: int = pub_v + 1 }
@erased(secret)
struct Sub { import Base, secret: int = 0 }
main() -> int = Sub().clean;
"#;
    assert_type_valid("u2_inherited_erased_ok", inherited_erased_ok);
    assert_eq!(
        count_erased(
            &check_erased_src(inherited_erased_ok),
            E_ERASED_RUNTIME_READ
        ),
        0
    );
    Ok(())
}

#[test]
fn r6_r8_u2_block_escaping_origins_this_and_local_default_captures() -> TestRes {
    // C7 / C7b / C7h: block-escaping local struct default origins.
    for (label, body) in [
        (
            "c7_shadowed_escaping_field",
            "struct S { cb: () -> int = pure_helper }
main() -> int = {
    local b = { struct S { cb: () -> int = impure_helper } S().cb };
    @erased local _x = b();
    0
};",
        ),
        (
            "c7b_escaping_struct_value_to_hof",
            "main() -> int = {
    local b = { struct S { cb: () -> int = impure_helper } S() };
    @erased local _x = run(b.cb);
    0
};",
        ),
        (
            "c7h_nested_block_escaping_struct",
            "main() -> int = {
    local b = { local inner = { struct S { cb: () -> int = impure_helper } S() }; inner };
    @erased local _x = run(b.cb);
    0
};",
        ),
    ] {
        let src = format!("{HDR}\n{body}\n");
        assert_type_valid(label, &src);
        assert!(
            count_erased(&check_erased_src(&src), E_ERASED_IMPURE_EXPR) >= 1,
            "[{label}] block-escaping local struct origin must be refused"
        );
    }

    let c7_pure_ok = format!(
        "{HDR}
main() -> int = {{
    local b = {{ struct S {{ cb: () -> int = pure_helper }} S() }};
    @erased local _x = run(b.cb);
    0
}};
"
    );
    assert_type_valid("c7_pure_ok", &c7_pure_ok);
    assert_eq!(
        count_erased(&check_erased_src(&c7_pure_ok), E_ERASED_IMPURE_EXPR),
        0
    );
    Ok(())
}

#[test]
fn r6_r8_u2_this_arrow_fields_and_local_default_captures() -> TestRes {
    // Orch B5 (P4a / P4b): `Expr::This` with arrow-typed fields in method.
    let p4a = format!(
        "{HDR}
struct Holder {{ cb: () -> int }}
run_holder(h: Holder) -> int = (h.cb)();
Holder.check_this() -> int = {{
    @erased local _x = run_holder(this);
    0
}};
Holder.check_this_field() -> int = {{
    @erased local _x = run(this.cb);
    0
}};
"
    );
    assert_type_valid("u2_p4_this_arrow", &p4a);
    assert_eq!(
        count_erased(&check_erased_src(&p4a), E_ERASED_IMPURE_EXPR),
        2,
        "both `run_holder(this)` and `run(this.cb)` must be refused"
    );

    let p4_pure_ok = format!(
        "{HDR}
struct PureBox {{ v: int }}
id_box(b: PureBox) -> int = b.v;
PureBox.ok() -> int = {{ @erased local _x = id_box(this); 0 }};
"
    );
    assert_type_valid("u2_p4_pure_ok", &p4_pure_ok);
    assert_eq!(
        count_erased(&check_erased_src(&p4_pure_ok), E_ERASED_IMPURE_EXPR),
        0
    );

    // Orch B6 (P5a / P5b): local `StructDefault` capturing outer UnknownFn param.
    let p5a = format!(
        "{HDR}
use_outer_call(cb: () -> int) -> int = {{
    struct Local {{ x: int = cb() }}
    @erased local _g = Local();
    0
}};
use_outer_fn_field(cb: () -> int) -> int = {{
    struct Local {{ f: () -> int = cb }}
    @erased local _g = run(Local().f);
    0
}};
"
    );
    assert_type_valid("u2_p5_default_captures", &p5a);
    assert_eq!(
        count_erased(&check_erased_src(&p5a), E_ERASED_IMPURE_EXPR),
        2,
        "local struct default capturing outer unknown callback must be refused"
    );

    let p5_supplied_ok = format!(
        "{HDR}
ok_supplied(cb: () -> int) -> int = {{
    struct Local {{ x: int = cb() }}
    @erased local _g = Local(x: 5);
    0
}};
"
    );
    assert_type_valid("u2_p5_supplied_ok", &p5_supplied_ok);
    assert_eq!(
        count_erased(&check_erased_src(&p5_supplied_ok), E_ERASED_IMPURE_EXPR),
        0
    );
    Ok(())
}

#[test]
fn r6_r8_u3_param_default_lifo_order_and_call_loc_hash_soundness() -> TestRes {
    // U3 param-default LIFO A: callable param before dependent default `res: int = cb()` MUST be effectful.
    let b5_a = format!(
        "{HDR}
sneaky(cb: () -> int, res: int = cb()) -> int = res;
bad_erased() -> int = {{ @erased local _x = sneaky(impure_helper); 0 }};
@diagnostic
bad_diag() -> int = sneaky(impure_helper);
"
    );
    assert_type_valid("u3_lifo_callable_default", &b5_a);
    assert!(count_erased(&check_erased_src(&b5_a), E_ERASED_IMPURE_EXPR) >= 1);
    assert!(count_oblig(&check_oblig_src(&b5_a), E_CALL_LOCATION_ESCAPE) >= 1);

    // U3 param-default LIFO B: scalar param before dependent pure default MUST stay pure (0-FP).
    let b5_b = "
pure_add(imp: int, y: int = imp + 1) -> int = y;
ok_erased() -> int = { @erased local _x = pure_add(4); 0 };
@diagnostic
ok_diag() -> int = pure_add(4);
";
    assert_type_valid("u3_lifo_scalar_default_ok", b5_b);
    assert_eq!(
        count_erased(&check_erased_src(b5_b), E_ERASED_IMPURE_EXPR),
        0
    );
    assert_eq!(
        count_oblig(&check_oblig_src(b5_b), E_CALL_LOCATION_ESCAPE),
        0
    );
    Ok(())
}

#[test]
fn r6_r8_u3_lambda_and_nested_call_loc_hash_soundness() -> TestRes {
    // P6a / P6c & lambda/nested callLocation digest soundness:
    // 1. Lambda param default must be hashed into stripped_unit_digest!
    let lam_a = "f() -> int = ((x: int = 1) -> x)(0);\n";
    let lam_b = "f() -> int = ((x: int = 2) -> x)(0);\n";
    assert_type_valid("u3_lam_hash_a", lam_a);
    assert_type_valid("u3_lam_hash_b", lam_b);
    assert_ne!(
        digest_src(lam_a),
        digest_src(lam_b),
        "changing non-callLocation lambda default 1 -> 2 must change stripped_unit_digest"
    );

    // 2. Nested fn shadowing outer `callLocation` param with non-callLocation param must hash inner default & body.
    let shadow_a = "
outer(loc: int = callLocation) -> int = {
    inner(loc: int = 10) -> int = loc + 1;
    inner()
};
";
    let shadow_b = "
outer(loc: int = callLocation) -> int = {
    inner(loc: int = 20) -> int = loc + 1;
    inner()
};
";
    assert_ne!(
        digest_src(shadow_a),
        digest_src(shadow_b),
        "shadowed non-callLocation nested fn param default must NOT be erased"
    );

    // 3. Nested fn with `callLocation` + sibling alias matches top-level erasure (`P6c`).
    let p6c_a = "f() -> int = { g(x: int) -> int = x; g(5) };\n";
    let p6c_b =
        "f() -> int = { g(x: int, loc: int = callLocation, alias: int = loc) -> int = x; g(5) };\n";
    assert_eq!(
        digest_src(p6c_a),
        digest_src(p6c_b),
        "P6c: nested fn sibling callLocation alias must erase identically to top-level"
    );

    // 4. Lambda with `callLocation` param default erases `loc` & sibling alias, but NOT shadowed body.
    let lam_loc_a = "f() -> ((int) -> int) = (x: int) -> x;\n";
    let lam_loc_b =
        "f() -> ((int) -> int) = (x: int, loc: int = callLocation, alias: int = loc) -> x;\n";
    assert_eq!(
        digest_src(lam_loc_a),
        digest_src(lam_loc_b),
        "lambda sibling callLocation default must erase identically"
    );
    Ok(())
}

#[test]
fn r6_r8_u6_1077_kills_m01_m06_m07() -> TestRes {
    // M01: first-import-wins in `struct_import.rs` — test BOTH `import L, import R` and `import R, import L`.
    let m01_lr = format!(
        "{HDR}
struct L {{ v: int = impure_helper() }}
struct R {{ v: int = pure_helper() }}
struct Sub {{ import L, import R, k: int = 0 }}
main() -> int = {{ @erased local _g = Sub(); 0 }};
"
    );
    let m01_rl = format!(
        "{HDR}
struct L {{ v: int = impure_helper() }}
struct R {{ v: int = pure_helper() }}
struct Sub {{ import R, import L, k: int = 0 }}
main() -> int = {{ @erased local _g = Sub(); 0 }};
"
    );
    assert_type_valid("m01_lr", &m01_lr);
    assert_type_valid("m01_rl", &m01_rl);
    assert!(
        count_erased(&check_erased_src(&m01_lr), E_ERASED_IMPURE_EXPR) >= 1,
        "M01 LR: `import L, import R` must pick L's impure default"
    );
    assert_eq!(
        count_erased(&check_erased_src(&m01_rl), E_ERASED_IMPURE_EXPR),
        0,
        "M01 RL: `import R, import L` must pick R's pure default"
    );

    // M06: `else #err(q) -> q()` propagates base origin into failure-arm payload binder.
    let m06 = format!(
        "{HDR}
f(r: int | #err(() -> int)) -> int = {{
    @erased local _x = (r else #err(q) -> q());
    0
}};
"
    );
    assert_type_valid("m06_else_err_payload", &m06);
    assert!(
        count_erased(&check_erased_src(&m06), E_ERASED_IMPURE_EXPR) >= 1,
        "M06: `r else #err(q) -> q()` must refuse impure payload call"
    );

    // M07: single-binder `for g in xs { g() }` propagates iterable element origin.
    let m07 = format!(
        "{HDR}
f(xs: [() -> int]) -> int = {{
    @erased local _xs = for g in xs {{ g() }};
    0
}};
main() -> int = f([impure_helper]);
"
    );
    assert_type_valid("m07_for_elem_origin", &m07);
    assert!(
        count_erased(&check_erased_src(&m07), E_ERASED_IMPURE_EXPR) >= 1,
        "M07: `for g in xs {{ g() }}` must refuse impure element call"
    );
    Ok(())
}

#[test]
fn r6_r8_cov_erased_and_struct_import_edges() -> TestRes {
    // 1. Cyclic & unknown struct imports (`struct_import/raw.rs` diagnostics).
    for src in [
        "struct CycA { import CycB }\nstruct CycB { import CycA }\n",
        "struct BadImp { import UnknownBase }\n",
    ] {
        let mut interner = Interner::new();
        let (_p, _r, typed) = check_module_source_with_config(
            FileId(0),
            src,
            &mut interner,
            CheckConfig::UNIFORM_BLOCKS,
        );
        assert!(!typed.diags.as_slice().is_empty());
    }

    // 2. Generic/atom/diff/record field types (`struct_import/collect.rs` & `erased/arrow.rs`).
    let types_src = format!(
        "{HDR}
struct Inner {{ cb: () -> int }}
struct WrapG(positional T) {{ v: T }}
struct Complex {{
    g: WrapG(Inner),
    a: #tag(Inner),
    d: int \\ 0,
    rec: {{ cb: () -> int }},
}}
use_rec(c: Complex) -> int = {{ @erased local _x = run(c.rec.cb); 0 }};
"
    );
    assert!(count_erased(&check_erased_src(&types_src), E_ERASED_IMPURE_EXPR) >= 1);

    // 3. Local default capturing impure vs pure var (`erased/arrow.rs`), imported captured-var
    //    default + local struct shadowing local var (`erased/purity.rs`).
    let cap_src = format!(
        "{HDR}
top_val: int = pure_helper();
shadow_fn(x: int) -> int = {{ inner(x: int) -> int = x + 1; inner(x) + top_val }};
impure_cap() -> int = {{
    local f = impure_helper;
    struct L {{ x: int = f() }}
    @erased local _l = L();
    0
}};
impure_cap_import() -> int = {{
    local f = impure_helper;
    local Base = 1;
    local _keep = Base;
    struct Base {{ x: int = f() }}
    struct Sub {{ import Base }}
    @erased local _s = Sub();
    _keep
}};
pure_cap() -> int = {{
    local f = pure_helper;
    struct L {{ x: int = f() }}
    @erased local _l = L();
    0
}};
"
    );
    assert_type_valid("cov_cap_src", &cap_src);
    assert_eq!(
        count_erased(&check_erased_src(&cap_src), E_ERASED_IMPURE_EXPR),
        2
    );
    Ok(())
}

#[test]
fn r6_r8_cov_block_receiver_shapes() -> TestRes {
    // 4. Block receiver shapes (`erased/recv.rs`, `erased/recv_block.rs`, `erased/walk/block_origin.rs`).
    let block_shapes = format!(
        "{HDR}
struct OuterS {{ cb: () -> int = impure_helper }}
make_outer() -> OuterS = OuterS();
emit_cov() -> int = {{ emit port <- 1; emit 2; 0 }};
check_shapes() -> int = {{
    local _empty = {{ @erased local _e = {{}}; 0 }};
    local a = {{ local xs: [OuterS] = [OuterS()]; xs[0] }};
    local b = {{ local r: {{ cb: () -> int }} = {{ cb: impure_helper }}; r }};
    local c = {{ local m = make_outer(); m }};
    local d = {{ local s = OuterS(); s }};
    local e = {{ local f = make_outer; f() }};
    local g = {{ local y = for v in [1] {{ v }}; y }};
    local h = ({{ struct LocS {{ v: int = 1 }} LocS() }}).v;
    local k = {{ local o = OuterS(); (o.cb)() }};
    local u = {{ initial s: OuterS = OuterS(); s }};
    @erased local _r1 = run(a.cb);
    @erased local _r2 = run(c.cb);
    @erased local _r3 = run(d.cb);
    @erased local _r4 = (e.cb)();
    @erased local _r5 = ((b.cb)());
    @erased local _r6 = run(u.cb);
    _empty + h + k + (g[0] else #notFound -> 0)
}};
"
    );
    assert!(count_erased(&check_erased_src(&block_shapes), E_ERASED_IMPURE_EXPR) >= 5);
    Ok(())
}
