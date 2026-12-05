//! Comprehensive `R2-01` tests for structural `struct` declarations, width
//! subtyping, record literals, constructors & defaults, `.` / `?.` projection,
//! functional `with` updates, UFCS (including zero-arg UFCS), infix calls +
//! precedence repairs, and set-theoretic overload selection & overlap coherence.

use std::error::Error;

use zed_check::diag::{
    E_AMBIGUOUS_CALL, E_DUPLICATE_FIELD, E_INFIX_PRECEDENCE, E_MISSING_FIELD, E_OVERLOAD_OVERLAP,
    E_POSITIONAL_CTOR, E_TYPE_MISMATCH, E_UNKNOWN_FIELD, E_UNKNOWN_TYPE,
};
use zed_check::{TypedUnit, check_module_source};
use zed_intern::Interner;
use zed_span::FileId;
use zed_syntax::{format_module, parse_module};

fn check(src: &str) -> (Interner, TypedUnit) {
    let mut interner = Interner::new();
    let (parsed, resolved, typed) = check_module_source(FileId(0), src, &mut interner);
    assert!(
        parsed.errors.is_empty(),
        "unexpected parse errors: {:?}",
        parsed.errors
    );
    assert!(
        !resolved.has_errors(),
        "unexpected resolve errors: {:?}",
        resolved.errors
    );
    (interner, typed)
}

fn check_ok(src: &str) -> (Interner, TypedUnit) {
    let (interner, typed) = check(src);
    assert!(
        !typed.has_errors(),
        "expected 0 type errors, got: {:?}",
        typed
            .diags
            .as_slice()
            .iter()
            .map(|d| (&d.code, &d.headline))
            .collect::<Vec<_>>()
    );
    (interner, typed)
}

fn diag_codes(typed: &TypedUnit) -> Vec<&str> {
    typed
        .diags
        .as_slice()
        .iter()
        .map(|d| d.code.as_str())
        .collect()
}

#[test]
fn syntax_roundtrips_open_empty_record_type() {
    let mut interner = Interner::new();
    let src = "accept_any_rec(r: {..}) -> {..} = r;\n";
    let parsed = parse_module(FileId(0), src, &mut interner);
    assert!(parsed.errors.is_empty(), "{:?}", parsed.errors);
    let formatted = format_module(&parsed.arena, &interner, &parsed.top_decls);
    assert!(formatted.contains("{..}"), "got: {formatted}");
    let (_, typed) = check_ok(src);
    assert!(!typed.has_errors());
}

#[test]
fn struct_decls_imports_diamond_dedup_width_subtyping_and_ctors() {
    let src = r#"
struct Base { id: int = 1 }
struct Left { import Base, lx: int }
struct Right { import Base, ry: int }
struct Diamond { import Left, import Right, label: Utf8String = "ok" }

struct Circle { center: Point, radius: int }
struct Point { x: int, y: int }
struct Point3D { import Point, z: int }

struct Rect { w: int = 2, h: int = w * 3 }

read_x(r: { x: int }) -> int = r.x;
read_pt(p: Point) -> int = p.x + p.y;
read_any(r: {..}) -> {..} = r;

demo(x: int, y: int) -> int = {
    local p = Point(y: 4, x: 3);
    local p_pun = Point(x:, y:);
    local p3 = Point3D(x: 1, y: 2, z: 3);
    local d = Diamond(lx: 10, ry: 20);
    local r1 = Rect();
    local r2 = Rect(w: 5);
    local c = Circle(center: p, radius: 9);
    local rec_lit = { x: 1, y: 2, extra: true };
    local rec_pun = { x:, y: };
    _ = read_any(rec_lit);
    _ = read_pt(p3);
    _ = read_pt(rec_lit);
    _ = read_pt(rec_pun);
    _ = read_x(p3);
    read_x(p) + read_x(p_pun) + d.id + d.lx + d.ry + r1.h + r2.h + c.center.x
};
"#;
    check_ok(src);
}

#[test]
fn struct_decl_and_ctor_error_diagnostics_with_verified_repairs() -> Result<(), Box<dyn Error>> {
    // Conflicting diamond import, duplicate own field, cyclic import, unknown import, cyclic type.
    let mut interner = Interner::new();
    let bad_decls = r#"
struct A1 { k: int }
struct A2 { k: Utf8String }
struct BadDiamond { import A1, import A2 }
struct DupOwn { a: int, a: int }
struct Cyc1 { import Cyc2 }
struct Cyc2 { import Cyc1 }
struct BadImp { import GhostStruct }
struct RecA { next: RecB }
struct RecB { prev: RecA }
struct BadDef { x: int = "nope" }
"#;
    let (parsed, _resolved, typed) = check_module_source(FileId(0), bad_decls, &mut interner);
    assert!(parsed.errors.is_empty());
    let codes = diag_codes(&typed);
    assert!(codes.contains(&E_DUPLICATE_FIELD), "got {codes:?}");
    assert!(codes.contains(&E_UNKNOWN_TYPE), "got {codes:?}");
    assert!(codes.contains(&E_TYPE_MISMATCH), "got {codes:?}");

    // Positional constructor rejection with verified closed repair that parses & checks cleanly!
    let pos_src = "struct Point { x: int, y: int }\nf() -> Point = Point(1, 2);\n";
    let (_, pos_typed) = check(pos_src);
    let pos_diag = pos_typed
        .diags
        .as_slice()
        .iter()
        .find(|d| d.code == E_POSITIONAL_CTOR)
        .ok_or("expected E_POSITIONAL_CTOR")?;
    assert!(!pos_diag.repairs.is_empty(), "expected verified repair");
    let patched = pos_diag.repairs[0].apply(pos_src, FileId(0))?;
    assert!(patched.contains("Point(x: 1, y: 2)"), "patched: {patched}");
    check_ok(&patched);

    // Unknown field (with typo repair), duplicate field, missing required field, wrong field type.
    let ctor_errs = r#"
struct Point { x: int, y: int }
bad() -> Point = {
    local a = Point(xx: 1, y: 2);
    local _b = Point(x: 1, x: 2, y: 3);
    local _c = Point(x: 1);
    local _d = Point(x: "no", y: 2);
    local _dup_lit = { x: 1, x: 2 };
    a
};
"#;
    let (_, ct) = check(ctor_errs);
    let ccodes = diag_codes(&ct);
    assert!(ccodes.contains(&E_UNKNOWN_FIELD), "got {ccodes:?}");
    assert!(ccodes.contains(&E_DUPLICATE_FIELD), "got {ccodes:?}");
    assert!(ccodes.contains(&E_MISSING_FIELD), "got {ccodes:?}");
    assert!(ccodes.contains(&E_TYPE_MISMATCH), "got {ccodes:?}");

    let unk = ct
        .diags
        .as_slice()
        .iter()
        .find(|d| d.code == E_UNKNOWN_FIELD)
        .ok_or("expected E_UNKNOWN_FIELD")?;
    assert!(
        !unk.repairs.is_empty(),
        "expected typo repair for `xx` -> `x`"
    );
    let fixed_typo = unk.repairs[0].apply(ctor_errs, FileId(0))?;
    assert!(
        fixed_typo.contains("Point(x: 1, y: 2)"),
        "fixed: {fixed_typo}"
    );
    Ok(())
}

#[test]
fn record_bidirectional_lambda_projection_safe_field_and_with_updates() -> Result<(), Box<dyn Error>>
{
    let src = r#"
struct Point { x: int, y: int }
struct Circle { center: Point, radius: int }
struct Tagged { status: #ok | #err, val: int }

checked_rec() -> { f: int -> int, n: int } = { f: x -> x + 1, n: 10 };

safe_read(p: Point | #notFound) -> int | #notFound = p?.x;
safe_with(p: Point | #notFound) -> Point | #notFound = p with { x = 9 };

atom_field_ok() -> Tagged = Tagged(status: #ok, val: 5);
atom_arg_bubbles(d: int) -> Point | #divByZero = Point(x: 10 div d, y: 2);

type_change_and_preserve(p: { x: int, y: int[1..=10] }) -> { x: Utf8String, y: int[1..=10] } =
    p with { x = "moved" };

swap_fields(p: Point) -> Point = p with { x = p.y, y = p.x };

nested_with(c: Circle) -> Circle = c with { center.x = 0, center.y = 1 };

union_proj(flag: bool) -> int = {
    local r = if flag { { x: 1, y: true } } else { { x: 2, z: "hi" } };
    r.x
};

width_with(r: { x: int }) -> { x: Utf8String } = r with { x = "ok" };
"#;
    check_ok(src);

    // Unknown field typo repair on `.`, `?.`, and `with`, plus overlapping/duplicate `with` paths.
    let bad_with = r#"
struct Point { x: int, y: int }
struct Circle { center: Point, radius: int }
errs(p: Point, c: Circle, mp: Point | #none) -> int = {
    local _a = p.xx;
    local _b = mp?.yy;
    local _d = p with { xx = 1 };
    local _e = p with { x = 1, x = 2 };
    local _f = c with { center = p, center.x = 1 };
    local _g = c with { center.x = 1, center = p };
    local _h = c with { nope.x = 1 };
    0
};
"#;
    let (_, bt) = check(bad_with);
    let bcodes = diag_codes(&bt);
    assert!(bcodes.contains(&E_UNKNOWN_FIELD), "got {bcodes:?}");
    assert!(bcodes.contains(&E_DUPLICATE_FIELD), "got {bcodes:?}");
    let dot_typo = bt
        .diags
        .as_slice()
        .iter()
        .find(|d| d.code == E_UNKNOWN_FIELD && d.headline.contains("`xx`"))
        .ok_or("expected unknown field `xx`")?;
    assert!(!dot_typo.repairs.is_empty());
    let fixed = dot_typo.repairs[0].apply(bad_with, FileId(0))?;
    assert!(fixed.contains("p.x;"), "fixed: {fixed}");
    Ok(())
}

#[test]
fn ufcs_zero_arg_field_precedence_and_infix_precedence_repairs() -> Result<(), Box<dyn Error>> {
    let src = r#"
struct Vec2 { x: int, y: int }
type Pair = { a: int, b: int };

Vec2.scale(k: int) -> Vec2 = Vec2(x: this.x * k, y: this.y * k);
Vec2.norm() -> int = this.x + this.y;
Pair.sum() -> int = this.a + this.b;

// Field beats UFCS: `x(v: Vec2)` exists, but `v.x` MUST read field `x` (`int`), not `Utf8String`!
x(v: Vec2) -> Utf8String = "shadow";

add_v(a: Vec2, b: Vec2) -> Vec2 = Vec2(x: a.x + b.x, y: a.y + b.y);
mix(a: int, b: int) -> int = a * 10 + b;

demo(v: Vec2, p: Pair) -> int = {
    local s1 = v.scale(2);
    local s2 = scale(v, 2);
    local n1 = v.norm;
    local n2 = norm(v);
    local f_wins: int = v.x;
    local abs_u = (-5).abs;
    local ps = p.sum;
    local v_sum = s1 ~add_v~ s2;
    local chained = 1 ~mix~ 2 ~mix~ 3;
    local paren_ok = (1 + 2) ~mix~ (3 * 4);
    local neg_lit_ok = 5 ~mix~ -1;
    local cmp_ok: bool = 1 ~mix~ 2 == 12;
    _ = cmp_ok;
    n1 + n2 + f_wins + abs_u + ps + v_sum.x + chained + paren_ok + neg_lit_ok
};
"#;
    check_ok(src);

    // Every unparenthesized arithmetic/prefix operand around `~op~` must emit
    // `E_INFIX_PRECEDENCE` with verified repairs that patch cleanly and pass checking!
    for bad in [
        "mix(a: int, b: int) -> int = a + b;\nf(a: int, b: int, c: int) -> int = a + b ~mix~ c;\n",
        "mix(a: int, b: int) -> int = a + b;\nf(a: int, b: int, c: int) -> int = a ~mix~ b * c;\n",
        "mix(a: int, b: int) -> int = a + b;\nf(a: int, b: int) -> int = -a ~mix~ b;\n",
        "mix(a: int, b: int) -> int = a + b;\nf(a: int, b: int) -> int = a ~mix~ -b;\n",
    ] {
        let (_, typed) = check(bad);
        let prec = typed
            .diags
            .as_slice()
            .iter()
            .find(|d| d.code == E_INFIX_PRECEDENCE)
            .ok_or("expected E_INFIX_PRECEDENCE")?;
        assert!(!prec.repairs.is_empty(), "expected repairs for:\n{bad}");
        for rep in &prec.repairs {
            let patched = rep.apply(bad, FileId(0))?;
            let (_, rechecked) = check(&patched);
            assert!(
                !diag_codes(&rechecked).contains(&E_INFIX_PRECEDENCE),
                "repaired code still triggered E_INFIX_PRECEDENCE:\n{patched}"
            );
        }
    }
    Ok(())
}

#[test]
fn set_theoretic_overload_specificity_atom_phase_order_independence_and_coherence()
-> Result<(), Box<dyn Error>> {
    // 1. Width-subtyped record overloads + intervals + 2-phase atom preference,
    //    verified in BOTH declaration orders!
    let order_a = r#"
score(r: {..}) -> int = 1;
score(r: { x: int }) -> int = 2;
score(r: { x: int, y: int }) -> int = 3;

handle(x: int) -> int = x + 1;
handle(x: int | #divByZero) -> int = 0;

run(d: int) -> int = {
    local a: int = score({ x: 1, y: 2 });
    local b: int = score({ x: 1 });
    local c: int = score({ z: true });
    // Phase 1 picks `handle(x: int | #divByZero) -> int` WITHOUT bubbling `#divByZero`!
    local h: int = handle(10 div d);
    a + b + c + h
};
"#;
    let order_b = r#"
score(r: { x: int, y: int }) -> int = 3;
score(r: {..}) -> int = 1;
score(r: { x: int }) -> int = 2;

handle(x: int | #divByZero) -> int = 0;
handle(x: int) -> int = x + 1;

run(d: int) -> int = {
    local a: int = score({ x: 1, y: 2 });
    local b: int = score({ x: 1 });
    local c: int = score({ z: true });
    local h: int = handle(10 div d);
    a + b + c + h
};
"#;
    check_ok(order_a);
    check_ok(order_b);

    // 2. Declaration-site `E_OVERLOAD_OVERLAP` & call-site `E_AMBIGUOUS_CALL` with verified repair.
    let overlap_src = r#"
pick(r: { x: int }) -> int = r.x;
pick(r: { y: int }) -> int = r.y;
dup(x: int) -> int = x;
dup(x: int) -> int = x + 1;
use_pick() -> int = pick({ x: 1, y: 2 });
"#;
    let (_, ov_typed) = check(overlap_src);
    let ocodes = diag_codes(&ov_typed);
    assert!(ocodes.contains(&E_OVERLOAD_OVERLAP), "got {ocodes:?}");
    assert!(ocodes.contains(&E_AMBIGUOUS_CALL), "got {ocodes:?}");
    let amb = ov_typed
        .diags
        .as_slice()
        .iter()
        .find(|d| d.code == E_AMBIGUOUS_CALL)
        .ok_or("expected E_AMBIGUOUS_CALL")?;
    assert!(
        !amb.repairs.is_empty(),
        "expected verified disambiguation repair"
    );
    assert!(amb.repairs[0].apply(overlap_src, FileId(0)).is_ok());

    // 3. Adding the covering disambiguating overload eliminates BOTH errors!
    let disambig_src = r#"
pick(r: { x: int }) -> int = r.x;
pick(r: { y: int }) -> int = r.y;
pick(r: { x: int, y: int }) -> int = r.x + r.y;
use_pick() -> int = pick({ x: 1, y: 2 });
"#;
    check_ok(disambig_src);
    Ok(())
}

#[test]
fn coverage_edges_coherence_buckets_resolve_call_api_and_no_source_fallbacks()
-> Result<(), Box<dyn Error>> {
    // 1. Atom, BoolLit, Wide, and singleton-vs-carrier buckets in coherence & large overload dispatch.
    let bucket_src = r#"
a_ov(x: #a, y: int) -> int = 1;
a_ov(x: #_, y: 0) -> int = 2;
b_ov(x: true, y: int) -> int = 1;
b_ov(x: bool, y: 0) -> int = 2;
w_ov(x: int | bool) -> int = 1;
w_ov(x: bool | Utf8String) -> int = 2;

big(k: 0) -> int = 0;
big(k: 1) -> int = 1;
big(k: 2) -> int = 2;
big(k: 3) -> int = 3;
big(k: 4) -> int = 4;
big(k: 5) -> int = 5;
big(k: 6) -> int = 6;
big(k: int) -> int = k + 10;
big(k: Any) -> int = 99;

use_big(n: int, u: int | Utf8String) -> int = big(3) + big(k: 4) + big(n) + big(u);
"#;
    let (_, bt) = check(bucket_src);
    assert!(diag_codes(&bt).contains(&E_OVERLOAD_OVERLAP));

    // 2. Zero-arg UFCS edge cases: non-unary binary fn `add`, prelude `abs` on record,
    //    `!a ~mix~ b` prefix guard, and `source: None` span/paren fallbacks.
    let edge_src = r#"
struct Point { x: int, y: int }
add2(a: Point, b: Point) -> int = a.x + b.x;
mix(a: bool, b: bool) -> bool = a && b;
probe(p: Point, flag: bool) -> int = {
    _ = p.add2;
    _ = p.abs;
    _ = (123).nope;
    _ = Point(xx: 1, y: 2);
    _ = p with { xx = 1 };
    _ = !flag ~mix~ flag;
    _ = (flag) ~mix~ (!flag);
    0
};
"#;
    let mut interner = Interner::new();
    let parsed = parse_module(FileId(0), edge_src, &mut interner);
    let prelude = zed_resolve::PreludeConfig::standard(&mut interner);
    let resolved = zed_resolve::resolve_unit(&parsed.arena, &parsed.top_decls, &interner, &prelude);
    let typed_no_src = zed_check::check_unit(
        &parsed.arena,
        &parsed.top_decls,
        &resolved,
        &mut interner,
        None,
    );
    let codes = diag_codes(&typed_no_src);
    assert!(codes.contains(&E_UNKNOWN_FIELD), "got {codes:?}");
    assert!(codes.contains(&E_INFIX_PRECEDENCE), "got {codes:?}");

    // 2b. Prelude float fallbacks (`abs`/`min`/`max`), intersection arrow with fallible arg,
    //     and single-overload default-param type mismatch (`calls_match.rs` & `calls.rs`).
    let misc_src = r#"
def_f(x: int = 1, y: bool) -> int = x;
use_misc(f: (int -> int) & (bool -> bool), v: int | #boom) -> int | #boom = {
    _ = abs(-1.5) + min(1.0, 2.0) + max(1.0, 2.0);
    _ = def_f(y: 42);
    f(v)
};
"#;
    let (_, mt) = check(misc_src);
    assert!(diag_codes(&mt).contains(&E_TYPE_MISMATCH));

    // 3. Direct public `zed_check::calls::resolve_call` facade check.
    let mut i2 = Interner::new();
    let p2 = parse_module(
        FileId(0),
        "f(x: int) -> int = x;\ng() -> int = f(1);\n",
        &mut i2,
    );
    let pre2 = zed_resolve::PreludeConfig::standard(&mut i2);
    let r2 = zed_resolve::resolve_unit(&p2.arena, &p2.top_decls, &i2, &pre2);
    let mut env = zed_check::TypeEnv::new(&r2, &mut i2);
    let f_sym = i2.intern("f");
    let int_ty = env.arena.int_ty;
    let fn_ty = env.arena.func([int_ty], int_ty);
    let call_ty = zed_check::calls::resolve_call(
        &mut env,
        &p2.arena,
        &r2,
        &i2,
        zed_check::calls::CallSite {
            call_id: zed_syntax::ast::ExprId(0),
            callee_expr: None,
            callee_ty: Some(fn_ty),
            callee_name: f_sym,
            span: zed_span::Span::synthetic(),
        },
        &[zed_check::calls::ResolvedCallArg {
            label: None,
            ty: int_ty,
            span: zed_span::Span::synthetic(),
        }],
    );
    assert_eq!(call_ty, int_ty);
    Ok(())
}
