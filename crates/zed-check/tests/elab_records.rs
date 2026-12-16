//! End-to-end checked elaboration (`ZIR + validate_module + Perceus RC balance
//! + text/binary round-trip + KernelOracle execution`) for `R2-01` records,
//! structs, defaults/sibling defaults, `with` updates, UFCS, infix, and overloads.

use std::error::Error;

use zed_intern::Interner;
use zed_kernel::Value;
use zed_num::Int;
use zed_span::FileId;
use zed_zir::{
    alpha_hash_module, decode_binary, encode_binary, format_module, parse_module, validate_module,
};

fn run_entry(src: &str) -> Result<Value, Box<dyn Error>> {
    let mut interner = Interner::new();
    let (parsed, resolved, typed) = zed_check::check_module_source(FileId(0), src, &mut interner);
    if !parsed.errors.is_empty() || resolved.has_errors() || typed.has_errors() {
        return Err(format!(
            "parse={:?} resolve={:?} type={:?}",
            parsed.errors,
            resolved.errors,
            typed
                .diags
                .as_slice()
                .iter()
                .map(|d| (&d.code, &d.headline))
                .collect::<Vec<_>>()
        )
        .into());
    }
    let elab = zed_check::elaborate_checked(&parsed.arena, &resolved, &typed, &interner)?;

    // Every elaborated module with records must round-trip cleanly through ZIR text & binary codecs.
    let text = format_module(&elab.module, &interner)?;
    let parsed = parse_module(&text, &mut interner)?;
    validate_module(&parsed)?;
    let bytes = encode_binary(&elab.module, &interner)?;
    let decoded = decode_binary(&bytes, &mut interner)?;
    validate_module(&decoded)?;
    assert_eq!(
        alpha_hash_module(&elab.module, &interner)?,
        alpha_hash_module(&decoded, &interner)?
    );

    let val = elab
        .kernel
        .eval_entry(&mut interner)?
        .ok_or("expected entry value")?;
    Ok(val)
}

#[test]
fn elab_records_structs_defaults_sibling_defaults_and_punning() -> Result<(), Box<dyn Error>> {
    let src = r#"
base_seed() -> int = 4;
struct Base { id: int = base_seed() }
struct Point { import Base, x: int, y: int }
struct Rect { w: int = 2, h: int = w * 3 }

main() -> int = {
    x = 7;
    y = 9;
    p1 = Point(y: 3, x: 2);
    p2 = Point(x:, y:);
    r1 = Rect();
    r2 = Rect(w: 5);
    lit = { a: 10, x: };
    p1.id + p1.x + p1.y + p2.x + p2.y + r1.w + r1.h + r2.w + r2.h + lit.a + lit.x
};
"#;
    assert_eq!(run_entry(src)?, Value::Int(Int::from(70)));
    Ok(())
}

#[test]
fn elab_with_swap_nested_grouped_type_change_and_safe_field() -> Result<(), Box<dyn Error>> {
    let src = r#"
struct Point { x: int, y: int }
struct Circle { center: Point, radius: int }

lookup(flag: bool) -> Point | #notFound =
    if flag { Point(x: 11, y: 22) } else { #notFound };

main() -> int = {
    p = Point(x: 10, y: 20);
    swapped = p with { x = p.y, y = p.x };
    changed = swapped with { x = "ok" };
    c = Circle(center: p, radius: 5);
    c2 = c with { center.x = 1, center.y = 2, radius = 6 };
    ok_x = lookup(true)?.x else #notFound -> 0;
    miss_x = lookup(false)?.x else #notFound -> 99;
    upd_miss = (lookup(false) with { x = 1 })?.x else #notFound -> 50;
    upd_hit = (lookup(true) with { x = 42 })?.x else #notFound -> 0;
    swapped.x + swapped.y + len(changed.x) + changed.y
        + c2.center.x + c2.center.y + c2.radius
        + ok_x + miss_x + upd_miss + upd_hit
};
"#;
    assert_eq!(run_entry(src)?, Value::Int(Int::from(253)));
    Ok(())
}

#[test]
fn elab_ufcs_zero_arg_infix_overloads_and_record_closures() -> Result<(), Box<dyn Error>> {
    let src = r#"
struct Vec2 { x: int, y: int }
Vec2.scale(k: int) -> Vec2 = Vec2(x: this.x * k, y: this.y * k);
Vec2.norm() -> int = this.x + this.y;
Vec2.adder() -> int -> int = (d: int) -> this.x + d;

add_v(a: Vec2, b: Vec2) -> Vec2 = Vec2(x: a.x + b.x, y: a.y + b.y);

score(r: {..}) -> int = 1;
score(r: { x: int }) -> int = 2;
score(r: { x: int, y: int }) -> int = 3;

main() -> int = {
    v = Vec2(x: 3, y: 4);
    scaled = v.scale(2);
    summed = v ~add_v~ scaled;
    n = summed.norm;
    a = (-8).abs;
    s1 = score(v);
    s2 = score({ x: 5 });
    s3 = score({ other: true });
    cap = 10;
    add_fn = v.adder();
    mk = (dx: int) -> {
        _ = 1..=3;
        ({ cap:, v: v with { x = v.x + dx } })
    };
    res = mk(5);
    n + a + s1 + s2 + s3 + res.cap + res.v.x + res.v.y + add_fn(2)
};
"#;
    assert_eq!(run_entry(src)?, Value::Int(Int::from(62)));
    Ok(())
}

#[test]
fn closure_capture_edge_branches_cover_optional_subexprs_and_direct_api()
-> Result<(), Box<dyn Error>> {
    use zed_check::elab::lower_closure::{CaptureInputs, CaptureScratch, compute_lambda_captures};
    use zed_hash::FastHashMap;
    use zed_intern::Interner;
    use zed_resolve::{PreludeConfig, resolve_unit};
    use zed_span::FileId;
    use zed_syntax::ast::{Expr, ExprId};
    use zed_syntax::parse_module;

    let src = r#"
may(flag: bool) -> int | #err = if flag { 1 } else { #err };
demo(x: int, flag: bool) -> int = {
    f = (k: int) -> {
        _ = 0..;
        if flag {
            y = k + 1;
            _ = (n: int) -> y + n;
            log <- Utf8String(k);
        };
        may(flag) else _ -> { x + k }
    };
    f(3)
};
"#;
    assert_eq!(
        run_entry(&format!("{src}main() -> int = demo(10, false);\n"))?,
        Value::Int(Int::from(13))
    );

    // Also exercise `compute_lambda_captures` directly with `has_this: false` and empty `binder_defs`.
    let direct_src = "g(a: int) -> int = { h = (p: int) -> { b = p; _ = this; _ = (q: int) -> b + q; a }; h(1) };\n";
    let mut interner = Interner::new();
    let parsed = parse_module(FileId(0), direct_src, &mut interner);
    let prelude = PreludeConfig::standard(&mut interner);
    let resolved = resolve_unit(&parsed.arena, &parsed.top_decls, &interner, &prelude);
    let empty_binders = FastHashMap::default();
    let empty_locals = FastHashMap::default();
    let empty_syms = FastHashMap::default();
    let inputs = CaptureInputs {
        ast: &parsed.arena,
        resolved: &resolved,
        binder_defs: &empty_binders,
        outer_locals: &empty_locals,
        outer_scope_syms: &empty_syms,
        has_this: false,
    };
    let mut scratch = CaptureScratch::with_defs(64);
    let mut found_lambda = false;
    for idx in 0..u32::try_from(parsed.arena.expr_count())? {
        if let Some(Expr::Lambda { params, body }) = parsed.arena.expr(ExprId(idx)) {
            let caps = compute_lambda_captures(&inputs, params, *body, &mut scratch);
            assert!(!caps.captures_this);
            found_lambda = true;
        }
    }
    assert!(found_lambda);
    Ok(())
}

#[test]
fn elab_ctor_atom_bubbling_union_with_and_width_subtyping_preservation()
-> Result<(), Box<dyn Error>> {
    // 1. Struct constructor bubbles disallowed loose atoms at runtime (both direct & punned),
    //    while keeping atoms explicitly accepted by a field type (`struct KeepOk { x: int | #ok }`).
    let src_ctor = r#"
struct Point { x: int, y: int }
struct KeepOk { x: int | #ok, y: int }
struct KeepOkAny { x: int | #ok | #ok(_), y: int }
struct Pure { x: int }

mk_val(k: int) -> int | #ok | #divByZero =
    if k == 0 { #divByZero } else if k == 1 { #ok } else { k };

mk_any(k: int) -> int | #_ =
    if k == 0 { #boom } else if k == 1 { #ok } else { k };

try_pt(d: int) -> int = (Point(x: 10 div d, y: 2) else #divByZero -> Point(x: 7, y: 0)).x;

try_pun(d: int) -> int = {
    x = 10 div d;
    (Point(x:, y: 4) else #divByZero -> Point(x: 9, y: 0)).x
};

y = 4;

two_err(k: int) -> int | #e1 | #e2 =
    if k == 0 { #e1 } else if k == 1 { #e2 } else { k };

main() -> int = {
    a = try_pt(0);
    b = try_pt(2);
    c = try_pun(0);
    k_ok = KeepOk(x: mk_val(1), y: 10) else #divByZero -> KeepOk(x: 0, y: 0);
    d = k_ok.x else #ok -> 11;
    k_err = KeepOk(x: mk_val(0), y: 10) else #divByZero -> KeepOk(x: 13, y: 0);
    e = k_err.x else #ok -> 0;
    p_any = (Pure(x: mk_any(0)) else #boom -> Pure(x: 17), _ -> { Pure(x: 0) }).x;
    k_any_ok = KeepOkAny(x: mk_any(1), y: 1) else _ -> { KeepOkAny(x: 0, y: 0) };
    f = k_any_ok.x else #ok -> 19;
    k_any_err = KeepOkAny(x: mk_any(0), y: 1) else #boom -> KeepOkAny(x: 23, y: 0), _ -> { KeepOkAny(x: 0, y: 0) };
    g = k_any_err.x else #ok -> 0;
    // Multi-tag `OnlyTags` (#e1 | #e2) bubbling + top-level punned field `y:`.
    p_two = Point(x: two_err(0), y: 1) else #e1 -> Point(x: 29, y: 0), #e2 -> Point(x: 0, y: 0);
    p_pun = Point(x: 3, y:);
    a + b + c + d + e + p_any + f + g + p_two.x + p_pun.y
};
"#;
    // 7 + 5 + 9 + 11 + 13 + 17 + 19 + 23 + 29 + 4 = 137
    assert_eq!(run_entry(src_ctor)?, Value::Int(Int::from(137)));

    // 2. Union-of-records `with` runs without `MissingField` on BOTH branches,
    //    AND open width-subtyped `with` preserves unmentioned extra fields (`y: 42`).
    let src_with = r#"
bump(p: { x: int }) = p with { x = p.x + 1 };
pick_with(c: bool) -> int = {
    r = if c { { x: 1, y: 2 } } else { { x: 10, z: 20 } };
    (r with { x = 99 }).x
};
main() -> int = {
    u1 = pick_with(true);
    u2 = pick_with(false);
    wide = bump({ x: 1, y: 42 });
    // Note: `wide` statically has `{ x: int }`, so verify `Term::RecordWith` preserves `y: 42`
    // directly on a union & nested record too.
    nested = if true { { c: { a: 1, b: 2 }, tag: 3 } } else { { c: { a: 4, d: 5 }, tag: 6 } };
    n2 = nested with { c.a = 10 };
    u1 + u2 + wide.x + n2.c.a + n2.tag
};
"#;
    // 99 + 99 + 2 + 10 + 3 = 213
    assert_eq!(run_entry(src_with)?, Value::Int(Int::from(213)));

    // 3. Direct KernelOracle return-value inspection proving `bump({ x: 1, y: 42 })` preserves `y: 42`!
    let src_preserve = r#"
bump(p: { x: int }) = p with { x = p.x + 1 };
main() = bump({ x: 1, y: 42 });
"#;
    let mut interner = Interner::new();
    let (_, _, _, unit) =
        zed_check::elaborate_module_source(FileId(0), src_preserve, &mut interner)?;
    let val = unit
        .kernel
        .eval_entry(&mut interner)?
        .ok_or("missing main")?;
    let x_sym = interner.intern("x");
    let y_sym = interner.intern("y");
    let Value::Record(fields) = &val else {
        return Err("expected Value::Record".into());
    };
    assert_eq!(fields.get(&x_sym), Some(&Value::Int(Int::from(2))));
    assert_eq!(fields.get(&y_sym), Some(&Value::Int(Int::from(42))));
    Ok(())
}

#[test]
fn ctor_payload_atom_bubble_matches_static_type_and_kernel_oracle() -> Result<(), Box<dyn Error>> {
    // Both `a: int | #e(int)` and `a: int | #_` passed to `struct S { x: int | #e(int[0..=5]) }`
    // must bubble the ENTIRE tag `#e` both statically and at runtime (never splitting `#e` by
    // payload and never letting `#e(9)` into field `x`).
    let src = r#"
struct S { x: int | #e(int[0..=5]) }
mk_finite(a: int | #e(int)) = S(x: a);
mk_any(a: int | #_) = S(x: a);
"#;
    let mut interner = Interner::new();
    let (_, resolved, mut typed) = zed_check::check_module_source(FileId(0), src, &mut interner);
    assert!(
        !typed.has_errors(),
        "unexpected errors: {:?}",
        typed.diags.as_slice()
    );
    let e_sym = interner.intern("e");
    let x_sym = interner.intern("x");
    let t3 = typed.arena.int_singleton(Int::from(3));
    let t9 = typed.arena.int_singleton(Int::from(9));
    let e3 = typed.arena.atom_payload(e_sym, t3);
    let e9 = typed.arena.atom_payload(e_sym, t9);
    let rec_e3 = typed.arena.record([(x_sym, e3)]);
    let rec_e9 = typed.arena.record([(x_sym, e9)]);

    for fn_name in ["mk_finite", "mk_any"] {
        let fname = interner.intern(fn_name);
        let def_id = resolved
            .defs
            .iter_enumerated()
            .find(|(_, info)| info.name == fname)
            .map(|(id, _)| id)
            .ok_or_else(|| format!("missing def `{fn_name}`"))?;
        let fn_ty = typed.def_type(def_id).ok_or("missing fn def type")?;
        let Some(zed_types::TypeNode::Fn { ret, .. }) = typed.arena.get(fn_ty) else {
            return Err("expected Fn type".into());
        };
        let ret = *ret;
        assert!(zed_types::is_subtype(&typed.arena, e3, ret)?);
        assert!(zed_types::is_subtype(&typed.arena, e9, ret)?);
        assert!(!zed_types::is_subtype(&typed.arena, rec_e3, ret)?);
        assert!(!zed_types::is_subtype(&typed.arena, rec_e9, ret)?);
    }

    // Verify KernelOracle runtime values at `#e(3)`, `#e(9)`, and `42` for BOTH cases.
    let cases = [
        (
            "mk_finite(a: int | #e(int)) = S(x: a);",
            "#e(3)",
            Some(3i64),
        ),
        (
            "mk_finite(a: int | #e(int)) = S(x: a);",
            "#e(9)",
            Some(9i64),
        ),
        ("mk_finite(a: int | #e(int)) = S(x: a);", "42", None),
        ("mk_any(a: int | #_) = S(x: a);", "#e(3)", Some(3i64)),
        ("mk_any(a: int | #_) = S(x: a);", "#e(9)", Some(9i64)),
        ("mk_any(a: int | #_) = S(x: a);", "42", None),
    ];
    for (decl, arg_expr, expected_atom_payload) in cases {
        let call_name = if decl.starts_with("mk_finite") {
            "mk_finite"
        } else {
            "mk_any"
        };
        let full = format!(
            "struct S {{ x: int | #e(int[0..=5]) }}\n{decl}\nmain() = {call_name}({arg_expr});\n"
        );
        let mut ci = Interner::new();
        let (_, _, _, unit) = zed_check::elaborate_module_source(FileId(0), &full, &mut ci)?;
        let val = unit.kernel.eval_entry(&mut ci)?.ok_or("missing main")?;
        let e_s = ci.intern("e");
        let x_s = ci.intern("x");
        if let Some(p) = expected_atom_payload {
            assert_eq!(
                val,
                Value::Atom {
                    name: e_s,
                    payload: vec![Value::Int(Int::from(p))],
                },
                "expected bubbled #e({p}) for `{call_name}({arg_expr})`"
            );
        } else {
            let Value::Record(fields) = &val else {
                return Err(format!("expected Record for `{call_name}({arg_expr})`").into());
            };
            assert_eq!(fields.get(&x_s), Some(&Value::Int(Int::from(42))));
        }
    }
    Ok(())
}

#[test]
fn zir_all_except_ctor_guard_uses_is_any_atom_not_eq() -> Result<(), Box<dyn Error>> {
    let src = r#"
struct Pure { x: int }
struct KeepOkAny { x: int | #ok | #ok(_), y: int }
build_pure(a: int | #_) = Pure(x: a);
build_keep(a: int | #_) = KeepOkAny(x: a, y: 1);
"#;
    let mut interner = Interner::new();
    let (_, _, _, unit) = zed_check::elaborate_module_source(FileId(0), src, &mut interner)?;
    validate_module(&unit.module)?;
    let ok_sym = interner.intern("ok");

    let mut saw_is_any = 0usize;
    let mut saw_atom_is_ok = 0usize;
    let mut saw_not = 0usize;
    let mut saw_and = 0usize;
    for (_, node) in unit.module.nodes.iter_enumerated() {
        match node.kind {
            zed_zir::NodeKind::Prim(zed_zir::PrimOp::IsAnyAtom) => saw_is_any += 1,
            zed_zir::NodeKind::Prim(zed_zir::PrimOp::AtomIs(s)) if s == ok_sym => {
                saw_atom_is_ok += 1;
            }
            zed_zir::NodeKind::Prim(zed_zir::PrimOp::Not) => saw_not += 1,
            zed_zir::NodeKind::Prim(zed_zir::PrimOp::And) => saw_and += 1,
            zed_zir::NodeKind::Prim(zed_zir::PrimOp::Eq) | zed_zir::NodeKind::ElseHandle { .. } => {
                return Err(
                    format!("unexpected Eq/ElseHandle in ctor guard: {:?}", node.kind).into(),
                );
            }
            _ => {}
        }
    }
    assert_eq!(
        saw_is_any, 2,
        "expected IsAnyAtom in both build_pure and build_keep"
    );
    assert_eq!(saw_atom_is_ok, 1, "expected AtomIs(#ok) in build_keep");
    assert_eq!(saw_not, 1, "expected Not in build_keep");
    assert_eq!(saw_and, 1, "expected And in build_keep");

    // Verify text + binary codec round-trip and alpha-hash preserve `PrimOp::IsAnyAtom`.
    let txt = format_module(&unit.module, &interner)?;
    assert!(txt.contains("is-any-atom"));
    let parsed_zir = parse_module(&txt, &mut interner)?;
    validate_module(&parsed_zir)?;
    let bin = encode_binary(&unit.module, &interner)?;
    let dec = decode_binary(&bin, &mut interner)?;
    validate_module(&dec)?;
    assert_eq!(
        alpha_hash_module(&unit.module, &interner)?,
        alpha_hash_module(&dec, &interner)?
    );
    Ok(())
}

#[test]
fn elab_with_facet_erasure_and_multi_field_record_fact() -> Result<(), Box<dyn std::error::Error>> {
    let src = r#"
struct Vec3 { x: int, y: int, z: int }
struct Vec2 { x: int, y: int }
struct PairV { a: Vec2, b: int }
bump(v: Vec3) -> Vec3 = v with { x = v.x + 1, y = v.y + 2, z = v.z + 3 };
bump_nested(p: PairV) -> int {
  q = p with { a.x = p.a.x + 1, a.y = p.a.y + 2, b = p.b + 3 };
  q.a.x + q.b
}
bump_union(c: bool, a: Vec3, b: Vec2) -> int {
  u = (if c then a else b) with { x = 10, y = 20 };
  u.x
}
tag_secret(x: int) -> int with taint(#secret) = x with taint(#secret);
close(x: int) -> int = x;
nested_mc(x: int) -> int {
  h1 = x with mustConsume(by: [close], else: "must close");
  h2 = h1 with mustConsume(by: [close], else: "must close");
  close(h2)
}
main() -> int = bump(Vec3(x: 1, y: 2, z: 3)).x
  + bump_union(true, Vec3(x: 1, y: 2, z: 3), Vec2(x: 4, y: 5))
  + tag_secret(4)
  + nested_mc(1)
  + bump_nested(PairV(a: Vec2(x: 1, y: 2), b: 3));
"#;
    let val = run_entry(src)?;
    assert_eq!(val, Value::Int(25.into()));
    Ok(())
}

#[test]
fn elab_with_field_type_narrowing_preserves_dismantle_layout()
-> Result<(), Box<dyn std::error::Error>> {
    // Regression: updating a record field whose ZirType changes from scalar to
    // heap-refcounted (or vice versa) in a multi-field `with` chain must NOT
    // stamp the final post-`with` record layout onto intermediate `RecordWith`
    // values, which would mismatch `base`'s residual-shell bitmask during
    // Perceus dismantling verification (`InvalidDismantle`).
    let src = r#"
struct Boxed { tag: int | [int], items: [int], extra: [int] }
flip(b: Boxed) -> Boxed = b with {
  tag = [b.items.len],
  items = b.items.push(1),
  extra = b.extra.push(2)
};
main() -> int {
  b0 = Boxed(tag: 0, items: [10], extra: [20]);
  b1 = flip(b0);
  b1.items.len + b1.extra.len
}
"#;
    let val = run_entry(src)?;
    assert_eq!(val, Value::Int(4.into()));
    Ok(())
}
