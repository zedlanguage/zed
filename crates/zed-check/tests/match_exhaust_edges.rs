//! Targeted edge-case tests for `zed-check` `exhaust` diagnostics, repairs,
//! closure capture over R2 patterns, ZIR elaboration, and `KernelOracle`
//! execution of every R2 pattern shape (`R2-02`).

use zed_check::diag::{
    E_DUPLICATE_FIELD, E_GUARDED_OR_PAT_OVERLAP, E_INVALID_RANGE, E_NON_EXHAUSTIVE_MATCH,
    E_OR_PAT_BINDING_MISMATCH, E_UNREACHABLE_MATCH_ARM,
};
use zed_check::{check_module_source, check_unit, elaborate_checked, elaborate_module_source};
use zed_intern::Interner;
use zed_kernel::Value;
use zed_num::Int;
use zed_resolve::{PreludeConfig, resolve_unit};
use zed_span::FileId;
use zed_syntax::parse_module;

fn check(src: &str) -> (Interner, zed_check::TypedUnit) {
    let mut interner = Interner::new();
    let (_p, _r, typed) = check_module_source(FileId(0), src, &mut interner);
    (interner, typed)
}

fn codes(typed: &zed_check::TypedUnit) -> Vec<&str> {
    typed
        .diags
        .as_slice()
        .iter()
        .map(|d| d.code.as_str())
        .collect()
}

#[test]
fn match_pat_bind_or_and_repair_edge_diagnostics() {
    // 1. Named-field atom pattern, rational literal pattern, invalid ranges, duplicate fields,
    //    and unknown struct constructor pattern.
    let src_edges = r#"
f(x: rat) -> int = match x {
    0.5r -> 1,
    -0.5r -> 2,
    0.5r -> 3,
    _ -> 0,
};
g(x: int) -> int = match x {
    ("a"..=5) -> 1,
    (0..=1.5) -> 2,
    (0..<1.5) -> 3,
    (5..=1) -> 4,
    (0..) -> 5,
    _ -> 0,
};
h(p: { x: int, y: int }) -> int = match p {
    { x: 1, x: 2 } -> 1,
    _ -> 0,
};
k(v: #pt({ x: int, y: int })) -> int = match v {
    #pt(x: 0, y:) -> y,
    #pt(x:, y:) -> x + y,
};
helper_fn(x: int) -> int = x;
u(v: { x: int }) -> int = match v {
    MissingStruct(x: 1) -> 1,
    helper_fn(x: 1) -> 2,
    _ -> 0,
};
"#;
    let (_i, t) = check(src_edges);
    let cs = codes(&t);
    assert!(cs.contains(&E_UNREACHABLE_MATCH_ARM), "codes: {cs:?}");
    assert!(cs.contains(&E_INVALID_RANGE), "codes: {cs:?}");
    assert!(cs.contains(&E_DUPLICATE_FIELD), "codes: {cs:?}");

    // 2. List patterns with rest binder (both empty and non-empty items) on `[int]` and `any`.
    let src_list = r#"
list_pat(xs: [int], a: any) -> int = {
    local r1 = match xs {
        [h, ..rest] -> h,
        [..all] -> 0,
        _ -> 1,
    };
    local r2 = match a {
        [x, ..ys] -> 1,
        _ -> 0,
    };
    r1 + r2
};
"#;
    let (_i, t_list) = check(src_list);
    assert!(!t_list.has_errors(), "diags: {:?}", t_list.diags.as_slice());

    // 3. Guarded nested or-pattern overlap + binder mismatch where alt 1 binds but alt 0 does not
    //    + guarded top-level or-pattern with shorthand record/atom fields & no-binder guarded or.
    let src_or = r#"
nested_overlap(p: (int, int)) -> int = match p {
    (a, ((n is int[0..=5]) | (n is int[3..=8]))) where n > 0 -> a + n,
    _ -> 0,
};
mismatch_right(x: #a(int) | #b(int)) -> int = match x {
    (#a(_) | #b(v)) -> 1,
};
guarded_rec(x: { a: int, b: int }) -> int = match x {
    ({ a: 1, b: } | { a: 1, b: }) where b > 0 -> b,
    _ -> 0,
};
guarded_atom_fields(x: #pt({ a: int, b: int })) -> int = match x {
    (#pt(a: 1, b:) | #pt(a: 1, b:)) where b > 0 -> b,
    _ -> 0,
};
guarded_no_bind(x: #a | #b) -> int = match x {
    (#a | #b) where true -> 1,
    _ -> 0,
};
guarded_int_no_bind(x: int) -> int = match x {
    (1 | 2) where true -> 1,
    _ -> 0,
};
guarded_three_ov(x: int) -> int = match x {
    ((n is int[0..=5]) | (n is int[3..=8]) | (n is int[4..=9])) where n > 0 -> n,
    _ -> 0,
};
guarded_nested_disj(p: (int, #a(int) | #b(int))) -> int = match p {
    (a, (#a(v) | #b(v))) where v > 0 -> a + v,
    _ -> 0,
};
or_inside_atom_field(v: #pt({ a: int, b: int })) -> int = match v {
    #pt(a: (1 | 2), b:) -> b,
    #pt(a:, b:) -> a + b,
};
"#;
    let (_i, t_or) = check(src_or);
    let c_or = codes(&t_or);
    assert!(c_or.contains(&E_GUARDED_OR_PAT_OVERLAP), "codes: {c_or:?}");
    assert!(c_or.contains(&E_OR_PAT_BINDING_MISMATCH), "codes: {c_or:?}");

    // Also test malformed unclosed match brace (exercises `match_closing_insert_span` None branch)
    // and TypeRefusal propagation in `match_check` + `match_or` via `CompoundDnfCrossProduct`.
    let (_i_bad, t_bad) = check("bad(x: #a | #b) -> int = match x { #a -> 1");
    assert!(t_bad.has_errors());
    let src_refusal = r#"
type Cross = ((int, bool) | (bool, int)) & ((int, true) | (bool, false));
ref1(x: Cross) -> int = match x {
    (is Cross) -> 1,
};
ref2(x: (int, bool)) -> int = match x {
    ((is Cross) | (is Cross)) -> 1,
    _ -> 0,
};
ref3(t: ((int, bool), int)) -> int = match t {
    (((is Cross) | (is Cross)), 1) -> 1,
    _ -> 0,
};
"#;
    let (_i_ref, t_ref) = check(src_refusal);
    assert!(t_ref.has_errors());

    // Direct `compute_lambda_captures` on `Pat::List` (both populated and empty `binder_defs`)!
    {
        use zed_check::elab::lower_closure::{
            CaptureInputs, CaptureScratch, compute_lambda_captures,
        };
        use zed_hash::FastHashMap;
        use zed_syntax::ast::{Expr, ExprId};

        let list_src = "host(cap: int, xs: [int]) -> int = { local f = (ys: [int]) -> match ys { [h, ..rest] -> h + cap, [..all] -> cap, _ -> 0 }; f(xs) };\n";
        let mut i_cap = Interner::new();
        let p_cap = parse_module(FileId(0), list_src, &mut i_cap);
        let pre = PreludeConfig::standard(&mut i_cap);
        let r_cap = resolve_unit(&p_cap.arena, &p_cap.top_decls, &i_cap, &pre);
        let mut bd = FastHashMap::default();
        for idx in 0..r_cap.defs.len() {
            let did = zed_resolve::DefId(u32::try_from(idx).unwrap_or(0));
            if let Some(d) = r_cap.defs.get(did) {
                bd.insert((d.name, d.span), did);
            }
        }
        let empty_bd = FastHashMap::default();
        let empty_loc = FastHashMap::default();
        let empty_sym = FastHashMap::default();
        for bmap in [&bd, &empty_bd] {
            let inp = CaptureInputs {
                ast: &p_cap.arena,
                resolved: &r_cap,
                binder_defs: bmap,
                outer_locals: &empty_loc,
                outer_scope_syms: &empty_sym,
                has_this: false,
            };
            let mut sc = CaptureScratch::with_defs(r_cap.defs.len());
            for idx in 0..p_cap.arena.expr_count() {
                let eid = ExprId(u32::try_from(idx).unwrap_or(0));
                if let Some(Expr::Lambda { params, body, .. }) = p_cap.arena.expr(eid) {
                    let _ = compute_lambda_captures(&inp, params, *body, &mut sc);
                }
            }
        }
    }

    // 4. Non-exhaustive in CheckMode::Synth, empty match, single-line no-trailing-comma match,
    //    and last-arm unreachable deletion without trailing comma; plus source = None repairs.
    let src_rep = r#"
empty_m(x: #a | #b) -> int = match x {};
single_line(x: #a | #b) -> int = match x { #a -> 1 };
synth_m(x: #a | #b) -> int = {
    local v = match x { #a -> 1 };
    v
};
last_unreach(x: #a | #b) -> int = match x {
    _ -> 1,
    #a -> 2
};
guarded_ov_top(x: int) -> int = match x {
    ((n is int[0..=5]) | (n is int[3..=8])) where n > 0 -> n,
    _ -> 0,
};
"#;
    let (_i, t_rep) = check(src_rep);
    let c_rep = codes(&t_rep);
    assert!(c_rep.contains(&E_NON_EXHAUSTIVE_MATCH), "codes: {c_rep:?}");
    assert!(c_rep.contains(&E_UNREACHABLE_MATCH_ARM), "codes: {c_rep:?}");
    for d in t_rep.diags.as_slice() {
        for r in &d.repairs {
            assert!(r.apply(src_rep, FileId(0)).is_ok());
        }
    }

    // Exercise `source = None` in `check_unit` (match_repairs early returns).
    let mut i_none = Interner::new();
    let parsed = parse_module(FileId(0), src_rep, &mut i_none);
    let prelude = PreludeConfig::standard(&mut i_none);
    let resolved = resolve_unit(&parsed.arena, &parsed.top_decls, &i_none, &prelude);
    let typed_none = check_unit(
        &parsed.arena,
        &parsed.top_decls,
        &resolved,
        &mut i_none,
        None,
    );
    assert!(typed_none.has_errors());
}

#[test]
fn closure_capture_and_full_r2_zir_kernel_differential_execution() {
    // Exercises closure capture over Pat::Is, Pat::Record (shorthand + explicit), Pat::Ctor,
    // Pat::Atom (named fields + positional), Pat::Or; PLUS full ZIR + RC + KernelOracle execution
    // of Bool/Int/Float/Rat/Str literals, Range(Through/Below/Open), Atom(bare/single/multi/fields),
    // Record (multi-field AND + Wild), Or (multi-binder + guarded), and Is (AnyAtom/Atom/Bool/Int/carrier).
    let src = r#"
struct Pair { x: int, y: int }

closure_pats(base: int, q: #pt({ a: int, b: int })) -> int = {
    local f = (p: Pair, u: int | #none) -> {
        local r1 = match p {
            Pair(x:, y: yy) -> x + yy + base,
        };
        local r2 = match q {
            #pt(a:, b: bb) -> a + bb,
        };
        local r3 = match u {
            (n is int) -> n,
            #none -> 0,
        };
        r1 + r2 + r3
    };
    f(Pair(x: 1, y: 2), 5)
};

scalar_and_range_pats(
    b: bool,
    n: int,
    q: rat,
    fl: f64,
    s: Utf8String,
    r: { a: int, b: int, c: int }
) -> int = {
    local rb = { k: b };
    local v1 = match rb {
        { k: true } -> 10,
        { k: false } -> 20,
    };
    local v2 = match n {
        (0..=5) -> 1,
        (6..<10) -> 2,
        (10..) -> 3,
        _ -> 4,
    };
    local rq = { v: q };
    local v3 = match rq {
        { v: 0.5r } -> 5,
        { v: -0.5r } -> 6,
        { v: _ } -> 7,
    };
    local rf = { v: fl };
    local v4 = match rf {
        { v: 1.5 } -> 8,
        { v: _ } -> 9,
    };
    local rs = { v: s };
    local v5 = match rs {
        { v: "ok" } -> 11,
        { v: _ } -> 12,
    };
    local v6 = match r {
        { a: 1, b: 2, c: } -> c,
        { a: _, b: _, c: _ } -> 0,
    };
    v1 + v2 + v3 + v4 + v5 + v6
};

atom_and_or_binders(
    sw: #pair(int, int) | #rev(int, int),
    k: #a(int) | #b(int),
    pt: #pt({ x: int, y: int }),
    pr: #pair(int, int)
) -> int = {
    local o1 = match sw {
        (#pair(x, y) | #rev(y, x)) -> x * 10 + y,
    };
    local o2 = match k {
        (#a(v) | #b(v)) where v > 0 -> v,
        _ -> 0,
    };
    local o3 = match pt {
        #pt(x: 0, y:) -> y,
        #pt(x:, y:) -> x + y,
    };
    local o4 = match pr {
        #pair(a, b) -> a + b,
    };
    o1 + o2 + o3 + o4
};

is_pat_variants(
    u: int | #ok | #err,
    a: #ok | #err,
    flag: bool,
    k: int,
    mb: bool | #none,
    mf: f64 | #none,
    mf32: f32 | #none,
    mq: rat | #none,
    ms: Utf8String | #none,
    mby: Bytes | #none,
    mun: () | #none
) -> int = {
    local r1 = match u {
        (is #_) -> 1,
        (n is int) -> n,
    };
    local r2 = match a {
        (is #ok) -> 10,
        _ -> 20,
    };
    local r3 = match flag {
        (is true) -> 100,
        _ -> 200,
    };
    local r4 = match k {
        (is 7) -> 7,
        (x is int) -> x,
    };
    local r5 = match mb {
        (b is bool) -> if b { 1 } else { 2 },
        (is #none) -> 0,
    };
    local r6 = match mf {
        (is f64) -> 1,
        (is #none) -> 0,
    };
    local r7 = match mq {
        (is rat) -> 1,
        (is #none) -> 0,
    };
    local r8 = match ms {
        (is Utf8String) -> 1,
        (is #none) -> 0,
    };
    local r9 = match mf32 {
        (is f32) -> 1,
        (is #none) -> 0,
    };
    local r10 = match mby {
        (is Bytes) -> 1,
        (is #none) -> 0,
    };
    local r11 = match mun {
        (is Unit) -> 1,
        (is #none) -> 0,
    };
    r1 + r2 + r3 + r4 + r5 + r6 + r7 + r8 + r9 + r10 + r11
};

ext_or_and_atoms(
    v: { tag: #a, x: int } | { tag: #b, x: int } | #one(int) | #two(int, int),
    t: (#x, int) | (#y, int),
    nested: #a(int) | #b(int) | #c(int)
) -> int = {
    local a = match v {
        ({ tag: #a, x: } | { tag: #b, x: } | #one(x) | #two(x, _)) where x > 0 -> x,
        _ -> 0,
    };
    local b = match t {
        ((#x, n) | (#y, n)) -> n,
    };
    local c = match nested {
        ((#a(n) | #b(n)) | #c(n)) -> n,
    };
    a + b + c
};

main() -> int = {
    local a = closure_pats(10, #pt({ a: 3, b: 4 }));
    local b = scalar_and_range_pats(true, 12, 0.5r, 1.5, "ok", { a: 1, b: 2, c: 3 });
    local c = scalar_and_range_pats(false, 7, -0.5r, 2.0, "no", { a: 9, b: 2, c: 3 });
    local d = atom_and_or_binders(#rev(3, 2), #b(4), #pt({ x: 0, y: 5 }), #pair(6, 7));
    local e = is_pat_variants(3, #ok, true, 7, true, 1.0, #none, 0.5r, "hi", #none, ());
    local f = ext_or_and_atoms({ tag: #b, x: 9 }, (#x, 2), #c(3))
        + ext_or_and_atoms(#one(4), (#y, 1), #b(2))
        + ext_or_and_atoms(#two(5, 6), (#x, 0), #a(1));
    a + b + c + d + e + f
};
"#;
    let mut interner = Interner::new();
    let (p, r, t) = check_module_source(FileId(0), src, &mut interner);
    assert!(p.errors.is_empty(), "parse errors: {:?}", p.errors);
    assert!(r.errors.is_empty(), "resolve errors: {:?}", r.errors);
    assert!(!t.has_errors(), "type errors: {:?}", t.diags.as_slice());
    let mut i2 = Interner::new();
    let (_parsed, _resolved, _typed, elab) =
        elaborate_module_source(FileId(0), src, &mut i2).expect("R2 elaboration must succeed");
    let val = elab
        .kernel
        .eval_entry(&mut i2)
        .expect("kernel execution must succeed");
    // a = 25, b = 40, c = 49, d = 45, e = 125, f = (9+2+3) + (4+1+2) + (5+0+1) = 27
    assert_eq!(
        val,
        Some(Value::Int(Int::from(25 + 40 + 49 + 45 + 125 + 27)))
    );
}

#[test]
fn unsupported_dynamic_is_and_range_and_list_patterns_return_clean_elab_errors() {
    // Dynamic `is` on multi-carrier unions, `any`, tuples, and structs now elaborates cleanly in Wave 2.
    let ok_cases = [
        // Multi-carrier dynamic `is` (`int | bool`)
        "f(x: int | bool) -> int = match x { (n is int) -> n, _ -> 0 };",
        // Compound type in `is` (tuple type)
        "f(x: (int, int)) -> int = match x { (is (int, int)) -> 1 };",
        // Named struct type in `is`
        "struct S { x: int }\nf(x: S) -> int = match x { (is S) -> 1 };",
    ];
    for src in ok_cases {
        let mut interner = Interner::new();
        let (parsed, resolved, typed) = check_module_source(FileId(0), src, &mut interner);
        assert!(
            !typed.has_errors(),
            "expected well-typed case:\n{src}\ndiags: {:?}",
            typed.diags.as_slice()
        );
        let res = elaborate_checked(&parsed.arena, &resolved, &typed, &interner);
        assert!(
            res.is_ok(),
            "expected Wave-2 elaboration Ok for:\n{src}\ngot: {res:?}"
        );
    }
    // Unresolved `any` and list+range match arm combinations still return clean ElabErrors.
    let err_cases = [
        "f(x: any) -> int = match x { (n is int) -> n, _ -> 0 };",
        "f(x: [int] | #a(int)) -> int = match x { #a(0..=5) -> 1, [a, ..rest] -> 2, _ -> 0 };",
    ];
    for src in err_cases {
        let mut interner = Interner::new();
        let (parsed, resolved, typed) = check_module_source(FileId(0), src, &mut interner);
        assert!(
            !typed.has_errors(),
            "expected well-typed case:\n{src}\ndiags: {:?}",
            typed.diags.as_slice()
        );
        let res = elaborate_checked(&parsed.arena, &resolved, &typed, &interner);
        assert!(res.is_err(), "expected clean ElabError for:\n{src}");
    }

    // Exercise `lower_unit_to_zir` directly for non-integer range bounds (still rejected),
    // while dynamic `is` inside tuple sub-pattern and always-false `is` carrier now lower cleanly.
    for bad_zir in [
        r#"f(x: int) -> int = match x { ("a"..=5) -> 1, _ -> 0 };"#,
        "f(x: int) -> int = match x { (0..=1.5) -> 1, _ -> 0 };",
    ] {
        let mut interner = Interner::new();
        let (parsed, resolved, typed) = check_module_source(FileId(0), bad_zir, &mut interner);
        let res = zed_check::elab::lower_unit_to_zir(
            &parsed.arena,
            &parsed.top_decls,
            &resolved,
            &typed,
            &interner,
        );
        assert!(res.is_err(), "expected ZIR ElabError for:\n{bad_zir}");
    }
    for ok_zir in [
        "f(t: (int, any)) -> int = match t { (1, (is int)) -> 1, _ -> 0 };",
        "f(x: int) -> int = match x { (is bool) -> 1, _ -> 0 };",
    ] {
        let mut i_ok = Interner::new();
        let (p_ok, r_ok, t_ok) = check_module_source(FileId(0), ok_zir, &mut i_ok);
        assert!(
            zed_check::elab::lower_unit_to_zir(&p_ok.arena, &p_ok.top_decls, &r_ok, &t_ok, &i_ok)
                .is_ok(),
            "expected ZIR lowering Ok for:\n{ok_zir}"
        );
    }
}
