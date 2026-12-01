//! Targeted edge-case and branch coverage tests for incremental guarded
//! or-pattern overlap indexing, flat atom-union projection/narrowing,
//! payload-preserving failure-atom repairs, and `failure::bind_pat_type`.

use std::error::Error;

use zed_check::diag::{E_GUARDED_OR_PAT_OVERLAP, E_UNHANDLED_FAILURE};
use zed_check::failure::bind_pat_type;
use zed_check::repairs::{FailureRepairRequest, synthesize_failure_repairs};
use zed_check::{TypeEnv, check_module_source, standard_prelude_with_collections};
use zed_intern::Interner;
use zed_resolve::resolve_unit;
use zed_span::{BytePos, FileId, Span};
use zed_syntax::ast::{Decl, Expr, Pat, PatField};
use zed_syntax::parse_module;
use zed_types::TypeArena;

type TestRes = Result<(), Box<dyn Error>>;

fn check_codes(src: &str) -> Vec<String> {
    let mut interner = Interner::new();
    let (_p, _r, t) = check_module_source(FileId(0), src, &mut interner);
    t.diags
        .as_slice()
        .iter()
        .map(|d| d.code.as_str().to_owned())
        .collect()
}

#[test]
fn flat_atom_union_index_and_guarded_overlap_buckets_are_sound() -> TestRes {
    // 1. Flat >= 4-variant atom union exercises `FlatAtomUnionIndex` for both
    // `match_bind` narrowing (`payload == any`, `payload != any`, duplicate tags,
    // missing tag, non-atom pattern fallback) and `match_sound` payload lookup.
    let flat_union = r#"
f1(x: #a | #b(int) | #c(int) | #d(int)) -> int = match x {
    (#b(v) | #c(v) | #d(v)) where v > 0 -> v,
    _ -> 0,
};

f2(x: #a | #b(int) | #b(bool) | #c((int, int)) | #d(int)) -> int = match x {
    (#c((v, 1)) | #d(v)) where v > 0 -> v,
    (#b(v) | #d(v)) -> 1,
    (#a | #z(v)) -> 0,
    _ -> 0,
};

f3(x: #a | #b(int) | #c(int) | #d(int)) -> int = match x {
    ((v is #a) | #b(v) | #c(v) | #d(v)) -> 1,
};

f4(x: #a(int) | #b(int) | #c((int, int)) | #d(int) | #e(int)) -> int = match x {
    (#a(v) | #b(v) | #c((v, 1)) | #d(v) | #z(v)) -> v,
    _ -> 0,
};
"#;
    let mut interner = Interner::new();
    let (p, r, t) = check_module_source(FileId(0), flat_union, &mut interner);
    assert!(p.errors.is_empty() && r.errors.is_empty());
    // `f1` and `f3` are well-typed; `f2` intentionally triggers binding mismatch on `(#a | #z(v))`.
    assert!(t.has_errors());

    // 2. GuardedOverlapIndex buckets: BoolLit, IntRange (disjoint, predecessor overlap,
    // successor scan/break, overlapping-range wide fallback), DiscRecord (same/diff/missing field),
    // BareAtom, and unbounded Int -> Wide.
    let overlap_cases = [
        // BoolLit overlap
        r#"f(b: bool) -> int = match b { ((x is true) | (x is false) | (x is true)) where x -> 1, _ -> 0 };"#,
        // IntRange disjoint successor break then overlap via successor
        r#"f(n: int) -> int = match n { ((x is int[10..=20]) | (x is int[0..=5]) | (x is int[30..=40]) | (x is int[15..=35])) where x > 0 -> x, _ -> 0 };"#,
        // IntRange strict-disjointness fallback: `[0,100]` then `[10,20]` (disjoint from ctx `0..=5 | 50..=60`)
        // then `[50,60]` MUST still detect overlap with `[0,100]`!
        r#"f(n: int[0..=5] | int[50..=60]) -> int = match n { ((x is int[0..=100]) | (x is int[10..=20]) | (x is int[50..=60])) where x >= 0 -> x, _ -> 0 };"#,
        // IntRange reversed insertion order: `[50,60]` then `[10,20]` then `[0,100]`
        r#"f(n: int) -> int = match n { ((x is int[50..=60]) | (x is int[10..=20]) | (x is int[0..=100])) where x >= 0 -> x, _ -> 0 };"#,
        // Unbounded Int -> Wide
        r#"f(n: int) -> int = match n { ((x is int) | (x is int[1..=5])) where x > 0 -> x, _ -> 0 };"#,
        // DiscRecord same tag overlap + missing disc field -> Wide
        r#"f(r: { tag: #a, v: int } | { tag: #b, v: int }) -> int = match r { ({ tag: #a, v: x } | { tag: #b, v: x } | { tag: #a, v: x }) where x > 0 -> x, _ -> 0 };"#,
        r#"f(r: { tag: #a, v: int } | { other: #b, v: int }) -> int = match r { ({ tag: #a, v: x } | { other: #b, v: x } | { tag: #a, v: x }) where x > 0 -> x, _ -> 0 };"#,
        // BareAtom bucket in guarded or-chain
        r#"f(x: #a | #b(int)) -> int = match x { (#a | #b(v) | #a) where true -> 1, _ -> 0 };"#,
    ];
    for src in overlap_cases {
        let codes = check_codes(src);
        assert!(
            codes.iter().any(|c| c == E_GUARDED_OR_PAT_OVERLAP),
            "expected E_GUARDED_OR_PAT_OVERLAP for:\n{src}\ngot: {codes:?}"
        );
    }

    // Disjoint IntRange and DiscRecord guarded or-patterns must NOT emit overlap.
    let disjoint_cases = [
        r#"f(n: int) -> int = match n { ((x is int[10..=20]) | (x is int[0..=5]) | (x is int[30..=40])) where x > 0 -> x, _ -> 0 };"#,
        r#"f(r: { tag: #a, v: int } | { tag: #b, v: int }) -> int = match r { ({ tag: #a, v: x } | { tag: #b, v: x }) where x > 0 -> x, _ -> 0 };"#,
    ];
    for src in disjoint_cases {
        let codes = check_codes(src);
        assert!(
            codes.is_empty(),
            "expected zero errors for disjoint guarded or-pattern:\n{src}\ngot: {codes:?}"
        );
    }
    Ok(())
}

#[test]
fn failure_repairs_widen_all_payload_kinds_and_recheck_cleanly() -> TestRes {
    // Every case triggers E_UNHANDLED_FAILURE whose return-widening repair MUST
    // apply cleanly and re-typecheck with zero errors.
    let cases = [
        ("f() -> int = #oops(true);\n", "#oops(bool)"),
        ("f() -> int = #oops(1.5);\n", "#oops(f64)"),
        ("f(x: f32) -> int = #oops(x);\n", "#oops(f32)"),
        ("f(x: f16) -> int = #oops(x);\n", "#oops(f16)"),
        ("f(x: bf16) -> int = #oops(x);\n", "#oops(bf16)"),
        ("f(n: int) -> int = #oops(n * 2);\n", "#oops(int)"),
        ("f() -> int = #oops((1, true));\n", "#oops((int, bool))"),
        ("f() -> int = #oops([1, 2]);\n", "#oops([int])"),
        ("f(s: Set(int)) -> int = #oops(s);\n", "#oops(Set(int))"),
        ("f() -> int = #oops({ x: 1 });\n", "#oops({ x: int })"),
        ("f(a: any) -> int = #oops(a);\n", "#oops(any)"),
        ("f() -> int = #outer(#inner(1));\n", "#outer(#inner(int))"),
        (
            "f(b: bool) -> int = if b { #oops(1) } else { #oops(true) };\n",
            "#oops(bool | int)",
        ),
        (
            "f(b: bool) -> int | #ok = if b { #ok } else { #oops(7) };\n",
            "#oops(int)",
        ),
        // Function return type requires parenthesizing `(int -> int) | #oops(int)`.
        ("f() -> int -> int = #oops(7);\n", ") | #oops(int)"),
    ];
    for (src, needle) in cases {
        let mut interner = Interner::new();
        let (p, _r, t) = check_module_source(FileId(0), src, &mut interner);
        assert!(
            p.errors.is_empty(),
            "parse errors for {src}: {:?}",
            p.errors
        );
        let diag = t
            .diags
            .as_slice()
            .iter()
            .find(|d| d.code == E_UNHANDLED_FAILURE)
            .ok_or_else(|| format!("missing E_UNHANDLED_FAILURE for {src}"))?;
        let widen = diag
            .repairs
            .iter()
            .find(|opt| opt.description.contains("widen"))
            .ok_or_else(|| format!("missing widen repair for {src}"))?;
        assert!(
            widen.edits.iter().any(|e| e.replacement.contains(needle)),
            "for `{src}` expected `{needle}` in {:?}",
            widen.edits
        );
        let patched = widen.apply(src, FileId(0))?;
        let mut i2 = Interner::new();
        let (p2, _r2, t2) = check_module_source(FileId(0), &patched, &mut i2);
        assert!(
            p2.errors.is_empty() && !t2.has_errors(),
            "patched `{patched}` failed: parse={:?} diags={:?}",
            p2.errors,
            t2.diags.as_slice()
        );
    }

    // Absent tag in multi-tag `else` gets `never` payload (unioned with present tag's `int`).
    let absent_tag = r#"
g() -> int | #a(int) = #a(5);
h() -> int = g() else (#a(x) | #b(x)) -> x + 1;
"#;
    assert!(check_codes(absent_tag).is_empty());

    // Direct call to public `synthesize_failure_repairs` covers fallback tag-only widening.
    let mut interner = Interner::new();
    let arena = TypeArena::new();
    let tag = interner.intern("boom");
    let src = "f() -> int = #boom;\n";
    let repairs = synthesize_failure_repairs(
        &arena,
        &interner,
        FailureRepairRequest {
            source: Some(src),
            expr_span: Span::new(FileId(0), BytePos(13), BytePos(18)),
            expected: arena.int_ty,
            unhandled_tags: &[tag],
            ret_annot_span: Some(Span::new(FileId(0), BytePos(7), BytePos(10))),
            div_origin: None,
        },
    );
    assert!(
        repairs
            .iter()
            .any(|opt| opt.edits.iter().any(|e| e.replacement == " | #boom"))
    );
    Ok(())
}

#[test]
fn failure_bind_pat_type_handles_all_simple_pattern_shapes() -> TestRes {
    let src = r#"
f(x: int | #a(int) | #b((int, bool))) -> int = match x {
    (n is int) -> n,
    #a(p) -> p,
    #b(q, r) -> q,
    y -> 0,
};
"#;
    let mut interner = Interner::new();
    let mut parsed = parse_module(FileId(0), src, &mut interner);
    let prelude = standard_prelude_with_collections(&mut interner);
    let resolved = resolve_unit(&parsed.arena, &parsed.top_decls, &interner, &prelude);

    let mut env = TypeEnv::new(&resolved, &mut interner);
    let a = interner.intern("a");
    let b = interner.intern("b");
    let pair = env.arena.tuple([env.arena.int_ty, env.arena.bool_ty]);
    let ty_a = env.arena.atom_payload(a, env.arena.int_ty);
    let ty_b = env.arena.atom_payload(b, pair);
    let scrut_ty = env.arena.union([env.arena.int_ty, ty_a, ty_b]);

    let Some(Decl::Function { body, .. }) = parsed.arena.decl(parsed.top_decls[0]) else {
        return Err("expected fn decl".into());
    };
    let Some(Expr::Match { arms, .. }) = parsed.arena.expr(*body) else {
        return Err("expected match expr".into());
    };
    let arm_pats: Vec<_> = arms.iter().map(|arm| arm.pat).collect();
    for pid in arm_pats {
        bind_pat_type(&mut env, &parsed.arena, &resolved, pid, scrut_ty);
    }

    // Exercise `Pat::Atom` with named field and `Pat::Wild` directly via synthetic AST nodes.
    let sp = Span::synthetic();
    let wild = parsed.arena.alloc_pat(Pat::Wild, sp);
    let field_atom = parsed.arena.alloc_pat(
        Pat::Atom {
            name: a,
            positional: Vec::new(),
            fields: vec![PatField {
                name: b,
                pat: Some(wild),
                span: sp,
            }],
        },
        sp,
    );
    bind_pat_type(&mut env, &parsed.arena, &resolved, field_atom, ty_a);
    Ok(())
}
