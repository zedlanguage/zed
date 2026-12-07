//! Tests for `R2-03` `zed.pins` lockfile, framed BLAKE3 dependency byte-tree
//! hashing, alpha-normalized unit export hashing, nested block imports, and
//! struct constructor / prior field-default resolution.

use zed_hash::{Digest, Domain, Hasher};
use zed_intern::StringInterner;
use zed_resolve::{
    ByteEntryKind, PackageByteEntry, PinFile, PinKind, PinParseError, PreludeConfig, UnitGraph,
    WorkspaceUnitInput, compute_export_summaries, compute_unit_export_address,
    diff_export_summaries, extract_all_imports_from_ast, hash_package_byte_entries, resolve_unit,
    resolve_workspace,
};
use zed_span::FileId;
use zed_syntax::parse_module;

#[test]
fn verifies_pin_file_byte_tree_hash_export_invariance_and_nested_imports() {
    let d1 = Hasher::hash_str(Domain::Module, "alpha");
    let d2 = Hasher::hash_str(Domain::Module, "beta");
    let d3 = Hasher::hash_str(Domain::Source, "gamma");
    let text = format!(
        "unit {} math\nbytes {} vendor.geo\nprelude {} std.prelude\nfile {} data/a.txt\nproof {} keep.me\n",
        d1.to_hex(),
        d3.to_hex(),
        d2.to_hex(),
        d1.to_hex(),
        d2.to_hex()
    );
    let mut pf = PinFile::parse(FileId(0), &text).unwrap();
    assert_eq!(pf.entries.len(), 5);
    assert_eq!(pf.get(&PinKind::Unit, "math").unwrap().digest, d1);
    assert_eq!(
        pf.get(&PinKind::Unknown("proof".to_owned()), "keep.me")
            .unwrap()
            .digest,
        d2
    );
    pf.upsert(PinKind::Unit, "math".to_owned(), d2);
    assert_eq!(pf.get(&PinKind::Unit, "math").unwrap().digest, d2);
    assert!(pf.remove(&PinKind::File, "data/a.txt"));
    let formatted = pf.format_canonical();
    assert!(formatted.ends_with('\n'));
    assert_eq!(
        PinFile::parse(FileId(0), &formatted).unwrap().entries.len(),
        4
    );

    // Reject malformed lines, uppercase/bad digests, empty-segment lines, and duplicates.
    let bad_pins = format!(
        "\nonly_two {}\nunit  {} k\nunit {} dup\nunit {} dup\nunit {} badhex\n!bad {} k\n",
        d1.to_hex(),
        d1.to_hex(),
        d1.to_hex(),
        d2.to_hex(),
        d1.to_hex().to_uppercase(),
        d1.to_hex(),
    );
    let perrs = PinFile::parse(FileId(0), &bad_pins).unwrap_err();
    assert!(
        perrs
            .iter()
            .any(|e| matches!(e, PinParseError::MalformedLine { .. }))
    );
    assert!(
        perrs
            .iter()
            .any(|e| matches!(e, PinParseError::InvalidDigest { .. }))
    );
    assert!(
        perrs
            .iter()
            .any(|e| matches!(e, PinParseError::DuplicateEntry { .. }))
    );
    for e in &perrs {
        let _ = e.span();
        assert!(!e.to_string().is_empty());
    }
    assert_eq!(PinKind::Unit.to_string(), "unit");

    // Unsorted PinFile entries sort canonically in `format_canonical`.
    let mut unsorted_pf = PinFile::new();
    unsorted_pf.entries.push(zed_resolve::PinEntry {
        kind: PinKind::Unit,
        digest: d2,
        key: "z_mod".to_owned(),
        line: 1,
        span: zed_span::Span::synthetic(),
    });
    unsorted_pf.entries.push(zed_resolve::PinEntry {
        kind: PinKind::Bytes,
        digest: d1,
        key: "a_dep".to_owned(),
        line: 2,
        span: zed_span::Span::synthetic(),
    });
    let canon_sorted = unsorted_pf.format_canonical();
    assert!(canon_sorted.starts_with("bytes "));

    // Package byte tree hash is order-independent and distinguishes files vs symlinks.
    let e_a = PackageByteEntry {
        rel_path: "a.zed".to_owned(),
        kind: ByteEntryKind::File,
        content: b"x = 1;\n".to_vec(),
    };
    let e_b = PackageByteEntry {
        rel_path: "link".to_owned(),
        kind: ByteEntryKind::Symlink,
        content: b"a.zed".to_vec(),
    };
    let h1 = hash_package_byte_entries(&[e_a.clone(), e_b.clone()]);
    let h2 = hash_package_byte_entries(&[e_b, e_a.clone()]);
    assert_eq!(h1, h2);
    let e_b_file = PackageByteEntry {
        rel_path: "link".to_owned(),
        kind: ByteEntryKind::File,
        content: b"a.zed".to_vec(),
    };
    assert_ne!(h1, hash_package_byte_entries(&[e_a, e_b_file]));

    let hash_src = |src: &str| {
        let mut i = StringInterner::new();
        let p = parse_module(FileId(0), src, &mut i);
        assert!(p.errors.is_empty(), "{:?}", p.errors);
        (
            compute_unit_export_address(&p.arena, &p.top_decls, &i),
            compute_export_summaries(&p.arena, &p.top_decls, &i),
        )
    };
    let base = r#"
@checked
local helper(x: int) -> int = x + 1;
struct Base(U) { id: U }
struct Point(T) { import Base(T), x: T, local tag: int = 0 }
Point.read() -> int = this.tag;
type Alias = int[0..=9] | [int] | (int, bool) | { k: int } | #ok | (int -> int) | !int | Point(int);
pub_val: int = 7;
pub_fn(k: int = 1) -> int = k;
sig_only: int;
calc(positional a: int, positional b: int) -> int {
    local sub(k: int) -> int = k;
    a.stdout <- 1;
    top_port::out <- 2;
    sub(1);
    typed_v: int = pub_val + pub_fn(k: 2);
    tmp = helper(a) + b + typed_v + a.read() + a?.tag + a::size;
    arr = [tmp, 2];
    tup = (arr[0], 1.5, 3r, "s", true, #ok, -tmp, tmp is int, 0..=tmp, (+));
    rec = { k: tup, m: a ~helper~ b, p: a ~pub_fn~ b };
    upd = rec with { k = tup };
    lam = z -> z + 1;
    res = match [tmp] {
        [h, ..r] where h > 0 -> lam(h),
        Point(x:, tag: t) -> t,
        { k: } -> k,
        (q is int) -> q,
        #tag(v) -> v,
        (u | u) -> u,
        _ -> 0,
    };
    fl = for it in arr where it > 0 { it };
    el = (res + fl) else #err(e) -> e;
    if true { return el; } else { return 0; }
}
"#;
    let equiv = r#"
// Moved comments and reordered declarations!
calc(positional first: int, positional second: int) -> int {
    local sub2(j: int) -> int = j;
    first.stdout <- 1;
    top_port::out <- 2;
    sub2(1);
    typed_w: int = pub_val + pub_fn(k: 2);
    renamed_local = renamed_helper(first) + second + typed_w + first.read() + first?.tag + first::size;
    arr2 = [renamed_local, 2];
    tup2 = (arr2[0], 1.5, 3r, "s", true, #ok, -renamed_local, renamed_local is int, 0..=renamed_local, (+));
    rec2 = { k: tup2, m: first ~renamed_helper~ second, p: first ~pub_fn~ second };
    upd2 = rec2 with { k = tup2 };
    lam2 = w -> w + 1;
    res2 = match [renamed_local] {
        [h2, ..r2] where h2 > 0 -> lam2(h2),
        Point(x:, tag: t2) -> t2,
        { k: } -> k,
        (q2 is int) -> q2,
        #tag(v2) -> v2,
        (v | v) -> v,
        _ -> 0,
    };
    fl2 = for item in arr2 where item > 0 { item };
    el2 = (res2 + fl2) else #err(e2) -> e2;
    if true { return el2; } else { return 0; }
}
sig_only: int;
pub_fn(k: int = 1) -> int = k;
pub_val: int = 7;
type Alias = int[0..=9] | [int] | (int, bool) | { k: int } | #ok | (int -> int) | !int | Point(int);
Point.read() -> int = this.tag;
struct Point(T) { import Base(T), x: T, local tag: int = 0 }
struct Base(U) { id: U }
@checked
local renamed_helper(z: int) -> int = z + 1;
"#;
    let (h_base, s_base) = hash_src(base);
    let (h_equiv, _) = hash_src(equiv);
    assert_eq!(h_base, h_equiv);

    let changed_helper = base.replace("x + 1", "x + 2");
    let (h_chg_helper, s_chg) = hash_src(&changed_helper);
    assert_ne!(h_base, h_chg_helper);
    assert!(
        diff_export_summaries(&s_base, &s_chg)
            .iter()
            .any(|d| d.contains("changed func `calc`"))
    );

    let (_, s_small) = hash_src("a() -> int = 1;\n");
    let (_, s_other) = hash_src("b() -> int = 2;\n");
    let diff = diff_export_summaries(&s_small, &s_other);
    assert!(diff.iter().any(|d| d.contains("removed func `a`")));
    assert!(diff.iter().any(|d| d.contains("added func `b`")));

    let (h_named1, _) = hash_src("f(a: int, b: int) -> int = a + b;\n");
    let (h_named2, _) = hash_src("f(x: int, b: int) -> int = x + b;\n");
    assert_ne!(h_named1, h_named2);
    let (h_one1, _) = hash_src("g(positional x: int) -> int = x;\n");
    let (h_one2, _) = hash_src("g(positional y: int) -> int = y;\n");
    assert_ne!(h_one1, h_one2);

    // Nested block-scoped imports across if/match/else/lambda/for/bind/return.
    let mut ni = StringInterner::new();
    let dep_p = parse_module(FileId(0), "val = 7;\n", &mut ni);
    let use_p = parse_module(
        FileId(1),
        r#"
@checked
top_val = 1;
f(flag: bool, xs: [int]) -> int {
    a = if flag { import dep; dep.val } else { 0 };
    b = match a { _ -> { import dep; dep.val } };
    c = (b else #err -> { import dep; dep.val });
    lam = x -> { import dep; x + dep.val };
    lp = for it in xs { import dep; it + dep.val };
    return lam(c) + lp;
}
"#,
        &mut ni,
    );
    assert!(use_p.errors.is_empty(), "{:?}", use_p.errors);
    let all_imps = extract_all_imports_from_ast(&use_p.arena, &use_p.top_decls);
    assert_eq!(all_imps.len(), 5);
    let mut ng = UnitGraph::new();
    let u_dep = ng.add_unit(vec![ni.intern("dep")]);
    let u_use = ng.add_unit(vec![ni.intern("use_mod")]);
    let prel = PreludeConfig::standard(&mut ni);
    let nws = resolve_workspace(
        &mut ng,
        &[
            WorkspaceUnitInput {
                unit: u_dep,
                arena: &dep_p.arena,
                top_decls: &dep_p.top_decls,
            },
            WorkspaceUnitInput {
                unit: u_use,
                arena: &use_p.arena,
                top_decls: &use_p.top_decls,
            },
        ],
        &ni,
        &prel,
    );
    assert!(!nws.has_errors(), "{:?}", nws.errors);
    let _ = Digest::ZERO;
}

#[test]
fn resolves_struct_ctor_calls_qualified_ctors_and_prior_struct_field_defaults() {
    let mut interner = StringInterner::new();
    let geo_src = r#"
struct Point { x: int = 1, y: int = x }
local struct Hidden { z: int }
use_hidden(h: Hidden) -> int = h.z;
"#;
    let app_src = r#"
import geo as g;
struct Rect { w: int = 2, h: int = w }
make() -> Rect {
    p = g.Point(x: 3, y: 4);
    r = Rect(w: p.x, h: p.y);
    return r;
}
"#;
    let gp = parse_module(FileId(0), geo_src, &mut interner);
    let ap = parse_module(FileId(1), app_src, &mut interner);
    assert!(gp.errors.is_empty());
    assert!(ap.errors.is_empty());
    let mut g = UnitGraph::new();
    let ug = g.add_unit(vec![interner.intern("geo")]);
    let ua = g.add_unit(vec![interner.intern("app")]);
    let prel = PreludeConfig::standard(&mut interner);
    let ws = resolve_workspace(
        &mut g,
        &[
            WorkspaceUnitInput {
                unit: ug,
                arena: &gp.arena,
                top_decls: &gp.top_decls,
            },
            WorkspaceUnitInput {
                unit: ua,
                arena: &ap.arena,
                top_decls: &ap.top_decls,
            },
        ],
        &interner,
        &prel,
    );
    assert!(!ws.has_errors(), "unexpected errors: {:?}", ws.errors);

    let bad = parse_module(
        FileId(2),
        "struct Bad { a: int = b, b: int = a }\n",
        &mut interner,
    );
    let bad_res = resolve_unit(&bad.arena, &bad.top_decls, &interner, &prel);
    assert!(bad_res.has_errors());

    // Private `local struct Hidden` cannot be constructed via `g.Hidden(...)`.
    let priv_app = parse_module(
        FileId(3),
        "import geo as g;\nfail() -> int = g.Hidden(z: 1);\n",
        &mut interner,
    );
    let mut g2 = UnitGraph::new();
    let ug2 = g2.add_unit(vec![interner.intern("geo")]);
    let ua2 = g2.add_unit(vec![interner.intern("priv_app")]);
    let ws2 = resolve_workspace(
        &mut g2,
        &[
            WorkspaceUnitInput {
                unit: ug2,
                arena: &gp.arena,
                top_decls: &gp.top_decls,
            },
            WorkspaceUnitInput {
                unit: ua2,
                arena: &priv_app.arena,
                top_decls: &priv_app.top_decls,
            },
        ],
        &interner,
        &prel,
    );
    assert!(
        ws2.errors
            .iter()
            .any(|e| matches!(e, zed_resolve::ResolveError::PrivateItem { .. }))
    );
}

#[test]
fn covers_export_hash_extended_ast_types_patterns_and_errors() {
    use zed_span::Span;
    use zed_syntax::ast::{AstArena, BindTarget, Decl, Expr, Pat, Stmt, Type};

    let mut interner = StringInterner::new();
    let src = r#"
local op_mix(positional a: int, positional b: int) -> int = a + b;
struct Base(positional T) { x: T }
struct Derived { import Base(int), y: int = 1 }
type Wrapped = Base(int);
type NumRange = int[0..=10];
type OpenRange = int[0..];
type UpperRange = int[_..=10];
type Combo = (int | string) & !bool;
type Rec = { a: int, b: string };
type FnTy = int -> int;
type TagTy = #ok;
@doc(note: "hi")
f(v: any) -> int = {
    z = 1 ~op_mix~ 2;
    m = match v {
        (a, b) -> a + b,
        [single] -> single,
        [h, ..tail] -> h,
        #ok(x: v1) -> v1,
        #ok(p1) -> p1,
        Derived(y:) -> y,
        { a: k } -> k,
        (n is int) -> n,
        (1 | 2) -> 3,
        _ -> z
    };
    g(v:) + m
};
_ = print("wild-bind");
"#;
    let parsed = parse_module(FileId(0), src, &mut interner);
    assert!(
        parsed.errors.is_empty(),
        "parse errors: {:?}",
        parsed.errors
    );
    let d1 = compute_unit_export_address(&parsed.arena, &parsed.top_decls, &interner);

    // Rename local infix helper & match binders — export digest must stay identical.
    let src_renamed = r#"
local helper_renamed(positional p: int, positional q: int) -> int = p + q;
struct Base(positional T) { x: T }
struct Derived { import Base(int), y: int = 1 }
type Wrapped = Base(int);
type NumRange = int[0..=10];
type OpenRange = int[0..];
type UpperRange = int[_..=10];
type Combo = (int | string) & !bool;
type Rec = { a: int, b: string };
type FnTy = int -> int;
type TagTy = #ok;
@doc(note: "hi")
f(v: any) -> int = {
    w = 1 ~helper_renamed~ 2;
    r = match v {
        (c, d) -> c + d,
        [one] -> one,
        [first, ..rest] -> first,
        #ok(x: v2) -> v2,
        #ok(p2) -> p2,
        Derived(y:) -> y,
        { a: k2 } -> k2,
        (num is int) -> num,
        (1 | 2) -> 3,
        _ -> w
    };
    g(v:) + r
};
_ = print("wild-bind");
"#;
    let parsed2 = parse_module(FileId(1), src_renamed, &mut interner);
    assert!(parsed2.errors.is_empty());
    let d2 = compute_unit_export_address(&parsed2.arena, &parsed2.top_decls, &interner);
    assert_eq!(d1, d2);

    // Wild-target bind in `scan_unit_direct_capabilities` yields `"<bind>"`.
    let caps =
        zed_resolve::scan_unit_direct_capabilities(&parsed.arena, &parsed.top_decls, &interner);
    assert!(caps.iter().any(|(name, _)| name == "<bind>"));

    // Synthetic error nodes in `AstArena` cover `Stmt::Error`, `Expr::Error`,
    // `Type::Error`, and `Pat::Wild` fallback arms deterministically.
    let mut arena = AstArena::new();
    let s = Span::synthetic();
    let e_err = arena.alloc_expr(Expr::Error, s);
    let t_err = arena.alloc_type(Type::Error, s);
    let _p_wild = arena.alloc_pat(Pat::Wild, s);
    let st_err = arena.alloc_stmt(Stmt::Error, s);
    let blk = arena.alloc_expr(
        Expr::Block {
            stmts: vec![st_err],
            tail: Some(e_err),
        },
        s,
    );
    let sym = interner.intern("err_fn");
    let decl_fn = arena.alloc_decl(
        Decl::Function {
            local: false,
            name: sym,
            params: Vec::new(),
            ret_ty: Some(t_err),
            body: blk,
            tests: Vec::new(),
        },
        s,
    );
    let decl_bind_wild = arena.alloc_decl(
        Decl::Bind {
            local: false,
            targets: vec![BindTarget::Wild],
            ty: None,
            value: e_err,
        },
        s,
    );
    let digest_syn = compute_unit_export_address(&arena, &[decl_fn, decl_bind_wild], &interner);
    assert_eq!(digest_syn.to_hex().len(), 64);
}
