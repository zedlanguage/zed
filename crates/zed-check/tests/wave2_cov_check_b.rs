//! Wave 2 upper-crate coverage suite B for `zed-check`:
//! Persistent stores (`persist_store_wire.rs`, `persist_store_wire/linear_ctrl.rs`,
//! `persist_store_wire/linear.rs`, `persist_store_wire/spec_parse.rs`,
//! `persist_store_wire/schema_check.rs`), runtime `compile(...)`
//! (`rt_compile_wire.rs`), and embedded user grammars
//! (`user_grammar_encode.rs`, `user_grammar_wire.rs`, `user_grammar_wire/register.rs`).

#![forbid(unsafe_code)]

use std::error::Error;

use zed_check::facet_wire::check_typed_unit_facets;
use zed_check::{check_unit, standard_prelude_with_collections};
use zed_intern::Interner;
use zed_resolve::resolve_unit;
use zed_span::FileId;
use zed_syntax::parse_module;

type TestRes = Result<(), Box<dyn Error>>;

fn check_src(src: &str) -> Result<(zed_check::TypedUnit, usize), Box<dyn Error>> {
    let mut interner = Interner::new();
    let parsed = parse_module(FileId(0), src, &mut interner);
    assert!(
        parsed.errors.is_empty(),
        "unexpected parse errors in:\n{src}\nerrors: {:?}",
        parsed.errors
    );
    let prelude = standard_prelude_with_collections(&mut interner);
    let resolved = resolve_unit(&parsed.arena, &parsed.top_decls, &interner, &prelude);
    let mut typed = check_unit(
        &parsed.arena,
        &parsed.top_decls,
        &resolved,
        &mut interner,
        Some(src),
    );
    check_typed_unit_facets(
        &mut typed,
        &parsed.arena,
        &parsed.top_decls,
        &resolved,
        &mut interner,
    );
    let errs = typed.diags.error_count();
    Ok((typed, errs))
}

#[test]
fn persist_store_linear_and_linear_ctrl_cover_all_control_flow_and_leak_paths() -> TestRes {
    // 1. Match arms disagree on consuming StoreTxn, match producing StoreTxn,
    //    if-condition leak, match-scrutinee leak, tuple packing leak, passed-as-value leak,
    //    double-consume, bare expr stmt leak, unconsumed leaving scope!
    let leak_cases = [
        // Match arms disagree on consuming linear StoreTxn
        r#"
main(flag: bool) -> int {
    s = store_open("v1:items:file:transactional:id=int!pk,v=int", "a.zdb") else _ -> 0;
    tx = store_begin(s) else _ -> 0;
    match flag {
        true -> store_commit(tx) else _ -> 0,
        false -> 0
    }
}
"#,
        // Match producing StoreTxn (and then committing)
        r#"
main(flag: bool) -> int {
    s = store_open("v1:items:file:transactional:id=int!pk,v=int", "a.zdb") else _ -> 0;
    tx = match flag {
        true -> store_begin(s) else _ -> 0,
        false -> store_begin(s) else _ -> 0
    };
    store_commit(tx) else _ -> 0
}
"#,
        // Unconsumed StoreTxn inside `if` condition
        r#"
main() -> int {
    s = store_open("v1:items:file:transactional:id=int!pk", "a.zdb") else _ -> 0;
    if (store_begin(s) else _ -> 0) == 0 { 1 } else { 2 }
}
"#,
        // Unconsumed StoreTxn in `match` scrutinee
        r#"
main() -> int {
    s = store_open("v1:items:file:transactional:id=int!pk", "a.zdb") else _ -> 0;
    match (store_begin(s) else _ -> 0) { 0 -> 1, _ -> 2 }
}
"#,
        // StoreTxn packed into tuple / array
        r#"
main() -> int {
    s = store_open("v1:items:file:transactional:id=int!pk", "a.zdb") else _ -> 0;
    p = (store_begin(s) else _ -> 0, 1);
    p[1]
}
"#,
        // StoreTxn passed as value to user function
        r#"
sink(x: int) -> int = x;
main() -> int {
    s = store_open("v1:items:file:transactional:id=int!pk", "a.zdb") else _ -> 0;
    sink(store_begin(s) else _ -> 0)
}
"#,
        // Double-consumed StoreTxn & use-after-consume in store_delete / store_txn_get
        r#"
main() -> int {
    s = store_open("v1:items:file:transactional:id=int!pk", "a.zdb") else _ -> 0;
    tx = store_begin(s) else _ -> 0;
    _c1 = store_commit(tx) else _ -> 0;
    _d = store_delete(tx, "k") else _ -> 0;
    _g = store_txn_get(tx, "k") else _ -> ({ id: 0 });
    store_rollback(tx) else _ -> 0;
    0
}
"#,
        // Bare expr statement producing StoreTxn + unconsumed leaving scope
        r#"
main() -> int {
    s = store_open("v1:items:file:transactional:id=int!pk", "a.zdb") else _ -> 0;
    store_begin(s) else _ -> 0;
    tx = store_begin(s) else _ -> 0;
    0
}
"#,
        // Loop body with initial tx, local leaked tx, primed tx', wild bind, bare expr tx, method/index/match/block child walk!
        r#"
main(xs: [int]) -> int {
    s = store_open("v1:items:file:transactional:id=int!pk", "a.zdb") else _ -> 0;
    loop i {
        initial acc = 0;
        initial tx_init = store_begin(s) else _ -> 0;
        tx_leak = store_begin(s) else _ -> 0;
        _ = store_begin(s) else _ -> 0;
        store_begin(s) else _ -> 0;
        _idx = xs[0];
        _mlen = xs.len();
        _m = match i { 0 -> 1, _ -> 2 };
        _b = { tmp = 1; tmp };
        while i < 2;
        acc' = acc + 1;
        tx_init' = tx_init;
    }
}
"#,
        // Direct store_begin(store_open(...)) returning StoreTxn from block tail unconsumed!
        r#"
helper(s: int) -> int {
    store_begin(s) else _ -> 0
}
main() -> int {
    s = store_open("v1:items:file:transactional:id=int!pk", "a.zdb") else _ -> 0;
    helper(s)
}
"#,
        // Cover `linear.rs` lines 62, 73, 107, 199, 228, 259, 305, 309 AND `linear_ctrl.rs` lines 102, 129, 186, 221, 230, 234!
        r#"
@pure
top_s = store_open("v1:items:file:transactional:id=int!pk", "a.zdb") else _ -> 0;
top_tx = store_begin(top_s) else _ -> 0;

leak_misc(xs: [int], not_tx: int, flag: bool) -> int {
    nested_fn() -> int = 1;
    _empty_lam = (z: int) -> z + 1;
    s = store_open("v1:items:file:transactional:id=int!pk", "a.zdb") else _ -> 0;
    _if = if (store_begin(s) else _ -> 0) { 1 } else { 2 };
    tx1 = store_begin(s) else _ -> 0;
    _p = store_put(tx1, "k", store_begin(s) else _ -> 0) else _ -> 0;
    _g = store_get(store_begin(s) else _ -> 0, "k") else _ -> 0;
    _c_nt = store_commit(not_tx) else _ -> 0;
    tx_cap = store_begin(s) else _ -> 0;
    _cap_lam = (x: int) -> {
        _n = xs.map((y: int) -> y);
        _m = match x { 0 -> tx_cap, _ -> tx_cap };
        _m
    };
    _lp = loop i {
        initial acc = 0;
        initial tx_t: int = store_begin(s) else _ -> 0;
        while i < 2;
        acc' = acc + 1;
        tx_t' = tx_t;
        acc
    };
    if flag {
        return store_begin(s) else _ -> 0;
    } else {
        nested_fn()
    }
}
main() -> int = leak_misc([1, 2], 0, false);
"#,
        // Top-level `store_open` binding (`schema_check.rs:200`) + direct `store_migrate` incompatibility & schema errors!
        r#"
top_s = store_open("v1:items:file:transactional:id=int!pk,v=int", "top.zdb") else _ -> 0;
main(unknown_s: int) -> int {
    _m1 = store_migrate(top_s, "v2:items:file:transactional:id=str!pk", "") else _ -> 0;
    _m2 = store_migrate(top_s, "v2:items:file:transactional:id=int!pk!null", "") else _ -> 0;
    _m3 = store_migrate(top_s, "v2:items:file:transactional:id=int!pk", 123) else _ -> 0;
    _m4 = store_migrate(1 + 2, "v2:items:file:transactional:id=int!pk", "") else _ -> 0;
    _m5 = store_migrate(unknown_s, "v2:items:file:transactional:id=int!pk", "") else _ -> 0;
    0
}
"#,
    ];
    for src in leak_cases {
        let _ = check_src(src)?;
    }
    Ok(())
}

#[test]
fn persist_store_spec_parse_schema_check_and_wire_cover_all_variants_and_errors() -> TestRes {
    // 1. Valid specs exercising ALL backends (`file`, `kv`, `postgres`), ALL strengths
    //    (`transactional`, `idempotent`, `raw`), ALL types (`int`, `i32`, `i64`, `f64`, `bool`,
    //    `str`, `str(32)`, `bytes`, `bytes(16)`, `ts`, `timestamp`), ALL column flags
    //    (`pk`, `uniq`, `null`, `default`), `uniq:idx=a+b;`, `store_delete`, `store_txn_get`,
    //    struct `with store(...)`, and ALL valid migration transforms
    //    (`convert:...->...:coalesce`, `backfill:...=...`, `rename:...->...`, `drop:...->...`, `drop:...`, `unique:...`)!
    let valid_specs_src = r#"
struct Item { id: int, code: Utf8String, raw: Bytes, ts: int, tag: Utf8String }
struct ItemV2 { id: int, code2: Utf8String, raw: Bytes, ts: int, extra: int }

main() -> int {
    s_kv = store_open("v1:items:kv:idempotent:id=int!pk,code=str(32)!uniq,raw=bytes(16)!null,ts=ts!default,tag=str|uniq:u_ct=code+tag;", "kv.zdb") else _ -> 0;
    s_pg = store_open("v1:items_pg:postgres:raw:id=i64!pk,t=timestamp,flag=bool,score=f64", "pg.zdb") else _ -> 0;
    tx = store_begin(s_kv) else _ -> 0;
    _p = store_put(tx, "k1", ({ id: 1, code: "a", raw: Bytes(1), ts: 0, tag: "t" })) else _ -> 0;
    _tg = store_txn_get(tx, "k1") else _ -> ({ id: 0, code: "", raw: Bytes(), ts: 0, tag: "" });
    _del = store_delete(tx, "k1") else _ -> 0;
    _cm = store_commit(tx) else _ -> 0;

    _m1 = store_migrate(
        s_kv,
        "v2:items:kv:idempotent:id=int!pk,code2=str(64)!uniq,raw=bytes(32),ts=ts!default,extra=int!default|uniq:u_c=code2",
        "rename:code->code2;convert:raw->raw:coalesce(0);backfill:extra=0;drop:tag->archived_tag;unique:u_c"
    ) else _ -> 0;
    _m2 = store_migrate(
        s_pg,
        "v2:items_pg:postgres:raw:id=i64!pk,t=timestamp,flag=bool",
        "drop:score"
    ) else _ -> 0;
    _cl1 = store_close(s_kv) else _ -> 0;
    _cl2 = store_close(s_pg) else _ -> 0;
    0
}
"#;
    let _ = check_src(valid_specs_src)?;

    // 2. ALL malformed schema spec & migration error branches in `spec_parse.rs` & `schema_check.rs`:
    let bad_specs = [
        "",
        "notver",
        "vABC:items:file:transactional:id=int!pk",
        "v1",
        "v1:items",
        "v1:items:bogus_backend:transactional:id=int!pk",
        "v1:items:file",
        "v1:items:file:bogus_strength:id=int!pk",
        "v1:items:file:transactional",
        "v1:items:file:transactional:badcol_no_eq",
        "v1:items:file:transactional:id=",
        "v1:items:file:transactional:id=int!pk!bogusflag",
        "v1:items:file:transactional:id=int!pk,s=str(nope)",
        "v1:items:file:transactional:id=int!pk,b=bytes(nope)",
        "v1:items:file:transactional:id=int!pk,x=unknown_ty",
        "v1:items:file:transactional:id=int!pk,a=int|baduniq",
        "v1:items:file:transactional:id=int!pk,a=int|uniq:no_eq",
        "v1:items:file:transactional:id=int!pk,a=int|uniq:u1=uninterned_col_xyz",
        "v1:items:file:transactional:id=int!pk,,a=int",
        "v1:items:file:transactional:id=int!null!pk",
    ];
    for spec in bad_specs {
        let src = format!(
            "main() -> int {{ s = store_open(\"{spec}\", \"x.zdb\") else _ -> 0; store_close(s) else _ -> 0 }}"
        );
        let _ = check_src(&src)?;
    }

    // 3. Malformed migrations + breaking migration without transforms!
    let bad_migs = [
        ("v2:items:file:transactional:id=int!pk", "convert:bad"),
        (
            "v2:items:file:transactional:id=int!pk",
            "convert:no_arrow:fn",
        ),
        ("v2:items:file:transactional:id=int!pk", "backfill:no_eq"),
        ("v2:items:file:transactional:id=int!pk", "rename:no_arrow"),
        ("v2:items:file:transactional:id=int!pk", "bogus:step"),
        ("v2:items:file:transactional:id=str!pk", ""),
        ("not_a_v2_spec", ""),
    ];
    for (v2, plan) in bad_migs {
        let src = format!(
            "main() -> int {{ s = store_open(\"v1:items:file:transactional:id=int!pk,v=int\", \"x.zdb\") else _ -> 0; store_migrate(s, \"{v2}\", \"{plan}\") else _ -> 0 }}"
        );
        let _ = check_src(&src)?;
    }

    // 4. `persist_store_wire.rs`: arity & arg-type mismatch errors for EVERY `store_*` builtin,
    //    plus `store_open` inlined into `store_begin`, plus struct-typed row!
    let wire_err_src = r#"
struct Row { id: int, name: Utf8String }
main() -> int {
    _e1 = store_open("only_one_arg");
    _e2 = store_open(123, "bad_first");
    _e3 = store_begin("not_int");
    _e4 = store_put(1, "k");
    _e5 = store_put("bad", 123, 456);
    _e6 = store_delete("bad", 123);
    _e7 = store_txn_get("bad", 123);
    _e8 = store_commit("bad");
    _e9 = store_rollback("bad");
    _e10 = store_get("bad", 123);
    _e11 = store_checkpoint("bad");
    _e12 = store_migrate("bad", 1, 2);
    _e13 = store_close("bad");
    _e14 = store_open(spec:);
    _inline = store_begin(store_open("v1:items:file:transactional:id=int!pk,name=str", "i.zdb") else _ -> 0);
    0
}
"#;
    let (_, w_errs) = check_src(wire_err_src)?;
    assert!(w_errs > 0);

    // 5. `persist_store_wire/linear{,_ctrl}.rs`: loop init/break/return/leaks, branch disagreement,
    //    multi-arm else, unconsumed scope exit, lambda capture inside block/match/map/field,
    //    DisplayExpr::{Set,Map}, and empty store_put/commit.
    let linear_extra = r#"
main(s: int, flag: bool) -> int {
    loop i {
        initial tx = store_begin(s);
        initial a, b = (0, 1);
        while i < 2;
        leaked = store_begin(s);
        (u, v) = store_begin(s);
        store_begin(s);
        tx' = store_put(tx, 1, 2);
        if i == 1 { break; };
        _ = (leaked, u, v, a, b);
        return 0;
    };
    t_br = store_begin(s);
    _ = if flag { store_commit(t_br); 1 } else { 2 };
    _ = (store_begin(s) else #a -> 1 else #b -> 2);
    tx2 = store_begin(s);
    f = () -> { z = match 1 { _ -> tx2 }; _ = { 1 -> z }; _ = z.x; z };
    _ = f();
    _ = { store_begin(s) };
    _ = { 1 -> store_begin(s) };
    _ = store_put();
    _ = store_commit();
    _ = store_begin(s);
    t_unconsumed = store_begin(s);
    _ = if false { store_rollback(t_unconsumed); 0 } else { 0 };
    return store_begin(s);
}
leak_at_body_end(s: int) -> int {
    _t = store_begin(s);
    0
}
TOP_LEAK = store_begin(0);
"#;
    let (_, lin_errs) = check_src(linear_extra)?;
    assert!(lin_errs > 0);

    // 6. Synthetic edge ASTs for `persist_store_wire/linear.rs`: empty match/else, non-block loop,
    //    missing ExprId/StmtId.
    {
        use zed_syntax::ast::{AstArena, Decl, DisplayExpr, Expr, ExprId, StmtId};
        let sp = zed_span::Span::synthetic();
        let mut i = Interner::new();
        let mut ast = AstArena::new();
        let b0 = ast.alloc_expr(Expr::Bool(true), sp);
        let e_empty_match = ast.alloc_expr(
            Expr::Match {
                scrutinee: b0,
                arms: Vec::new(),
            },
            sp,
        );
        let e_empty_else = ast.alloc_expr(
            Expr::Else {
                expr: b0,
                arms: Vec::new(),
            },
            sp,
        );
        let e_non_blk_loop = ast.alloc_expr(
            Expr::Loop {
                step_var: None,
                body: b0,
            },
            sp,
        );
        let e_map = ast.alloc_expr(Expr::Display(DisplayExpr::Map(vec![(b0, b0)])), sp);
        let e_blk_missing = ast.alloc_expr(
            Expr::Block {
                stmts: vec![StmtId(999)],
                tail: Some(ExprId(999)),
            },
            sp,
        );
        let top = ast.alloc_expr(
            Expr::Tuple(vec![
                e_empty_match,
                e_empty_else,
                e_non_blk_loop,
                e_map,
                e_blk_missing,
            ]),
            sp,
        );
        let sb_sym = i.intern("store_begin");
        let sb_callee = ast.alloc_expr(Expr::Name(sb_sym), sp);
        let sb_arg = ast.alloc_expr(Expr::Int(i.intern("0")), sp);
        let sb_call = ast.alloc_expr(
            Expr::Call {
                callee: sb_callee,
                args: vec![zed_syntax::ast::CallArg {
                    label: None,
                    value: Some(sb_arg),
                    span: sp,
                }],
            },
            sp,
        );
        let d_sb = ast.alloc_decl(Decl::Expr(sb_call), sp);
        let d_top = ast.alloc_decl(Decl::Expr(top), sp);
        let prelude = standard_prelude_with_collections(&mut i);
        let res = resolve_unit(&ast, &[d_sb, d_top], &i, &prelude);
        let mut typed = check_unit(&ast, &[d_sb, d_top], &res, &mut i, None);
        check_typed_unit_facets(&mut typed, &ast, &[d_sb, d_top], &res, &mut i);
    }
    Ok(())
}

#[test]
fn rt_compile_wire_covers_all_refusal_and_diagnostic_paths() -> TestRes {
    let cases = [
        // 0 args
        "main() -> int { _g = compile(); 0 }",
        // Named first arg
        "f(x: int) -> int = x; main() -> int { _g = compile(target: f); 0 }",
        // Non-callable first arg
        "main() -> int { _g = compile(42, 1); 0 }",
        // Too many static args
        "f(x: int) -> int = x; main() -> int { _g = compile(f, 1, 2); 0 }",
        // Static arg type mismatch
        "f(x: int, y: int) -> int = x + y; main() -> int { _g = compile(f, \"bad\"); 0 }",
        // Unknown named option & duplicate named option
        "f(x: int, y: int) -> int = x + y; main() -> int { _g = compile(f, 1, badOpt: 2); 0 }",
        "f(x: int, y: int) -> int = x + y; main() -> int { _g = compile(f, 1, workLimit: 10, workLimit: 20); 0 }",
        // Positional arg after named option
        "f(x: int, y: int) -> int = x + y; main() -> int { _g = compile(f, workLimit: 10, 1); 0 }",
        // Non-int workLimit / memLimit & non-positive StageLimits bound
        "f(x: int, y: int) -> int = x + y; main() -> int { _g = compile(f, 1, workLimit: \"no\"); 0 }",
        "f(x: int, y: int) -> int = x + y; main() -> int { _g = compile(f, 1, memLimit: \"no\"); 0 }",
        "f(x: int, y: int) -> int = x + y; main() -> int { _g = compile(f, 1, workLimit: 0); 0 }",
        // `@cryptosafe` target & caller forbidden, impure target + valid memLimit, `#untrusted` static arg
        "@cryptosafe\ncf(x: int, y: int) -> int = x + y;\n@cryptosafe\nmain() -> int { g = compile(cf, 1); g(2) }",
        "imp(x: int, y: int) -> int { _w = logWrite(\"hi\"); x + y }\nmain() -> int { g = compile(imp, 1, memLimit: 64); g(2) }",
        "f(x: int, y: int) -> int = x + y;\nmain() -> int { unt = 4 with taint(#untrusted); _s = 1 with taint(#secret); g = compile(f, unt); g(2) }",
        // Impure closure (`logWrite`), `#secret`-tainted target fn, and closures capturing `#secret`/`#untrusted` (`rt_compile_wire.rs:352,361,371,377`)!
        r#"
sec_f(x: int) -> int = x + (1 with taint(#secret));
main() -> int {
    sec = 3 with taint(#secret);
    unt = 4 with taint(#untrusted);
    _gs = compile((x: int) -> x + sec);
    _gu = compile((x: int) -> x + unt);
    _gs_dir = compile(((x: int) -> x + 1) with taint(#secret));
    _gu_dir = compile(((x: int) -> x + 1) with taint(#untrusted));
    _gio = compile((x: int) -> { _w = logWrite("hi"); x });
    _gsec = compile((x: int) -> x + 1, sec);
    _gt = compile(sec_f, 1);
    0
}
"#,
        // Punned/missing value arguments (`rt_compile_wire.rs:83,187`)!
        "f(x: int) -> int = x; main() -> int { _a = compile(target:); _b = compile(f, x:); 0 }",
    ];
    for src in cases {
        let (_, errs) = check_src(src)?;
        assert!(errs > 0, "expected rt_compile_wire error for:\n{src}");
    }
    Ok(())
}

#[test]
fn user_grammar_encode_wire_and_register_cover_all_char_classes_scalars_and_errors() -> TestRes {
    // Clean zero-error grammars hitting `user_grammar_encode.rs:136-138` (`Alnum`, `Space`, `Any`),
    // `:240` (`GrammarFacet::Bits`/`BitOrder` wildcard arm), and `:287` (uninterned capture field name)!
    let clean_cc_src = r#"
struct CleanAlnum grammar { unseen_alnum_xyz: alnum }
struct CleanSpace grammar { unseen_space_xyz: space }
struct CleanAny grammar { unseen_any_xyz: any }
main() -> int = 0;
"#;
    let (clean_cc_typed, clean_cc_errs) = check_src(clean_cc_src)?;
    assert_eq!(
        clean_cc_errs,
        0,
        "expected clean grammar encoding: {:?}",
        clean_cc_typed.diags.as_slice()
    );
    let clean_bits_src = r#"
struct CleanBits grammar {
    bytes(0x7F)
    unseen_hdr_xyz: u8 with bits(8) with bitorder(#msb)
    val: u16 with endian(#big)
}
main() -> int = 0;
"#;
    let (clean_bits_typed, clean_bits_errs) = check_src(clean_bits_src)?;
    assert_eq!(
        clean_bits_errs,
        0,
        "expected clean binary grammar encoding: {:?}",
        clean_bits_typed.diags.as_slice()
    );

    // 1. Text grammar exercising `alnum`, `space`, `any`, optional `?`, alternation `|`,
    //    `parseText`, `parseTextRecovering` (valid + error), `serializeText` (valid + error)!
    //    Single-char LL(1)-disjoint items guarantee compilation & encoding of ALL CharClass tags!
    let text_gram_src = r#"
struct GAlnum grammar { w: alnum }
struct GSpace grammar { s: space }
struct GAny grammar { c: any }
struct Tok grammar {
    w: alnum
    ":"
    sp: space
    ";"
    c: any
}

main() -> int {
    p1 = Tok.parseText("a: ;x");
    pr1 = Tok.parseTextRecovering("a: ;x", "\n");
    pr2 = Tok.parseTextRecovering("a: ;x");
    s1 = match p1 {
        #syntaxError(_) -> "",
        t -> Tok.serializeText(t)
    };
    pr1.len() + pr2.len() + s1.len()
}
"#;
    let _ = check_src(text_gram_src)?;

    // Ambiguous LL(1) grammar -> hits `user_grammar_wire/register.rs:73-78` (`compile_grammar` error)!
    let amb_gram_src = r#"
struct Amb grammar {
    x: "a" | "ab"
}
main() -> int = 0;
"#;
    let (_, amb_errs) = check_src(amb_gram_src)?;
    assert!(amb_errs > 0);

    // Oversized 65536-byte string literal, rule name, and `bytes(...)` -> hits `user_grammar_encode.rs:123,128,67`!
    let big_lit = "a".repeat(65_536);
    let big_lit_src = format!(
        "struct BigLit grammar {{\n    \"{big_lit}\"\n    x: int\n}}\nmain() -> int = 0;\n"
    );
    let (_, big_lit_errs) = check_src(&big_lit_src)?;
    assert!(big_lit_errs > 0);
    let big_name = "R".repeat(65_536);
    let big_name_src =
        format!("struct {big_name} grammar {{\n    x: int\n}}\nmain() -> int = 0;\n");
    let (_, big_name_errs) = check_src(&big_name_src)?;
    assert!(big_name_errs > 0);
    let mut big_bytes = String::with_capacity(140_000);
    big_bytes.push_str("struct BigBytes grammar {\n    bytes(");
    for idx in 0..65_536 {
        if idx > 0 {
            big_bytes.push(',');
        }
        big_bytes.push('0');
    }
    big_bytes.push_str(")\n    x: u8\n}\nmain() -> int = 0;\n");
    let (_, big_bytes_errs) = check_src(&big_bytes)?;
    assert!(big_bytes_errs > 0);

    // 2. Binary grammar exercising `with endian(#little)` + ALL scalar types (`u8`, `u16`, `u32`, `u64`,
    //    `i8`, `i16`, `i32`, `i64`, `f32`, `f64`, `bool`) + `bytes(...)` + `parseBytes` + `serializeBytes`!
    let bin_gram_src = r#"
struct Pkt grammar {
    bytes(0x5A, 0x45)
    a: u8 with bitorder(#msb)
    b: u16 with endian(#little)
    c: u32 with endian(#little)
    d: u64 with endian(#little)
    e: i8
    f: i16 with endian(#little)
    g: i32 with endian(#little)
    h: i64 with endian(#little)
    p: f32 with endian(#little)
    q: f64 with endian(#little)
    fl: bool
}

main() -> int {
    parsed = Pkt.parseBytes(Bytes(0));
    ser = match parsed {
        #syntaxError(_) -> Bytes(),
        pkt -> Pkt.serializeBytes(pkt)
    };
    ser.len()
}
"#;
    let _ = check_src(bin_gram_src)?;

    // 3. Error branches in `user_grammar_wire.rs` & `user_grammar_wire/register.rs`:
    //    - `parseTextRecovering` wrong arg type / arity / on binary grammar
    //    - `serializeText` / `serializeBytes` wrong mode & wrong arity
    //    - Invalid grammar declaration (bad facet / left-recursive / unknown nonterminal)
    let gram_err_cases = [
        r#"
struct T grammar { x: int }
main() -> int {
    _a = T.parseTextRecovering(123);
    _b = T.parseTextRecovering("a", "b", "c");
    _c = T.serializeText(1, 2);
    _d = T.serializeBytes(1);
    0
}
"#,
        r#"
struct B grammar {
    bytes(0x01)
    x: u32 with endian(#big)
}
main() -> int {
    _a = B.parseTextRecovering("abc");
    _b = B.serializeText(1);
    _c = B.serializeBytes(1, 2);
    0
}
"#,
        r#"
struct BadFacet grammar {
    x: u16 with endian(#middle)
}
main() -> int = 0;
"#,
        r#"
struct BadRec grammar {
    a: BadRec
    "x"
}
main() -> int = 0;
"#,
        r#"
struct BadRef grammar {
    a: NonExistentRule
}
main() -> int = 0;
"#,
    ];
    for src in gram_err_cases {
        let (_, errs) = check_src(src)?;
        assert!(errs > 0, "expected grammar error for:\n{src}");
    }
    Ok(())
}
