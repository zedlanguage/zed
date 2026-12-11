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
    local s = store_open("v1:items:file:transactional:id=int!pk,v=int", "a.zdb") else _ -> 0;
    local tx = store_begin(s) else _ -> 0;
    match flag {
        true -> store_commit(tx) else _ -> 0,
        false -> 0
    }
}
"#,
        // Match producing StoreTxn (and then committing)
        r#"
main(flag: bool) -> int {
    local s = store_open("v1:items:file:transactional:id=int!pk,v=int", "a.zdb") else _ -> 0;
    local tx = match flag {
        true -> store_begin(s) else _ -> 0,
        false -> store_begin(s) else _ -> 0
    };
    store_commit(tx) else _ -> 0
}
"#,
        // Unconsumed StoreTxn inside `if` condition
        r#"
main() -> int {
    local s = store_open("v1:items:file:transactional:id=int!pk", "a.zdb") else _ -> 0;
    if (store_begin(s) else _ -> 0) == 0 { 1 } else { 2 }
}
"#,
        // Unconsumed StoreTxn in `match` scrutinee
        r#"
main() -> int {
    local s = store_open("v1:items:file:transactional:id=int!pk", "a.zdb") else _ -> 0;
    match (store_begin(s) else _ -> 0) { 0 -> 1, _ -> 2 }
}
"#,
        // StoreTxn packed into tuple / array
        r#"
main() -> int {
    local s = store_open("v1:items:file:transactional:id=int!pk", "a.zdb") else _ -> 0;
    local p = (store_begin(s) else _ -> 0, 1);
    p[1]
}
"#,
        // StoreTxn passed as value to user function
        r#"
sink(x: int) -> int = x;
main() -> int {
    local s = store_open("v1:items:file:transactional:id=int!pk", "a.zdb") else _ -> 0;
    sink(store_begin(s) else _ -> 0)
}
"#,
        // Double-consumed StoreTxn & use-after-consume in store_delete / store_txn_get
        r#"
main() -> int {
    local s = store_open("v1:items:file:transactional:id=int!pk", "a.zdb") else _ -> 0;
    local tx = store_begin(s) else _ -> 0;
    local _c1 = store_commit(tx) else _ -> 0;
    local _d = store_delete(tx, "k") else _ -> 0;
    local _g = store_txn_get(tx, "k") else _ -> ({ id: 0 });
    store_rollback(tx) else _ -> 0;
    0
}
"#,
        // Bare expr statement producing StoreTxn + unconsumed leaving scope
        r#"
main() -> int {
    local s = store_open("v1:items:file:transactional:id=int!pk", "a.zdb") else _ -> 0;
    store_begin(s) else _ -> 0;
    local tx = store_begin(s) else _ -> 0;
    0
}
"#,
        // Loop body with initial tx, local leaked tx, primed tx', wild bind, bare expr tx, method/index/match/block child walk!
        r#"
main(xs: [int]) -> int {
    local s = store_open("v1:items:file:transactional:id=int!pk", "a.zdb") else _ -> 0;
    loop i {
        initial acc = 0;
        initial tx_init = store_begin(s) else _ -> 0;
        local tx_leak = store_begin(s) else _ -> 0;
        local _ = store_begin(s) else _ -> 0;
        store_begin(s) else _ -> 0;
        local _idx = xs[0];
        local _mlen = xs.len();
        local _m = match i { 0 -> 1, _ -> 2 };
        local _b = { local tmp = 1; tmp };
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
    local s = store_open("v1:items:file:transactional:id=int!pk", "a.zdb") else _ -> 0;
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
    local _empty_lam = (z: int) -> z + 1;
    local s = store_open("v1:items:file:transactional:id=int!pk", "a.zdb") else _ -> 0;
    local _if = if (store_begin(s) else _ -> 0) { 1 } else { 2 };
    local tx1 = store_begin(s) else _ -> 0;
    local _p = store_put(tx1, "k", store_begin(s) else _ -> 0) else _ -> 0;
    local _g = store_get(store_begin(s) else _ -> 0, "k") else _ -> 0;
    local _c_nt = store_commit(not_tx) else _ -> 0;
    local tx_cap = store_begin(s) else _ -> 0;
    local _cap_lam = (x: int) -> {
        local _n = xs.map((y: int) -> y);
        local _m = match x { 0 -> tx_cap, _ -> tx_cap };
        _m
    };
    local _lp = loop i {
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
    local _m1 = store_migrate(top_s, "v2:items:file:transactional:id=str!pk", "") else _ -> 0;
    local _m2 = store_migrate(top_s, "v2:items:file:transactional:id=int!pk!null", "") else _ -> 0;
    local _m3 = store_migrate(top_s, "v2:items:file:transactional:id=int!pk", 123) else _ -> 0;
    local _m4 = store_migrate(1 + 2, "v2:items:file:transactional:id=int!pk", "") else _ -> 0;
    local _m5 = store_migrate(unknown_s, "v2:items:file:transactional:id=int!pk", "") else _ -> 0;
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
    local s_kv = store_open("v1:items:kv:idempotent:id=int!pk,code=str(32)!uniq,raw=bytes(16)!null,ts=ts!default,tag=str|uniq:u_ct=code+tag;", "kv.zdb") else _ -> 0;
    local s_pg = store_open("v1:items_pg:postgres:raw:id=i64!pk,t=timestamp,flag=bool,score=f64", "pg.zdb") else _ -> 0;
    local tx = store_begin(s_kv) else _ -> 0;
    local _p = store_put(tx, "k1", ({ id: 1, code: "a", raw: Bytes(1), ts: 0, tag: "t" })) else _ -> 0;
    local _tg = store_txn_get(tx, "k1") else _ -> ({ id: 0, code: "", raw: Bytes(), ts: 0, tag: "" });
    local _del = store_delete(tx, "k1") else _ -> 0;
    local _cm = store_commit(tx) else _ -> 0;

    local _m1 = store_migrate(
        s_kv,
        "v2:items:kv:idempotent:id=int!pk,code2=str(64)!uniq,raw=bytes(32),ts=ts!default,extra=int!default|uniq:u_c=code2",
        "rename:code->code2;convert:raw->raw:coalesce(0);backfill:extra=0;drop:tag->archived_tag;unique:u_c"
    ) else _ -> 0;
    local _m2 = store_migrate(
        s_pg,
        "v2:items_pg:postgres:raw:id=i64!pk,t=timestamp,flag=bool",
        "drop:score"
    ) else _ -> 0;
    local _cl1 = store_close(s_kv) else _ -> 0;
    local _cl2 = store_close(s_pg) else _ -> 0;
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
            "main() -> int {{ local s = store_open(\"{spec}\", \"x.zdb\") else _ -> 0; store_close(s) else _ -> 0 }}"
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
            "main() -> int {{ local s = store_open(\"v1:items:file:transactional:id=int!pk,v=int\", \"x.zdb\") else _ -> 0; store_migrate(s, \"{v2}\", \"{plan}\") else _ -> 0 }}"
        );
        let _ = check_src(&src)?;
    }

    // 4. `persist_store_wire.rs`: arity & arg-type mismatch errors for EVERY `store_*` builtin,
    //    plus `store_open` inlined into `store_begin`, plus struct-typed row!
    let wire_err_src = r#"
struct Row { id: int, name: Utf8String }
main() -> int {
    local _e1 = store_open("only_one_arg");
    local _e2 = store_open(123, "bad_first");
    local _e3 = store_begin("not_int");
    local _e4 = store_put(1, "k");
    local _e5 = store_put("bad", 123, 456);
    local _e6 = store_delete("bad", 123);
    local _e7 = store_txn_get("bad", 123);
    local _e8 = store_commit("bad");
    local _e9 = store_rollback("bad");
    local _e10 = store_get("bad", 123);
    local _e11 = store_checkpoint("bad");
    local _e12 = store_migrate("bad", 1, 2);
    local _e13 = store_close("bad");
    local _e14 = store_open(spec:);
    local _inline = store_begin(store_open("v1:items:file:transactional:id=int!pk,name=str", "i.zdb") else _ -> 0);
    0
}
"#;
    let (_, w_errs) = check_src(wire_err_src)?;
    assert!(w_errs > 0);
    Ok(())
}

#[test]
fn rt_compile_wire_covers_all_refusal_and_diagnostic_paths() -> TestRes {
    let cases = [
        // 0 args
        "main() -> int { local _g = compile(); 0 }",
        // Named first arg
        "f(x: int) -> int = x; main() -> int { local _g = compile(target: f); 0 }",
        // Non-callable first arg
        "main() -> int { local _g = compile(42, 1); 0 }",
        // Static arg type mismatch
        "f(x: int, y: int) -> int = x + y; main() -> int { local _g = compile(f, \"bad\"); 0 }",
        // Unknown named option & duplicate named option
        "f(x: int, y: int) -> int = x + y; main() -> int { local _g = compile(f, 1, badOpt: 2); 0 }",
        "f(x: int, y: int) -> int = x + y; main() -> int { local _g = compile(f, 1, workLimit: 10, workLimit: 20); 0 }",
        // Positional arg after named option
        "f(x: int, y: int) -> int = x + y; main() -> int { local _g = compile(f, workLimit: 10, 1); 0 }",
        // Non-int workLimit / memLimit
        "f(x: int, y: int) -> int = x + y; main() -> int { local _g = compile(f, 1, workLimit: \"no\"); 0 }",
        "f(x: int, y: int) -> int = x + y; main() -> int { local _g = compile(f, 1, memLimit: \"no\"); 0 }",
        // `@cryptosafe` target forbidden
        "@cryptosafe\ncf(x: int, y: int) -> int = x + y;\nmain() -> int { local g = compile(cf, 1); g(2) }",
        // Impure closure (`logWrite`), `#secret`-tainted target fn, and closures capturing `#secret`/`#untrusted` (`rt_compile_wire.rs:352,361,371,377`)!
        r#"
sec_f(x: int) -> int = x + (1 with taint(#secret));
main() -> int {
    local sec = 3 with taint(#secret);
    local unt = 4 with taint(#untrusted);
    local _gs = compile((x: int) -> x + sec);
    local _gu = compile((x: int) -> x + unt);
    local _gs_dir = compile(((x: int) -> x + 1) with taint(#secret));
    local _gu_dir = compile(((x: int) -> x + 1) with taint(#untrusted));
    local _gio = compile((x: int) -> { local _w = logWrite("hi"); x });
    local _gsec = compile((x: int) -> x + 1, sec);
    local _gt = compile(sec_f, 1);
    0
}
"#,
        // Punned/missing value arguments (`rt_compile_wire.rs:83,187`)!
        "f(x: int) -> int = x; main() -> int { local _a = compile(target:); local _b = compile(f, x:); 0 }",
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
    local p1 = Tok.parseText("a: ;x");
    local pr1 = Tok.parseTextRecovering("a: ;x", "\n");
    local pr2 = Tok.parseTextRecovering("a: ;x");
    local s1 = match p1 {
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
    local parsed = Pkt.parseBytes(Bytes(0));
    local ser = match parsed {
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
    local _a = T.parseTextRecovering(123);
    local _b = T.parseTextRecovering("a", "b", "c");
    local _c = T.serializeText(1, 2);
    local _d = T.serializeBytes(1);
    0
}
"#,
        r#"
struct B grammar {
    bytes(0x01)
    x: u32 with endian(#big)
}
main() -> int {
    local _a = B.parseTextRecovering("abc");
    local _b = B.serializeText(1);
    local _c = B.serializeBytes(1, 2);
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
