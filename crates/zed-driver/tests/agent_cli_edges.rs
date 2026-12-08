//! Comprehensive edge-case and multi-construct coverage tests for
//! `R3-02h/diag-cli-agent` Part B (`JsonWriter`, `agent_handles`, `agent_ast_walk`,
//! `agent_view`, `agent_query`, `agent_edit`, `agent_dev`, `agent_mem`,
//! `agent_size`, `agent_targets`, `agent_explain`).

use std::error::Error;

use zed_driver::{
    EditOp, EditOptions, JsonWriter, QueryMode, ViewMode, ViewOptions,
    assign_shortest_unique_handles, dev_snapshot_source, edit_source, hash_source_hex,
    mem_report_source, query_source, render_dev_snapshot, render_edit, render_mem_report,
    render_query, render_size_report, render_view, resolve_handle, size_source, view_source,
};

type TestRes = Result<(), Box<dyn Error>>;

#[test]
fn json_writer_escaping_and_handles_all_decl_kinds() -> TestRes {
    let mut w = JsonWriter::with_capacity(64);
    w.begin_obj();
    w.field_str("esc", "\"\\\x08\x0c\n\r\t\x01ok");
    w.field_opt_str("none", None);
    w.field_opt_str("some", Some("v"));
    w.field_u64("u", 7);
    w.field_usize("z", 3);
    w.field_bool("b", false);
    w.begin_field_arr("arr");
    w.str_val("a");
    w.str_val("b");
    w.end_arr();
    w.end_obj();
    let json = w.finish();
    assert!(json.contains("\\\"\\\\\\b\\f\\n\\r\\t\\u0001ok"));
    assert!(json.contains("\"none\":null"));

    let mut empty = Vec::new();
    assign_shortest_unique_handles(&mut empty);

    let rich_src = "\
@checked;
import foo.bar;
import foo.baz as fb;
import foo.qux.{a, b};
local type Alias(T) = T | #none;
struct Vec2(T, U) {
    local secret: int = 1,
    import foo.Base(T: int, U),
    x: T,
    y: U,
    z: int = 0,
}
Vec2.sum_xy(scale: int) -> int = scale;
local bound_typed: int = 1;
a, _ = (1, 2);
sig_item: int;
@checked
fn_pos(x: int, y: int = 1) -> int = x + y test { (1, 2) -> 3 }
m.stdout <- \"hi\";
1 + 2;
main() -> int = fn_pos(1, 2);
";
    let outline = view_source(
        "rich.zed",
        rich_src,
        &ViewOptions {
            mode: ViewMode::Outline,
            handles: true,
        },
    )?;
    assert!(outline.decls.len() >= 12);
    assert!(resolve_handle(&outline.decls, "#deadbeef").is_err());
    let plain = render_view(&outline, false);
    assert!(plain.contains("import foo.bar"));
    assert!(plain.contains("import foo.baz as fb"));
    assert!(plain.contains("import foo.qux.{a, b}"));
    assert!(plain.contains("Vec2.sum_xy"));
    assert!(plain.contains("Vec2(T, U)"));
    assert!(plain.contains("x: int"));

    let outline_no_handles = view_source(
        "rich.zed",
        rich_src,
        &ViewOptions {
            mode: ViewMode::Outline,
            handles: false,
        },
    )?;
    assert!(render_view(&outline_no_handles, false).contains("fn_pos"));
    let empty_view = view_source("empty.zed", "", &ViewOptions::default())?;
    assert!(empty_view.lines.is_empty());

    // Dev snapshot on rich declarations + diagnostic error covers all DefKind tags and error text.
    let dev_rich = dev_snapshot_source("rich.zed", rich_src)?;
    assert!(render_dev_snapshot(&dev_rich, false).contains("error["));

    let full_no_handles = view_source(
        "rich.zed",
        rich_src,
        &ViewOptions {
            mode: ViewMode::Full,
            handles: false,
        },
    )?;
    assert!(!full_no_handles.lines.is_empty());
    assert!(render_view(&full_no_handles, false).contains("fn_pos"));
    assert!(
        view_source(
            "rich.zed",
            rich_src,
            &ViewOptions {
                mode: ViewMode::Decl("missing_decl".to_owned()),
                handles: false,
            }
        )
        .is_err()
    );

    // Overloaded declaration disambiguation error in view and edit.
    let overloaded = "f(x: int) -> int = x;\nf(x: bool) -> bool = x;\n";
    assert!(
        view_source(
            "ov.zed",
            overloaded,
            &ViewOptions {
                mode: ViewMode::Decl("f".to_owned()),
                handles: false,
            }
        )
        .is_err()
    );
    assert!(
        edit_source(
            "ov.zed",
            overloaded,
            &EditOptions {
                expect_hash: hash_source_hex(overloaded),
                op: EditOp::ReplaceDecl {
                    name: "f".to_owned(),
                    body: "f(x: int) -> int = x + 1;".to_owned(),
                },
                dry_run: true,
                force: false,
            }
        )
        .is_err()
    );
    Ok(())
}

#[test]
fn query_ast_walk_and_edit_edge_cases() -> TestRes {
    let expr_rich = "\
struct State {
    xs: Vec(int),
    tag: int,
}

zero() -> int = 10;

update_state(s: State, i: int) -> State =
    s with { xs = s.xs.set(i, 99) else #outOfBounds -> s.xs };

walk_all(s: State, flag: bool) -> int = {
    local a = -s.tag;
    local b = if flag { s.xs[0] else #outOfBounds -> 0 } else { 1 };
    local r = 0..=3;
    local t = (a, b);
    local t0 = match t { (x, _) -> x };
    local arr = [1, 2, 3];
    local m = Map((1, 10));
    local st = Set(1, 2);
    local bs = Bytes(1, 2);
    local f = (x: int) -> x + 1;
    local s1 = update_state(s, 0);
    local s2 = s1 with { tag = zero() + f(2) };
    local picked = match s2.tag {
        n where n > 0 -> n,
        _ -> 0,
    };
    local is_num = picked is int;
    local extra = if is_num { len(r) + len(arr) + len(m) + len(st) + len(bs) + t0 } else { 0 };
    picked + extra
};

main() -> int = walk_all(State(xs: [5, 6], tag: 1), true);
";
    let q_refs = query_source("walk.zed", expr_rich, &QueryMode::Refs("State".to_owned()))?;
    assert!(q_refs.hits.iter().any(|h| h.kind == "type_ref"));
    assert!(render_query(&q_refs, false).contains("type_ref"));

    let q_calls = query_source(
        "walk.zed",
        expr_rich,
        &QueryMode::Calls("walk_all".to_owned()),
    )?;
    assert!(q_calls.hits.iter().any(|h| h.kind == "incoming_call"));
    assert!(q_calls.hits.iter().any(|h| h.kind == "outgoing_call"));

    let snap = dev_snapshot_source("walk.zed", expr_rich)?;
    assert_eq!(
        snap.error_count, 0,
        "unexpected errors:\n{}",
        snap.diagnostics_plain
    );
    assert!(render_dev_snapshot(&snap, false).contains("walk_all"));

    let mem = mem_report_source("walk.zed", expr_rich)?;
    assert!(mem.func_count >= 3);
    assert!(render_mem_report(&mem, false).contains("walk_all"));
    assert!(render_mem_report(&mem, true).contains("\"func_count\":"));

    let sz = size_source("walk.zed", expr_rich)?;
    assert!(sz.text_bytes > 0);
    assert!(render_size_report(&sz, false).contains("walk_all"));

    // Cover prelude_fn, ArraySlice, Div, Mod, Dup, Shared, default else arm, minimal hints, and error returns.
    let prelude_ops = "\
use_ops(v: Vec(int), d: int) -> int = {
    local v_dup = (v, v);
    local sl = v.slice(0, 1);
    local q = (10 div d) else _ -> 0;
    local rem = (10 mod d) else #divByZero -> 0;
    local g = gcd(12, 8);
    len(sl) + q + rem + g + match v_dup { (a, _) -> len(a) }
};
main() -> int = use_ops([1, 2, 3], 3);
";
    let mem_prel = mem_report_source("prel.zed", prelude_ops)?;
    assert!(render_mem_report(&mem_prel, false).contains("prelude"));
    let sz_prel = size_source("prel.zed", prelude_ops)?;
    assert!(render_size_report(&sz_prel, false).contains("prelude_fn"));
    let sz_min = size_source("min.zed", "main() -> int = 42;\n")?;
    assert!(
        sz_min
            .hints
            .iter()
            .any(|h| h.contains("minimal standalone"))
    );
    let sz_rat = size_source("rat.zed", "main() -> rat = 0.5r;\n")?;
    assert!(
        sz_rat
            .hints
            .iter()
            .any(|h| h.contains("arbitrary-precision"))
    );
    let sz_big = size_source(
        "big.zed",
        "main() -> int = 100000000000000000000000000000;\n",
    )?;
    assert!(
        sz_big
            .hints
            .iter()
            .any(|h| h.contains("arbitrary-precision"))
    );
    assert!(mem_report_source("bad.zed", "main() -> bool = 1;\n").is_err());
    assert!(size_source("bad.zed", "main() -> bool = 1;\n").is_err());

    // Cover AST walk variants (for+guard, record display, return, nested decl, default param/field,
    // struct pattern, overload, UFCS, infix call, top-level push, field & facet port refs).
    let walk_extra = "\
struct Rec { x: int = 1 }
ov(x: int) -> int = x;
ov(x: bool) -> bool = x;
add_in(a: int, b: int) -> int = a + b;
check_pat(r: Rec) -> int = match r { Rec(x:) -> x };
combo(a: int = 1) -> int = {
    local sub(v: int) -> int = v;
    _ = { x: 1 };
    _ = for i in 0..=2 where i > 0 { sub(i) };
    _ = (x: int = 1) -> x;
    _ = a ~add_in~ 2;
    _ = ov(a);
    _ = a.ov();
    return check_pat(Rec(x: a));
};
m.stdout <- \"top\";
port_check(m: MainArgs) -> () = {
    _ = m.stdout;
    _ = m::stdout;
    m.stdout <- \"inner\";
    ()
};
";
    assert!(
        !query_source("w2.zed", walk_extra, &QueryMode::Refs("ov".to_owned()))?
            .hits
            .is_empty()
    );
    assert!(
        !query_source("w2.zed", walk_extra, &QueryMode::Refs("Rec".to_owned()))?
            .hits
            .is_empty()
    );
    assert!(
        !query_source("w2.zed", walk_extra, &QueryMode::Calls("add_in".to_owned()))?
            .hits
            .is_empty()
    );
    assert!(
        query_source(
            "w2.zed",
            walk_extra,
            &QueryMode::UsesPort("stdout".to_owned())
        )?
        .hits
        .len()
            >= 3
    );
    // Struct + fn rename exercises both matching & non-matching type_resolutions + pat_resolutions!
    let rec_src = "struct Rec { x: int }\nuse_r(r: Rec) -> int = match r { Rec(x:) -> x };\nmain() -> int = use_r(Rec(x: 4));\n";
    let ren_rec = edit_source(
        "w2.zed",
        rec_src,
        &EditOptions {
            expect_hash: hash_source_hex(rec_src),
            op: EditOp::Rename {
                old: "Rec".to_owned(),
                new: "BoxVal".to_owned(),
            },
            dry_run: true,
            force: false,
        },
    )?;
    assert!(ren_rec.formatted.contains("struct BoxVal") && !ren_rec.formatted.contains("Rec"));
    let ren_fn = edit_source(
        "w2.zed",
        rec_src,
        &EditOptions {
            expect_hash: hash_source_hex(rec_src),
            op: EditOp::Rename {
                old: "use_r".to_owned(),
                new: "read_r".to_owned(),
            },
            dry_run: true,
            force: false,
        },
    )?;
    assert!(ren_fn.formatted.contains("read_r(Rec(x: 4))"));

    // Edit edge cases: 0-param add-param, replace by handle, --force, invalid args.
    let h = hash_source_hex(expr_rich);
    let added_zero = edit_source(
        "walk.zed",
        expr_rich,
        &EditOptions {
            expect_hash: h.clone(),
            op: EditOp::AddParam {
                func: "zero".to_owned(),
                param_name: "k".to_owned(),
                param_type: "int".to_owned(),
                default_expr: "5".to_owned(),
            },
            dry_run: false,
            force: false,
        },
    )?;
    assert!(added_zero.formatted.contains("zero(k: int)"));
    assert!(added_zero.formatted.contains("zero(5)"));
    assert!(render_edit(&added_zero, false).contains("checked"));

    let handle_zero = view_source(
        "walk.zed",
        expr_rich,
        &ViewOptions {
            mode: ViewMode::Decl("zero".to_owned()),
            handles: true,
        },
    )?
    .decls[0]
        .short_handle
        .clone();
    let forced = edit_source(
        "walk.zed",
        expr_rich,
        &EditOptions {
            expect_hash: h.clone(),
            op: EditOp::ReplaceDecl {
                name: handle_zero,
                body: "zero() -> bool = 10;".to_owned(),
            },
            dry_run: true,
            force: true,
        },
    )?;
    assert!(forced.error_count > 0);

    // Error paths on edit operations
    for bad_op in [
        EditOp::ReplaceDecl {
            name: "zero".to_owned(),
            body: "   ".to_owned(),
        },
        EditOp::ReplaceDecl {
            name: "missing_fn".to_owned(),
            body: "x() -> int = 1;".to_owned(),
        },
        EditOp::Rename {
            old: "123bad".to_owned(),
            new: "ok".to_owned(),
        },
        EditOp::Rename {
            old: "zero".to_owned(),
            new: "123bad".to_owned(),
        },
        EditOp::Rename {
            old: "not_in_unit".to_owned(),
            new: "renamed".to_owned(),
        },
        EditOp::AddParam {
            func: "zero".to_owned(),
            param_name: "123bad".to_owned(),
            param_type: "int".to_owned(),
            default_expr: "0".to_owned(),
        },
        EditOp::AddParam {
            func: "zero".to_owned(),
            param_name: "k".to_owned(),
            param_type: "int".to_owned(),
            default_expr: "   ".to_owned(),
        },
        EditOp::AddParam {
            func: "State".to_owned(),
            param_name: "k".to_owned(),
            param_type: "int".to_owned(),
            default_expr: "0".to_owned(),
        },
        EditOp::AddParam {
            func: "walk_all".to_owned(),
            param_name: "flag".to_owned(),
            param_type: "bool".to_owned(),
            default_expr: "true".to_owned(),
        },
    ] {
        assert!(
            edit_source(
                "walk.zed",
                expr_rich,
                &EditOptions {
                    expect_hash: h.clone(),
                    op: bad_op,
                    dry_run: true,
                    force: false,
                }
            )
            .is_err()
        );
    }
    Ok(())
}
