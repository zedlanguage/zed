//! Phase C audit regression tests for `zed-syntax`.
//!
//! Covers stack-overflow hardening (SO-1/SO-2/SO-3 + deep block expressions),
//! AST structural equality (`erased` params and named call-argument values in
//! annotations/plain calls), dot-binding primed-name rejection on destructuring,
//! display/remap/for-head parsing, dot-assign exposed name collection and
//! generation-loop primed/shadowing analysis, and user-grammar f32 rounding and
//! serializer bounds/tag validation.

#![forbid(unsafe_code)]

use std::error::Error;
use std::fmt::Write;

type Res = Result<(), Box<dyn Error>>;

use zed_intern::Interner;
use zed_span::FileId;
use zed_syntax::ast::{Decl, Expr, GenVarUpdateKind};
use zed_syntax::user_grammar::{
    CompiledUserGrammar, GrammarExecError, ParsedDocument, ParsedField, ParsedNode, ParsedValueId,
    ScalarValue, parse_user_grammar_spec,
};
use zed_syntax::{
    SyntaxError, SyntaxMode, analyze_loop_syntax_ext, check_modules_structurally_equal,
    check_modules_structurally_equal_with_mode, format_source_canonical_with_mode,
    parse_expr_with_mode, parse_module, parse_module_with_mode,
};

fn modules_eq(a: &str, b: &str, mode: SyntaxMode) -> bool {
    let mut ia = Interner::new();
    let oa = parse_module_with_mode(FileId(0), a, &mut ia, mode);
    assert!(oa.errors.is_empty(), "parse errors for a: {:?}", oa.errors);
    let mut ib = Interner::new();
    let ob = parse_module_with_mode(FileId(0), b, &mut ib, mode);
    assert!(ob.errors.is_empty(), "parse errors for b: {:?}", ob.errors);
    if mode == SyntaxMode::Legacy {
        check_modules_structurally_equal(
            &oa.arena,
            &ia,
            &oa.top_decls,
            &ob.arena,
            &ib,
            &ob.top_decls,
        )
        .is_ok()
    } else {
        check_modules_structurally_equal_with_mode(
            &oa.arena,
            &ia,
            &oa.top_decls,
            &ob.arena,
            &ib,
            &ob.top_decls,
            mode,
        )
        .is_ok()
    }
}

#[test]
fn so1_deep_braceless_if_else_chain_rejects_cleanly_without_overflow() {
    let depth = 500usize;
    let mut src = String::with_capacity(depth * 24 + 32);
    src.push_str("f(c: bool) -> int = ");
    for _ in 0..depth {
        src.push_str("if c then ");
    }
    src.push('1');
    for _ in 0..depth {
        src.push_str(" else 0");
    }
    src.push_str(";\n");

    let mut interner = Interner::new();
    let out = parse_module_with_mode(FileId(0), &src, &mut interner, SyntaxMode::DotAssign);
    assert!(
        out.errors
            .iter()
            .any(|e| matches!(e, SyntaxError::NestingTooDeep { .. })),
        "expected NestingTooDeep error, got {:?}",
        out.errors
    );
}

#[test]
fn so2_deep_local_keyword_run_under_dot_assign_is_iterative() {
    let mut src = String::with_capacity(4_000 * 6 + 64);
    src.push_str("f() -> int {\n  ");
    for _ in 0..4_000 {
        src.push_str("local ");
    }
    src.push_str("x = 1;\n  x\n}\n");

    let mut interner = Interner::new();
    let out = parse_module_with_mode(FileId(0), &src, &mut interner, SyntaxMode::DotAssign);
    assert!(
        !out.errors.is_empty(),
        "expected retired-local errors under DotAssign"
    );
}

#[test]
fn so3_deep_leading_dot_recovery_is_iterative() {
    let mut src = String::with_capacity(4_096 + 32);
    src.push_str("f() -> int {\n  ");
    for _ in 0..4_096 {
        src.push('.');
    }
    src.push_str("1\n}\n");

    let mut interner = Interner::new();
    let out = parse_module_with_mode(FileId(0), &src, &mut interner, SyntaxMode::DotAssign);
    assert!(!out.errors.is_empty());
}

#[test]
fn so4_deep_braced_if_loop_and_for_nesting_fit_a_2_mib_stack() -> Result<(), Box<dyn Error>> {
    // 400 braced levels must be rejected with `NestingTooDeep` on a 2 MiB thread (the default
    // for spawned threads) instead of overflowing it; 256 braced `if` levels must still parse.
    let cases = [
        ("if c { ", "1", " } else { 0 }", 400usize, true),
        ("loop { ", "break;", " }", 400, true),
        ("for k in xs { ", "1", " }", 400, true),
        ("if c { ", "1", " } else { 0 }", 256, false),
    ];
    for (open, mid, close, depth, want_too_deep) in cases {
        let src = format!(
            "f(c: bool, xs: [int]) -> int = {}{mid}{};\n",
            open.repeat(depth),
            close.repeat(depth)
        );
        let handle = std::thread::Builder::new()
            .stack_size(2 << 20)
            .spawn(move || {
                let mut interner = Interner::new();
                let out =
                    parse_module_with_mode(FileId(0), &src, &mut interner, SyntaxMode::DotAssign);
                out.errors
                    .iter()
                    .any(|e| matches!(e, SyntaxError::NestingTooDeep { .. }))
            })?;
        let too_deep = handle.join().map_err(|_| "parser thread panicked")?;
        assert_eq!(too_deep, want_too_deep, "{open:?} at depth {depth}");
    }
    Ok(())
}

#[test]
fn deep_block_expr_nesting_triggers_depth_guard_safely() {
    let depth = 400usize;
    let mut src = String::with_capacity(depth * 2 + 32);
    src.push_str("f() -> int = ");
    for _ in 0..depth {
        src.push('{');
    }
    src.push('1');
    for _ in 0..depth {
        src.push('}');
    }
    src.push_str(";\n");

    let mut interner = Interner::new();
    let out = parse_module_with_mode(FileId(0), &src, &mut interner, SyntaxMode::DotAssign);
    assert!(
        out.errors
            .iter()
            .any(|e| matches!(e, SyntaxError::NestingTooDeep { .. })),
        "expected NestingTooDeep on 400 nested blocks, got {:?}",
        out.errors
    );
}

#[test]
fn bug1_ast_eq_distinguishes_erased_params() {
    let a = "f(@erased n: int, x: int) -> int = x;\n";
    let b = "f(n: int, x: int) -> int = x;\n";
    assert!(
        !modules_eq(a, b, SyntaxMode::Legacy),
        "erased vs non-erased parameter must differ in ast_eq"
    );
    assert!(
        modules_eq(a, a, SyntaxMode::Legacy),
        "identical erased params must compare equal"
    );

    let lam_a = "f() = (@erased n: int, x: int) -> x;\n";
    let lam_b = "f() = (n: int, x: int) -> x;\n";
    assert!(
        !modules_eq(lam_a, lam_b, SyntaxMode::Legacy),
        "erased vs non-erased lambda parameter must differ in ast_eq"
    );
}

#[test]
fn bug2_ast_eq_compares_named_annotation_and_plain_call_values() -> Res {
    let ann_a = "@tag(k: 1)\nf() -> int = 0;\n";
    let ann_b = "@tag(k: 2)\nf() -> int = 0;\n";
    assert!(
        !modules_eq(ann_a, ann_b, SyntaxMode::Legacy),
        "differing declaration annotation arg values must not compare equal"
    );

    let expr_ann_a = "f(x: int) -> int = (@hint(v: 1) x);\n";
    let expr_ann_b = "f(x: int) -> int = (@hint(v: 2) x);\n";
    assert!(
        !modules_eq(expr_ann_a, expr_ann_b, SyntaxMode::Legacy),
        "differing expression annotation arg values must not compare equal"
    );

    let with_a = "type T = int with Bound(lo: 1);\n";
    let with_b = "type T = int with Bound(lo: 2);\n";
    assert!(
        !modules_eq(with_a, with_b, SyntaxMode::Legacy),
        "differing refinement `with` arg values must not compare equal"
    );

    // DotAssign canonical formatting round-trip with named annotation args.
    let src = "@after(x: 1)\nf(x: int) -> int {\n  .y = x + 1;\n  y\n}\n";
    let fmt = format_source_canonical_with_mode(FileId(0), src, SyntaxMode::DotAssign)?;
    assert!(modules_eq(src, &fmt.formatted, SyntaxMode::DotAssign));
    Ok(())
}

#[test]
fn bug3_dot_destructuring_rejects_primed_targets() {
    for src in [
        "f(p: (int, int)) -> int {\n  .(x', y) = p;\n  y\n}\n",
        "f(r: { x: int, y: int }) -> int {\n  .{ x', y } = r;\n  y\n}\n",
        "f(r: { a: int, y: int }) -> int {\n  .{ a: x', y } = r;\n  y\n}\n",
    ] {
        let mut interner = Interner::new();
        let out = parse_module_with_mode(FileId(0), src, &mut interner, SyntaxMode::DotAssign);
        assert!(
            out.errors
                .iter()
                .any(|e| matches!(e, SyntaxError::DotOnStateUpdate { .. })),
            "expected DotOnStateUpdate for `{src}`, got {:?}",
            out.errors
        );
    }
}

#[test]
fn bug4_remap_and_for_head_parse_cleanly() {
    let mut interner = Interner::new();
    let remap_src = "xs as (k -> v) into ((k + 1) -> (v * 2))";
    let (_arena, _expr, errs) =
        parse_expr_with_mode(FileId(0), remap_src, &mut interner, SyntaxMode::DotAssign);
    assert!(errs.is_empty(), "unexpected remap errors: {errs:?}");

    let for_if = "f(xs: [int], flag: bool) -> [int] = for x in if flag then xs else xs { x };\n";
    let mut interner2 = Interner::new();
    let mod_out = parse_module_with_mode(FileId(0), for_if, &mut interner2, SyntaxMode::DotAssign);
    assert!(
        mod_out.errors.is_empty(),
        "unexpected for-head braceless-if errors: {:?}",
        mod_out.errors
    );
}

#[test]
fn bug6_stmt_exposed_names_and_gen_loop_nested_primed_and_shadowing() -> Res {
    // Annotated exposed decl inside a block (Bind, IndexedDef, Push ack, and plain Func).
    let src = "\
f(p: Port(int)) -> int {
  @after(p) .a = 1;
  @after(a) .b[i] = i;
  @after(b) .ack = p <- 1;
  @after(ack) h(z: int) -> int = z;
  a
}
";
    let mut interner = Interner::new();
    let out = parse_module_with_mode(FileId(0), src, &mut interner, SyntaxMode::DotAssign);
    assert!(out.errors.is_empty(), "parse errors: {:?}", out.errors);
    let Some(Decl::Function { body, .. }) = out.arena.decl(out.top_decls[0]) else {
        return Err("expected fn".into());
    };
    let Some(Expr::Block { stmts, .. }) = out.arena.expr(*body) else {
        return Err("expected block".into());
    };
    let mut exposed: Vec<String> = Vec::new();
    for &sid in stmts {
        for sym in out.arena.stmt_exposed_names(sid) {
            if let Some(name) = interner.resolve(sym) {
                exposed.push(name.to_owned());
            }
        }
    }
    assert_eq!(exposed, vec!["a", "b", "ack"]);

    // Outer loop with nested `loop` updating outer `a'[0]` (IndexedDef) and a `for s in xs`
    // shadowing outer `s` so `s' = 99` inside the `for` body is NOT an outer update.
    let loop_src = "\
f(xs: [int]) -> int {
  loop {
    initial .s = 0;
    initial a[i] = 0;
    @after(s) s' = s + 1;
    _ = loop {
      a'[0] = s + 1;
      _ = for s in xs {
        s' = 99;
        s
      };
      until true;
    };
    until s >= 5;
  }
}
";
    let mut interner2 = Interner::new();
    let out2 = parse_module_with_mode(FileId(0), loop_src, &mut interner2, SyntaxMode::DotAssign);
    assert!(out2.errors.is_empty(), "loop errors: {:?}", out2.errors);
    let Some(Decl::Function { body: fbody, .. }) = out2.arena.decl(out2.top_decls[0]) else {
        return Err("expected fn".into());
    };
    let Some(Expr::Block { tail: Some(t), .. }) = out2.arena.expr(*fbody) else {
        return Err("expected block tail".into());
    };
    let ext = analyze_loop_syntax_ext(&out2.arena, &interner2, *t);
    assert!(
        ext.outer_loop_updates.iter().any(|u| {
            u.kind == GenVarUpdateKind::PrimedBind
                && u.base_sym.and_then(|s| interner2.resolve(s)) == Some("a")
        }),
        "expected nested primed IndexedDef `a'[0]` in outer_loop_updates: {:?}",
        ext.outer_loop_updates
    );
    assert!(
        !ext.outer_loop_updates
            .iter()
            .any(|u| u.base_sym.and_then(|s| interner2.resolve(s)) == Some("s")),
        "shadowed `for s in xs {{ s' = 99; }}` must not record outer update for `s`: {:?}",
        ext.outer_loop_updates
    );
    Ok(())
}

#[test]
fn bug7_user_grammar_f32_direct_rounding_and_serializer_bounds_checks() -> Res {
    // 16777218.9999999999 rounds to 16777218.0f32 directly, whereas parsing as f64
    // first double-rounds via 16777219.0f64 -> 16777220.0f32.
    let f32_grammar = r#"
struct F32Box grammar { x: f32 }
"#;
    let spec = parse_user_grammar_spec(f32_grammar)?;
    let compiled = CompiledUserGrammar::compile(&spec)?;
    let parsed = compiled.parse_text("F32Box", "16777218.9999999999")?;
    let Some(ParsedNode::Struct {
        fields_start,
        fields_len,
        ..
    }) = parsed.node(parsed.root)
    else {
        return Err("expected struct node".into());
    };
    assert_eq!(fields_len, 1);
    let field_val = parsed.fields[fields_start as usize].value;
    let Some(ParsedNode::Scalar(ScalarValue::F32Bits(bits))) = parsed.node(field_val) else {
        return Err("expected f32 scalar".into());
    };
    let expected = "16777218.9999999999".parse::<f32>()?.to_bits();
    let double_rounded = ("16777218.9999999999".parse::<f64>()? as f32).to_bits();
    assert_ne!(expected, double_rounded);
    assert_eq!(bits, expected, "must not double-round f32 via f64");

    // Binary serializer: OOB list items_start/items_len and non-int tag field must return Err, never panic.
    let bin_grammar = r#"
struct Pkt grammar {
    tag: u8
    body: (Payload | Payload) with tagged(tag, 1, 2)
}
struct Payload grammar {
    n: u8
    xs: u8* with length(n)
}
"#;
    let bspec = parse_user_grammar_spec(bin_grammar)?;
    let bcomp = CompiledUserGrammar::compile(&bspec)?;

    let mut interner = Interner::new();
    let sym_tag = interner.intern("tag");
    let sym_body = interner.intern("body");
    let sym_n = interner.intern("n");
    let sym_xs = interner.intern("xs");
    let sym_pkt = interner.intern("Pkt");
    let sym_payload = interner.intern("Payload");
    let mut doc = ParsedDocument {
        interner,
        root_rule: sym_pkt,
        root: ParsedValueId(0),
        nodes: Vec::new(),
        fields: Vec::new(),
        items: Vec::new(),
        text_pool: String::new(),
        byte_pool: Vec::new(),
    };
    let push_node = |d: &mut ParsedDocument, n: ParsedNode| {
        let id = ParsedValueId(d.nodes.len() as u32);
        d.nodes.push(n);
        id
    };
    let v_tag = push_node(&mut doc, ParsedNode::Scalar(ScalarValue::Bool(true)));
    let v_n = push_node(&mut doc, ParsedNode::Scalar(ScalarValue::Int(1)));
    let v_xs = push_node(
        &mut doc,
        ParsedNode::List {
            items_start: 99,
            items_len: 1,
        },
    );
    let pf_start = doc.fields.len() as u32;
    doc.fields.push(ParsedField {
        name: sym_n,
        value: v_n,
    });
    doc.fields.push(ParsedField {
        name: sym_xs,
        value: v_xs,
    });
    let v_payload = push_node(
        &mut doc,
        ParsedNode::Struct {
            rule: sym_payload,
            alt_index: 0,
            fields_start: pf_start,
            fields_len: 2,
        },
    );
    let root_start = doc.fields.len() as u32;
    doc.fields.push(ParsedField {
        name: sym_tag,
        value: v_tag,
    });
    doc.fields.push(ParsedField {
        name: sym_body,
        value: v_payload,
    });
    doc.root = push_node(
        &mut doc,
        ParsedNode::Struct {
            rule: sym_pkt,
            alt_index: 0,
            fields_start: root_start,
            fields_len: 2,
        },
    );
    assert!(
        matches!(
            bcomp.serialize_bytes(&doc),
            Err(GrammarExecError::SerializeMismatch { .. })
        ),
        "non-int tag must fail cleanly"
    );

    // Fix tag to Int(1), keeping OOB items_start = 99 on Payload.xs -> must fail cleanly without panic.
    let v_tag_int = push_node(&mut doc, ParsedNode::Scalar(ScalarValue::Int(1)));
    doc.fields[root_start as usize].value = v_tag_int;
    assert!(
        matches!(
            bcomp.serialize_bytes(&doc),
            Err(GrammarExecError::SerializeMismatch { .. })
        ),
        "OOB list items_start must fail cleanly in binary_encode"
    );

    // Text printer: OOB list items_start must also return SerializeMismatch without panicking.
    let list_grammar = r#"
struct L grammar { xs: int* sep "," }
"#;
    let lspec = parse_user_grammar_spec(list_grammar)?;
    let lcomp = CompiledUserGrammar::compile(&lspec)?;
    let mut linterner = Interner::new();
    let s_l = linterner.intern("L");
    let s_xs = linterner.intern("xs");
    let mut ldoc = ParsedDocument {
        interner: linterner,
        root_rule: s_l,
        root: ParsedValueId(0),
        nodes: Vec::new(),
        fields: Vec::new(),
        items: Vec::new(),
        text_pool: String::new(),
        byte_pool: Vec::new(),
    };
    let bad_list = ParsedValueId(0);
    ldoc.nodes.push(ParsedNode::List {
        items_start: u32::MAX,
        items_len: 2,
    });
    ldoc.fields.push(ParsedField {
        name: s_xs,
        value: bad_list,
    });
    ldoc.root = ParsedValueId(1);
    ldoc.nodes.push(ParsedNode::Struct {
        rule: s_l,
        alt_index: 0,
        fields_start: 0,
        fields_len: 1,
    });
    assert!(
        matches!(
            lcomp.serialize_text(&ldoc),
            Err(GrammarExecError::SerializeMismatch { .. })
        ),
        "overflowing list items_start+items_len must fail cleanly in serialize_text"
    );
    Ok(())
}

#[test]
fn perf3_interface_imported_field_bindings_deduplicates_diamond_dag() -> Res {
    let mut src = String::new();
    src.push_str("interface Base { b: int }\n");
    for i in 0..8 {
        let _ = writeln!(src, "interface Mid{i} {{ import Base, f{i}: int }}");
    }
    src.push_str("interface Top {\n  b: int,\n");
    for i in 0..8 {
        let _ = writeln!(src, "  import Mid{i},");
    }
    src.push_str("}\n");

    let mut interner = Interner::new();
    let out = parse_module(FileId(0), &src, &mut interner);
    assert!(out.errors.is_empty(), "{:?}", out.errors);
    let top_decl = *out.top_decls.last().ok_or("missing Top decl")?;
    let Some(Decl::Interface { members, .. }) = out.arena.decl(top_decl) else {
        return Err("expected interface".into());
    };
    let imported = out.arena.interface_imported_field_bindings(members);
    // `b` is declared directly on `Top`, so only `f0..f7` are imported.
    assert_eq!(imported.len(), 8);
    Ok(())
}

#[test]
fn stmt_exposed_names_missing_id_returns_empty() {
    let mut interner = Interner::new();
    let out = parse_module(FileId(0), "f() -> int = 1;\n", &mut interner);
    assert!(
        out.arena
            .stmt_exposed_names(zed_syntax::StmtId(9999))
            .is_empty()
    );
}

#[test]
fn phase_c_syntax_coverage_closure() -> Res {
    // 1. ast/spec_meta.rs: annotated interface, Law member, missing import, no-imports interface,
    //    and `inherited_interface_fields`.
    let iface_src = "\
@tag
interface Base {
  b: int,
  law ok() = b == b,
}
interface NoImports { x: int }
interface Child {
  import Base,
  import MissingIface,
  c: int,
}
";
    let mut i1 = Interner::new();
    let o1 = parse_module(FileId(0), iface_src, &mut i1);
    assert!(o1.errors.is_empty(), "{:?}", o1.errors);
    let child_sym = i1.intern("Child");
    let inherited = o1.arena.inherited_interface_fields(child_sym);
    assert_eq!(inherited.len(), 2);
    if let Some(Decl::Interface { members, .. }) = o1.arena.decl(o1.top_decls[1]) {
        assert!(
            o1.arena
                .interface_imported_field_bindings(members)
                .is_empty()
        );
    }

    // 2. ast_eq.rs: direct `ast_structurally_equal` helper (true and false).
    let mut i2a = Interner::new();
    let o2a = parse_module(FileId(0), "f(x: int) -> int = x;\n", &mut i2a);
    let mut i2b = Interner::new();
    let o2b = parse_module(FileId(0), "f(x: int) -> int = x + 1;\n", &mut i2b);
    assert!(zed_syntax::ast_structurally_equal(
        &o2a.arena,
        &i2a,
        &o2a.top_decls,
        &o2a.arena,
        &i2a,
        &o2a.top_decls
    ));
    assert!(!zed_syntax::ast_structurally_equal(
        &o2a.arena,
        &i2a,
        &o2a.top_decls,
        &o2b.arena,
        &i2b,
        &o2b.top_decls
    ));

    // 3. parser/display.rs + parser/remap.rs: labeled tuple keys, nested parens in labeled tuple,
    //    reducer leaf, remap inside braced if/for, and unclosed paren recovery.
    let remap_mod = "\
f(m: Map((int, int), int), c: bool) -> Map((int, int), int) {
  a = m as (x, y) -> v into (k1: x, k2: y) -> val: v >< +;
  b = m as (x, y) -> v into (k1: (x + 1), k2: y) -> v;
  if c { m as k -> v into k -> v } else { a }
}
";
    let mut i3 = Interner::new();
    let o3 = parse_module_with_mode(FileId(0), remap_mod, &mut i3, SyntaxMode::DotAssign);
    assert!(o3.errors.is_empty(), "remap_mod errors: {:?}", o3.errors);
    for bad_remap in [
        "m as ((x -> v",
        "m as (x, y) -> v into (k1: (x + 1",
        "m as (x, y) -> v into (k1: x) -> v",
        "m as ) -> v",
    ] {
        let mut ir = Interner::new();
        let _ = parse_expr_with_mode(FileId(0), bad_remap, &mut ir, SyntaxMode::DotAssign);
    }

    // 4. user_grammar/engine_leaf.rs: special f32 literals (-inf, inf, nan, -nan),
    //    multi-alt diagnostic target_pos filtering, and non-UTF-8 literal expected formatting.
    let f32_spec = parse_user_grammar_spec("struct F32Box grammar { x: f32 }\n")?;
    let f32_comp = CompiledUserGrammar::compile(&f32_spec)?;
    for lit in ["-inf", "inf", "nan", "-nan"] {
        let doc = f32_comp.parse_text("F32Box", lit)?;
        assert!(doc.node(doc.root).is_some());
    }
    let alt_spec = parse_user_grammar_spec(
        "struct A1 grammar { a: \"a\" b: \"b\" }\nstruct A2 grammar { c: \"c\" }\ntype Alt2 = A1 | A2;\n",
    )?;
    let alt_comp = CompiledUserGrammar::compile(&alt_spec)?;
    assert!(alt_comp.parse_text("Alt2", "ax").is_err());

    // 5. user_grammar/binary_encode.rs: range overflow (items_start = u32::MAX, items_len = 1)
    //    AND ListNext OOB (items_start = 0, items_len = 2 with only 1 item in doc.items).
    let bin_spec = parse_user_grammar_spec(
        "struct Payload grammar {\n  n: u8\n  xs: u8* with length(n)\n}\n",
    )?;
    let bin_comp = CompiledUserGrammar::compile(&bin_spec)?;
    let mut bi = Interner::new();
    let s_pay = bi.intern("Payload");
    let s_n = bi.intern("n");
    let s_xs = bi.intern("xs");
    let mut bdoc = ParsedDocument {
        interner: bi,
        root_rule: s_pay,
        root: ParsedValueId(2),
        nodes: vec![
            ParsedNode::Scalar(ScalarValue::Int(1)),
            ParsedNode::List {
                items_start: u32::MAX,
                items_len: 1,
            },
            ParsedNode::Struct {
                rule: s_pay,
                alt_index: 0,
                fields_start: 0,
                fields_len: 2,
            },
        ],
        fields: vec![
            ParsedField {
                name: s_n,
                value: ParsedValueId(0),
            },
            ParsedField {
                name: s_xs,
                value: ParsedValueId(1),
            },
        ],
        items: vec![ParsedValueId(0)],
        text_pool: String::new(),
        byte_pool: Vec::new(),
    };
    assert!(matches!(
        bin_comp.serialize_bytes(&bdoc),
        Err(GrammarExecError::SerializeMismatch { .. })
    ));
    // Now set n = 2 and items_start = 0, items_len = 2 with only 1 item in `doc.items`
    // so the second element hits ListNext OOB cleanly.
    bdoc.nodes[0] = ParsedNode::Scalar(ScalarValue::Int(2));
    bdoc.nodes[1] = ParsedNode::List {
        items_start: 0,
        items_len: 2,
    };
    assert!(matches!(
        bin_comp.serialize_bytes(&bdoc),
        Err(GrammarExecError::SerializeMismatch { .. })
    ));
    Ok(())
}
