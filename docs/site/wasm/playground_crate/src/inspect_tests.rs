//! Unit tests for unwrapped script mode, JSON encoders, full static checker
//! symbol inspection, runtime value tracing, and loop stage tables.

#![forbid(unsafe_code)]

use std::collections::BTreeMap;

use zed_diag::{DiagDoc, Label, Severity};
use zed_intern::Interner;
use zed_kernel::{Closure, FamilyId, Value};
use zed_span::{BytePos, SourceMap, Span};

use super::*;

#[test]
fn json_formatters_and_diagnostic_encoders_cover_all_value_variants_and_escapes() {
    let mut interner = Interner::new();
    let k_ok = interner.intern("ok");
    let k_some = interner.intern("some");
    let k_a = interner.intern("a");
    let k_res = interner.intern("result");

    let mut esc = String::new();
    json::push_json_str(&mut esc, "\"\\\n\r\t\x07abc");
    assert_eq!(esc, "\"\\\"\\\\\\n\\r\\t\\u0007abc\"");

    for src in [
        "main() = (42, 2 ^ 70, 1r / 3r, 2.0, 2.5, 1.0e20);",
        "main() = (0.0 / 0.0, 1.0 / 0.0, -1.0 / 0.0);",
        "f(x: int) -> int = x;\nmain() = (f, 0..<5, [1, 2], { \"a\" -> 1 });",
    ] {
        let out = evaluate_source(src, true);
        assert!(out.contains("\"ok\":true"), "{src}\n=> {out}");
    }

    let mut rec = BTreeMap::new();
    rec.insert(k_res, Value::Bool(true));
    rec.insert(k_a, Value::Str("txt".to_owned()));
    let mut map_fam = BTreeMap::new();
    map_fam.insert(Value::Str("k".to_owned()), Value::Bool(true));
    let closure = Value::Closure(Closure {
        params: Vec::new(),
        body: zed_kernel::TermId(0),
        captures: BTreeMap::new(),
    });
    let values = [
        Value::Unit,
        Value::Bool(true),
        Value::Bool(false),
        Value::Str("hi".to_owned()),
        Value::Bytes(vec![1, 2, 3]),
        Value::Atom {
            name: k_ok,
            payload: Vec::new(),
        },
        Value::Atom {
            name: k_some,
            payload: vec![Value::Bool(true)],
        },
        Value::Tuple(vec![Value::Bool(true), Value::Bool(false)]),
        Value::Record(BTreeMap::new()),
        Value::Record(rec),
        Value::KeyPath(vec![Value::Str("x".to_owned())]),
        Value::IntervalSet(vec![(3, 3), (5, 9)]),
        Value::Family(BTreeMap::new()),
        Value::Family(map_fam),
        closure,
        Value::Lazy(FamilyId(0)),
        Value::UnboundKey,
    ];
    let sources = SourceMap::new();
    let empty_rep = inspect::InspectionReport::default();
    for v in &values {
        let enc = json::encode_success(
            v,
            None,
            "out",
            &["a: int".to_owned(), "b: int".to_owned()],
            &[],
            &sources,
            &interner,
            &empty_rep,
        );
        assert!(enc.contains("\"ok\":true"), "{enc}");
        assert!(enc.contains("\"symbols\":[]"), "{enc}");
    }
}

#[test]
fn json_diagnostic_encoders_cover_all_severities_and_missing_labels() {
    let mut sources = SourceMap::new();
    let fid = sources
        .add_file_raw("t.zed", "main() = 1;\n")
        .expect("file");
    let sp = Span::new(fid, BytePos(0), BytePos(4));
    let diags = vec![
        DiagDoc::error("E_TEST", sp, "err msg"),
        DiagDoc::warning("W_TEST", sp, "warn msg"),
        DiagDoc::remark("R_TEST", sp, "remark msg"),
        DiagDoc {
            code: "N_TEST".into(),
            severity: Severity::Note,
            headline: "note msg".to_owned(),
            labels: vec![Label {
                span: sp,
                message: "sec".to_owned(),
                primary: false,
            }],
            derivation: Vec::new(),
            notes: Vec::new(),
            repairs: Vec::new(),
            active_constraints: Vec::new(),
            target_blocker: None,
        },
        DiagDoc {
            code: "E_NOLBL".into(),
            severity: Severity::Error,
            headline: "no label".to_owned(),
            labels: Vec::new(),
            derivation: Vec::new(),
            notes: Vec::new(),
            repairs: Vec::new(),
            active_constraints: Vec::new(),
            target_blocker: None,
        },
    ];
    let empty_rep = inspect::InspectionReport::default();
    let interner = Interner::new();
    let enc = json::encode_success(
        &Value::Unit,
        None,
        "out",
        &["a: int".to_owned()],
        &diags,
        &sources,
        &interner,
        &empty_rep,
    );
    assert!(enc.contains("\"ok\":true"), "{enc}");
    let err_with_src = json::encode_error("boom", &diags, Some(&sources));
    assert!(
        err_with_src.contains("\"severity\":\"warning\""),
        "{err_with_src}"
    );
    assert!(
        err_with_src.contains("\"severity\":\"note\""),
        "{err_with_src}"
    );
    assert!(json::encode_error("boom", &[], None).contains("\"diagnostics\":[]"));
}

#[test]
fn unwrapped_scripts_support_bindings_helpers_main_args_format_and_utf16_spans() {
    // 1. Simple unwrapped script + trailing expression + result inlay.
    let simple = "x = 20;\ny = 22;\nx + y\n";
    let out = evaluate_source(simple, true);
    assert!(out.contains("\"ok\":true"), "{out}");
    assert!(out.contains("\"value\":\"42\""), "{out}");
    assert!(out.contains("\"result: 42\""), "{out}");
    assert!(out.contains("\"name\":\"x\",\"kind\":\"binding\""), "{out}");
    assert!(
        out.contains("\"name\":\"result\",\"kind\":\"expr\""),
        "{out}"
    );

    // 2. Helper + ALL_CAPS constant + dot-assign unwrapped script + partitioned helper.
    let helper_script = concat!(
        "SCALE = 10;\n",
        "boost(v: int) -> int = v * SCALE;\n",
        "raw = 4;\n",
        ".ans = boost(raw) + 2;\n",
    );
    let hout = evaluate_source(helper_script, true);
    assert!(hout.contains("\"ok\":true"), "{hout}");
    assert!(hout.contains("\"ans\":{\"surface\":\"42\""), "{hout}");
    assert!(hout.contains("S0 static constant"), "{hout}");

    // 3. Unwrapped script using `m.stdout` auto-injects `main(m: MainArgs)`.
    let stdio_script = "m.stdout <- \"hello unwrapped\\n\";\n.code = 7;\n";
    let sout = evaluate_source(stdio_script, true);
    assert!(sout.contains("\"ok\":true"), "{sout}");
    assert!(sout.contains("\"stdout\":\"hello unwrapped\\n\""), "{sout}");
    assert!(sout.contains("port(stdout)"), "{sout}");

    // 4. Format roundtrip on unwrapped scripts never injects `main()`.
    let messy = "boost(x:int)->int=x+1;\na=41;\nboost(a)";
    let fmt_json = format_source_json(messy);
    assert!(fmt_json.contains("\"ok\":true"), "{fmt_json}");
    assert!(
        !fmt_json.contains("main"),
        "formatter leaked main: {fmt_json}"
    );
    assert!(fmt_json.contains("a = 41;"), "{fmt_json}");

    // 5. Diagnostic line mapping on unwrapped script matches exact user line (line 3).
    let bad_line3 = "a = 1;\nb = 2;\nc = unknown_ident;\nc\n";
    let bad_out = evaluate_source(bad_line3, false);
    assert!(bad_out.contains("\"ok\":false"), "{bad_out}");
    assert!(bad_out.contains("\"line\":3"), "{bad_out}");

    // 6. Non-ASCII (`°C`, `—`, `×`) UTF-16 offset mapping matches exact JS code units.
    let non_ascii = "// 25 °C — Δ × 2\ntemp = 25;\ntemp + 1\n";
    let utf16_units: Vec<u16> = non_ascii.encode_utf16().collect();
    let idx = span_map::Utf16Index::new(non_ascii);
    let byte_off = u32::try_from(non_ascii.find("temp =").unwrap_or(0)).unwrap_or(0);
    let u16_s = idx.byte_to_utf16(byte_off) as usize;
    let u16_e = idx.byte_to_utf16(byte_off + 4) as usize;
    assert_eq!(String::from_utf16_lossy(&utf16_units[u16_s..u16_e]), "temp");
}

#[test]
fn inspector_reports_refinements_units_derivatives_taints_traits_and_effects() {
    // 1. Refinements + failure unions (`#outOfBounds` / `#divByZero`).
    let refine_src = concat!(
        "xs = [10, 20, 30];\n",
        "idx = 1;\n",
        "picked = xs[idx];\n",
        "bad = xs[9];\n",
        "(picked, bad)\n",
    );
    let rout = evaluate_source(refine_src, true);
    assert!(rout.contains("\"ok\":true"), "{rout}");
    assert!(rout.contains("\"type\":\"1\""), "{rout}");
    assert!(rout.contains("#outOfBounds"), "{rout}");

    // 2. Physical units, compound energy `(J)`, affine `degC`, and `derivative` units!
    let units_src = concat!(
        "pos(t: f64 with units(\"s\")) -> f64 with units(\"m\") = ",
        "(3.0 with units(\"m s^-2\")) * t * t;\n",
        "mass = 2.0 with units(\"kg\");\n",
        "vel = derivative(pos)(2.0 with units(\"s\"));\n",
        "energy = 0.5 * mass * vel * vel;\n",
        "room = 20.0 with units(\"degC\");\n",
        ".ke = energy;\n",
        ".temp = room + (5.0 with units(\"K\"));\n",
    );
    let uout = evaluate_source(units_src, true);
    assert!(uout.contains("\"ok\":true"), "{uout}");
    assert!(uout.contains("\"units\":\"m/s\""), "{uout}");
    assert!(uout.contains("(J)"), "{uout}");
    assert!(uout.contains("(affine)"), "{uout}");
    assert!(uout.contains("\"inexact\""), "{uout}");

    // Check-only mode (`check_zed`) also populates static checker `symbols` + units!
    let ucheck = evaluate_source(units_src, false);
    assert!(ucheck.contains("\"ok\":true"), "{ucheck}");
    assert!(ucheck.contains("\"units\":\"m/s\""), "{ucheck}");

    // 3. Taints (`#secret`), `@cryptosafe`, `@erased`, algebraic traits, and `pure` effects.
    let sec_src = concat!(
        "@associative\n@commutative\n",
        "combine(a: int, b: int) -> int = a + b;\n",
        "@cryptosafe\n",
        "selectShare(take: bool with taint(#secret), a: int[0..=255], b: int[0..=255]) -> int = ",
        "if take then a else b;\n",
        "keep(@erased ghost: int, x: int) -> int = x;\n",
        "secretBit = true with taint(#secret);\n",
        "chosen = selectShare(secretBit, 40, 90);\n",
        ".sum = combine(1, keep(99, 2));\n",
        ".share = chosen;\n",
    );
    let sout = evaluate_source(sec_src, true);
    assert!(sout.contains("\"ok\":true"), "{sout}");
    assert!(sout.contains("\"#secret\""), "{sout}");
    assert!(sout.contains("\"@cryptosafe\""), "{sout}");
    assert!(sout.contains("\"@erased\""), "{sout}");
    assert!(sout.contains("\"associative\""), "{sout}");
    assert!(sout.contains("\"commutative\""), "{sout}");
    assert!(sout.contains("\"pure\""), "{sout}");
}

#[test]
fn inspector_records_loop_stage_tables_and_caps_large_loops_cleanly() {
    // 1. Small multi-variable loop records every step stage (`step: 0..=4`).
    let small_loop = concat!(
        "total = loop {\n",
        "  initial .i = 0;\n",
        "  initial .acc = 0;\n",
        "  while i < 4;\n",
        "  i' = i + 1;\n",
        "  acc' = acc + i';\n",
        "}.acc;\n",
        "total\n",
    );
    let sout = evaluate_source(small_loop, true);
    assert!(sout.contains("\"ok\":true"), "{sout}");
    assert!(sout.contains("\"value\":\"10\""), "{sout}");
    assert!(sout.contains("\"kind\":\"loopVar\""), "{sout}");
    assert!(sout.contains("\"stages\":["), "{sout}");
    assert!(sout.contains("{\"step\":0,\"value\":\"0\"}"), "{sout}");
    assert!(sout.contains("\"value\":\"10\"}"), "{sout}");

    // 2. 200-iteration loop caps stored stages at 64 + final row while reporting `totalStages`.
    let big_loop = concat!(
        "sum = loop {\n",
        "  initial .i = 0;\n",
        "  initial .acc = 0;\n",
        "  while i < 200;\n",
        "  i' = i + 1;\n",
        "  acc' = acc + i';\n",
        "}.acc;\n",
        "sum\n",
    );
    let bout = evaluate_source(big_loop, true);
    assert!(bout.contains("\"ok\":true"), "{bout}");
    assert!(bout.contains("\"value\":\"20100\""), "{bout}");
    assert!(bout.contains("\"totalStages\":200"), "{bout}");
    assert!(
        bout.contains("{\"step\":199,\"value\":\"20100\"}"),
        "{bout}"
    );
}

#[test]
fn typed_array_and_tuple_canonical_and_surface_formatting() {
    // 1. Record containing `[int]` array (`morphisms-scan-reduce` exact example).
    let scan_src = concat!(
        "main() {\n",
        "  xs = [3, 5, 2, 8];\n",
        "  scaled = for x in xs { x * 2 };\n",
        "  .running = scaled.scan(0, (+));\n",
        "  .total = scaled >< (+);\n",
        "  .peak = scaled >< max;\n",
        "}\n",
    );
    let scan_out = evaluate_source(scan_src, true);
    assert!(scan_out.contains("\"ok\":true"), "{scan_out}");
    assert!(
        scan_out.contains(
            "\"canonical\":\"record:{running=array:[int:6,int:16,int:20,int:36],total=int:36,peak=int:16}\""
        ),
        "{scan_out}"
    );
    assert!(scan_out.contains("[6, 16, 20, 36]"), "{scan_out}");
    assert!(scan_out.contains("\"kind\":\"list\""), "{scan_out}");

    // 2. Top-level array vs tuple vs nested arrays/tuples vs atom payload & union.
    let arr_out = evaluate_source("main() -> [int] = [1, 2, 3];\n", true);
    assert!(
        arr_out.contains("\"canonical\":\"array:[int:1,int:2,int:3]\""),
        "{arr_out}"
    );
    assert!(arr_out.contains("\"value\":\"[1, 2, 3]\""), "{arr_out}");

    let tup_out = evaluate_source("main() -> (int, [int]) = (7, [1, 2]);\n", true);
    assert!(
        tup_out.contains("\"canonical\":\"tuple:(int:7,array:[int:1,int:2])\""),
        "{tup_out}"
    );
    assert!(tup_out.contains("\"value\":\"(7, [1, 2])\""), "{tup_out}");

    let atom_out = evaluate_source(
        "f(ok: bool) -> #ok([int]) | #err(int) = if ok then #ok([4, 5]) else #err(0);\nmain() = f(true);\n",
        true,
    );
    assert!(
        atom_out.contains("\"canonical\":\"atom:#ok(array:[int:4,int:5])\""),
        "{atom_out}"
    );
    assert!(atom_out.contains("\"value\":\"#ok([4, 5])\""), "{atom_out}");

    // 3. Direct TypeArena edge cases: union of differing array elems, ambiguous array|tuple, Mu.
    let mut arena = zed_types::TypeArena::new();
    let t_int = arena.intern(zed_types::TypeNode::Unit);
    let t_bool = arena.intern(zed_types::TypeNode::Bool);
    let arr_i = arena.intern(zed_types::TypeNode::Array {
        elem: t_int,
        len: None,
    });
    let arr_b = arena.intern(zed_types::TypeNode::Array {
        elem: t_bool,
        len: None,
    });
    let tup2 = arena.intern(zed_types::TypeNode::Tuple(vec![t_int, t_int].into()));
    let u_arrs = arena.union(vec![arr_i, arr_b]);
    let u_same = arena.union(vec![arr_i, arr_i]);
    let u_ambig = arena.union(vec![arr_i, tup2]);
    let mu_arr = arena.intern(zed_types::TypeNode::Mu {
        name: None,
        body: arr_i,
    });
    let interner = Interner::new();
    let v2 = Value::Tuple(vec![Value::Int(1.into()), Value::Int(2.into())]);
    assert_eq!(
        json::format_canonical_guided(
            &v2,
            Some(json::TypeGuide {
                ty: u_arrs,
                arena: &arena
            }),
            &interner
        ),
        "array:[int:1,int:2]"
    );
    assert_eq!(
        json::format_canonical_guided(
            &v2,
            Some(json::TypeGuide {
                ty: u_same,
                arena: &arena
            }),
            &interner
        ),
        "array:[int:1,int:2]"
    );
    assert_eq!(
        json::format_canonical_guided(
            &v2,
            Some(json::TypeGuide {
                ty: u_ambig,
                arena: &arena
            }),
            &interner
        ),
        "tuple:(int:1,int:2)"
    );
    assert_eq!(
        json::format_canonical_guided(
            &v2,
            Some(json::TypeGuide {
                ty: mu_arr,
                arena: &arena
            }),
            &interner
        ),
        "array:[int:1,int:2]"
    );
}

#[test]
fn lib_edge_guards_return_type_miss_empty_pack_and_alloc_overflow() {
    let mut it = Interner::new();
    let staged = zed_stage::compile_unit_interleaved_with_mode(
        FileId(0),
        "main() -> int = 1;\n",
        zed_check::intrinsics::IntrinsicCheckConfig::default(),
        &mut it,
        StageLimits::default(),
        SyntaxMode::DotAssign,
    )
    .expect("stage");
    let missing = it.intern("not_a_fn");
    assert!(extract_main_return_type(&staged, missing).is_none());
    assert_eq!(pack_utf8(String::new()) & 0xffff_ffff, 0);
    assert!(alloc(usize::MAX).is_null());
}
