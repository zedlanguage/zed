//! Native unit tests for `zed-playground-wasm` covering `lib.rs`, `json.rs`,
//! `ad.rs`, and `prelude.rs` (R3-A10).

use std::collections::BTreeMap;

use zed_diag::{DiagDoc, Label, Severity};
use zed_intern::Interner;
use zed_kernel::{Closure, FamilyId, Value};
use zed_span::{BytePos, FileId, SourceMap, Span};
use zed_zir::{FuncId, ZirAdKind, ZirAdSite};

use super::*;

#[test]
fn c_abi_exports_eval_check_format_and_alloc_edges() {
    // Null / empty safety checks and direct alloc/read_input/dealloc round-trip.
    assert_eq!(read_input(std::ptr::null(), 5), "");
    assert_eq!(read_input(std::ptr::null(), 0), "");
    dealloc(std::ptr::null_mut(), 0);
    let zero_ptr = alloc(0);
    assert!(!zero_ptr.is_null());
    dealloc(zero_ptr, 0);

    let sample = b"hello playground";
    let buf = alloc(sample.len());
    assert!(!buf.is_null());
    // SAFETY: `buf` was allocated with `alloc(sample.len())` and is non-null.
    unsafe {
        std::ptr::copy_nonoverlapping(sample.as_ptr(), buf, sample.len());
    }
    assert_eq!(read_input(buf, sample.len()), "hello playground");
    dealloc(buf, sample.len());

    // Exercise the exported C-ABI entrypoints (`eval_zed`, `check_zed`, `format_zed`).
    // Note: `pack_utf8` packs `(ptr32 << 32) | len` for wasm32; on 64-bit native hosts
    // the low 32 bits carry the exact UTF-8 byte length of the JSON response.
    let src = "main() -> int = 20 + 22;\n";
    let ev_packed = eval_zed(src.as_ptr(), src.len());
    assert_eq!(
        (ev_packed & 0xffff_ffff) as usize,
        evaluate_source(src, true).len()
    );

    let chk_packed = check_zed(src.as_ptr(), src.len());
    assert_eq!(
        (chk_packed & 0xffff_ffff) as usize,
        evaluate_source(src, false).len()
    );

    let messy = "main()->int=1+2;";
    let fmt_packed = format_zed(messy.as_ptr(), messy.len());
    assert_eq!(
        (fmt_packed & 0xffff_ffff) as usize,
        format_source_json(messy).len()
    );

    let bad_fmt = format_source_json("main() = (;");
    assert!(bad_fmt.contains("\"ok\":false"), "{bad_fmt}");
    assert!(bad_fmt.contains("Format failed"), "{bad_fmt}");
}

#[test]
fn evaluate_source_covers_main_args_stdio_inlays_errors_and_erased() {
    // 1. `main(m: MainArgs)` with string + non-string stdout pushes and top inlays.
    let cli_src = r#"
top_k: int = 7;
helper(x: int) -> int = x + top_k;
main(m: MainArgs) -> { result: int, label: Utf8String } {
  m.stdout <- "hello\n";
  m.stdout <- 99;
  .result = helper(35);
  .label = "done";
}
"#;
    let res = evaluate_source(cli_src, true);
    assert!(res.contains("\"ok\":true"), "{res}");
    assert!(res.contains("\"stdout\":\"hello\\n99\""), "{res}");
    assert!(res.contains("\"inlays\":["), "{res}");
    assert!(res.contains("helper:"), "{res}");
    assert!(res.contains("\"label\":{"), "{res}");

    // 2. Check-only mode without main succeeds; execute mode without main reports clear error.
    let no_main = "add1(x: int) -> int = x + 1;\n";
    assert!(evaluate_source(no_main, false).contains("\"ok\":true"));
    let no_main_exec = evaluate_source(no_main, true);
    assert!(no_main_exec.contains("Define a `main()"), "{no_main_exec}");

    // 3. `main` identifier mentioned in comment/binding without function definition.
    let non_fn_main = "main: int = 5;\n";
    let nm_exec = evaluate_source(non_fn_main, true);
    assert!(
        nm_exec.contains("Define a `main()` or `main(m: MainArgs)`"),
        "{nm_exec}"
    );

    // 4. Syntax error, resolve errors (UnresolvedName, DuplicateDef, UnusedBinding, other), and unit error.
    let syn_err = evaluate_source("main() -> int = +;\n", true);
    assert!(syn_err.contains("\"ok\":false"), "{syn_err}");

    let res_unres = evaluate_source("main() -> int = missing_name;\n", true);
    assert!(res_unres.contains("E_RES_UNRESOLVED"), "{res_unres}");

    let res_dup = evaluate_source("x: int = 1;\nx: int = 2;\nmain() -> int = x;\n", true);
    assert!(res_dup.contains("E_RES_DUPLICATE"), "{res_dup}");

    let res_unused = evaluate_source("main() -> int { unused_x = 1; 2 }\n", true);
    assert!(res_unused.contains("W_UNUSED_VALUE"), "{res_unused}");

    // Exercise `resolve_error_summary` directly across all variants including `UnusedBinding`.
    let mut r_int = Interner::new();
    let r_sym = r_int.intern("u");
    let (u_code, _, _) = resolve_error_summary(
        &ResolveError::UnusedBinding {
            name: r_sym,
            span: Span::synthetic(),
        },
        &r_int,
    );
    assert_eq!(u_code, "E_RES_UNUSED_BINDING");

    let res_other = evaluate_source("import nonexistent_unit.{foo};\nmain() -> int = 1;\n", true);
    assert!(res_other.contains("E_RESOLVE"), "{res_other}");

    // Higher-order unit mismatch caught in playground too (R3-A1 parity).
    let ho_bad = concat!(
        "pos(t: f64 with units(\"s\")) -> f64 with units(\"m\") = (3.0 with units(\"m s^-2\")) * t * t;\n",
        "apply(f: (f64 with units(\"kg\")) -> f64 with units(\"m\")) -> f64 { y = f(2.0 with units(\"kg\")); y without units(\"m\") }\n",
        "main() -> f64 = apply(if true then pos else pos);\n",
    );
    let ho_out = evaluate_source(ho_bad, false);
    assert!(ho_out.contains("E_UNIT_MISMATCH"), "{ho_out}");

    // 5. `@erased` valid and refusal paths.
    let erased_ok = "f(@erased n: int, x: int) -> int = x;\nmain() -> int = f(1, 42);\n";
    let e_ok = evaluate_source(erased_ok, true);
    assert!(e_ok.contains("\"ok\":true"), "{e_ok}");

    let erased_bad = "f(@erased n: int) -> int = n;\nmain() -> int = f(1);\n";
    let e_bad = evaluate_source(erased_bad, false);
    assert!(e_bad.contains("E_ERASED_RUNTIME_READ"), "{e_bad}");

    // Exercise `append_erased_diags`, `execute_staged_main` (`elaborated == None`), and
    // `collect_top_inlays` (`__zed_` skip) directly.
    let mut e_int = Interner::new();
    let icfg = zed_check::intrinsics::IntrinsicCheckConfig::default();
    let mut e_staged = zed_stage::compile_unit_interleaved_with_mode(
        FileId(0),
        "__zed_hidden: int = 1;\nmain() -> int { @erased aux = 1; aux }\n",
        icfg,
        &mut e_int,
        StageLimits::default(),
        SyntaxMode::DotAssign,
    )
    .expect("stage erased");
    let mut empty_bag = DiagBag::new();
    append_erased_diags(
        "__zed_hidden: int = 1;\nmain() -> int { @erased aux = 1; aux }\n",
        &e_staged,
        &e_int,
        &mut empty_bag,
    );
    assert!(empty_bag.has_errors(), "expected E_ERASED_FLOW refusal");
    let inlays = collect_top_inlays(&e_staged, &e_int, 100);
    assert!(
        inlays.iter().all(|s| !s.starts_with("__zed_")),
        "{inlays:?}"
    );
    let mut sm = SourceMap::new();
    let _ = sm.add_file_raw("p.zed", "main() -> int = 1;\n");
    e_staged.elaborated = None;
    let no_elab = execute_staged_main(&e_staged, &mut e_int, &inlays, &empty_bag, &sm);
    assert!(no_elab.contains("no executable body"), "{no_elab}");

    // 6. Runtime evaluation error path (tight infinite loop hits fuel budget quickly).
    let fuel_src = "main() -> int = loop { initial .x = 0; x' = x + 1; }.x;\n";
    let fuel_out = evaluate_source(fuel_src, true);
    assert!(
        fuel_out.contains("Runtime evaluation stopped"),
        "{fuel_out}"
    );
}

#[test]
fn ad_and_symbolic_lowering_cover_all_operators_modes_and_edges() {
    let cases = [
        // Numeric first-order and higher-order AD (StrictIeee, Reals, kinks: #zero).
        "f(x: f64) -> f64 = x * x * x;\nmain() -> f64 = gradient(f)(2.0);\n",
        "f(x: f64, y: f64) -> f64 = x * y + y;\nmain() = jvp(f)(2.0, 3.0, 1.0, 0.0);\n",
        "f(x: f64, y: f64) -> f64 = x * y;\nmain() = vjp(f)(2.0, 3.0, 1.0);\n",
        "f(x: f64, y: f64) -> f64 = x * x * y;\nmain() = hvp(f)(2.0, 3.0, 1.0, 0.0);\n",
        "f(x: f64) -> f64 = x * x;\nmain() -> f64 = gradient(f, laws: #reals, kinks: #zero)(2.0);\n",
        "f(x: f64) -> f64 = x * x;\nmain() = jvp(f, laws: #reals, kinks: #zero)(1.0, 1.0);\n",
        "f(x: f64, y: f64) -> f64 = x * x * y;\nmain() = hvp(f, laws: #reals, kinks: #zero)(2.0, 3.0, 1.0, 0.0);\n",
        // All 9 symbolic operators (`derivative` strict & reals & rat, `simplify`, `expand`,
        // `integral`, `nnf`, `anf`, `dnf`, `cnf`, `collect`).
        "p(x: rat) -> rat = (x + 1r) * (x + 1r);\nmain() = {\n  .e = expand(p)(3r);\n  .s = simplify(p)(3r);\n  .i = integral(p)(3r, 0r);\n  .d = derivative(p)(3r);\n};\n",
        "p(x: f64, y: f64) -> f64 = x * y + y;\nmain() = (derivative(p, axis: 1)(2.0, 3.0), derivative(p, laws: #reals)(2.0, 3.0));\n",
        "orig(x: bool, y: bool, z: bool) -> bool = !(x && y) || (x && z);\nmain() = {\n  .n = nnf(orig)(true, false, true);\n  .a = anf(orig)(true, false, true);\n  .d = dnf(orig)(true, false, true);\n  .c = cnf(orig)(true, false, true);\n  .k = collect(orig)(true, false, true);\n};\n",
    ];
    for src in cases {
        let out = evaluate_source(src, true);
        assert!(
            out.contains("\"ok\":true"),
            "AD case failed:\n{src}\n=> {out}"
        );
    }
    // Stage error path in `evaluate_source`.
    let stage_err = evaluate_source(
        "f(x: f64) -> f64 = x * x + sin(x);\nmain() -> f64 = gradient(f)(1.0);\n",
        true,
    );
    assert!(stage_err.contains("Stage error"), "{stage_err}");

    // Direct `ad::lower_staged_ad` on freshly elaborated (unlowered) Jvp, Vjp, Grad, Hvp,
    // and strict-IEEE / Reals SymDiff sites so every branch in `ad.rs` executes directly.
    let unlowered_ad_progs = [
        "f(x: f64, y: f64) -> f64 = x * y;\nmain() = jvp(f)(2.0, 3.0, 1.0, 0.0);\n",
        "f(x: f64, y: f64) -> f64 = x * y;\nmain() = jvp(f, laws: #reals, kinks: #zero)(2.0, 3.0, 1.0, 0.0);\n",
        "f(x: f64, y: f64) -> f64 = x * y;\nmain() = vjp(f)(2.0, 3.0, 1.0);\n",
        "f(x: f64) -> f64 = x * x;\nmain() -> f64 = gradient(f)(3.0);\n",
        "f(x: f64) -> f64 = x * x;\nmain() -> f64 = gradient(f, laws: #reals, kinks: #zero)(3.0);\n",
        "f(x: f64, y: f64) -> f64 = x * x * y;\nmain() = hvp(f)(2.0, 3.0, 1.0, 0.0);\n",
        "f(x: f64, y: f64) -> f64 = x * x * y;\nmain() = hvp(f, laws: #reals, kinks: #zero)(2.0, 3.0, 1.0, 0.0);\n",
        "p(x: f64) -> f64 = x * x;\nmain() -> f64 = derivative(p)(3.0);\n",
    ];
    for src in unlowered_ad_progs {
        let mut it = Interner::new();
        let (parsed, resolved, typed) = zed_check::check_module_source_with_config(
            FileId(0),
            src,
            &mut it,
            zed_check::CheckConfig::DOT_ASSIGN,
        );
        assert!(!typed.has_errors(), "check failed on:\n{src}");
        let (mut zir_mod, _) = zed_check::elab::lower_unit_to_zir(
            &parsed.arena,
            &parsed.top_decls,
            &resolved,
            &typed,
            &it,
        )
        .expect("lower_unit_to_zir");
        for site in &mut zir_mod.ad_sites {
            site.lowered = false;
        }
        let mut staged = zed_stage::compile_unit_interleaved_with_mode(
            FileId(0),
            src,
            zed_check::intrinsics::IntrinsicCheckConfig::default(),
            &mut it,
            StageLimits::default(),
            SyntaxMode::DotAssign,
        )
        .expect("stage");
        // Replace with freshly elaborated unlowered module so `lower_staged_ad` runs all AD passes!
        staged.elaborated.as_mut().expect("elab").module = zir_mod;
        assert!(
            ad::lower_staged_ad(&mut staged, &it).is_ok(),
            "lower_staged_ad failed on:\n{src}"
        );
    }

    // Direct `ad::lower_staged_ad` edge coverage: already-lowered site, OOB primal/target errors, and `elaborated == None`.
    let mut interner = Interner::new();
    let icfg = zed_check::intrinsics::IntrinsicCheckConfig::default();
    let mut staged = zed_stage::compile_unit_interleaved_with_mode(
        FileId(0),
        "p(x: f64) -> f64 = x * x;\nmain() -> f64 = p(2.0);\n",
        icfg,
        &mut interner,
        StageLimits::default(),
        SyntaxMode::DotAssign,
    )
    .expect("stage");
    // Already-lowered site skipped cleanly.
    if let Some(elab) = staged.elaborated.as_mut() {
        elab.module.ad_sites.push(ZirAdSite {
            func: FuncId(0),
            primal_func: FuncId(0),
            kind: ZirAdKind::SymDiff,
            axis: 0,
            use_reals: false,
            kinks_zero: false,
            checkpoints: None,
            steps: None,
            lowered: true,
        });
    }
    assert!(ad::lower_staged_ad(&mut staged, &interner).is_ok());

    // Mixed lowered + pending site exercises `if site.lowered { continue; }`, and invalid `entry`
    // after lowering exercises `validate_module(&elab.module)?`.
    {
        let mut s_mix = zed_stage::compile_unit_interleaved_with_mode(
            FileId(0),
            "p(x: f64) -> f64 = x * x;\nmain() -> f64 = p(2.0);\n",
            icfg,
            &mut interner,
            StageLimits::default(),
            SyntaxMode::DotAssign,
        )
        .expect("stage mix");
        if let Some(elab) = s_mix.elaborated.as_mut() {
            elab.module.ad_sites.push(ZirAdSite {
                func: FuncId(0),
                primal_func: FuncId(0),
                kind: ZirAdKind::SymDiff,
                axis: 0,
                use_reals: true,
                kinks_zero: false,
                checkpoints: None,
                steps: None,
                lowered: true,
            });
            elab.module.ad_sites.push(ZirAdSite {
                func: FuncId(0),
                primal_func: FuncId(0),
                kind: ZirAdKind::SymDiff,
                axis: 0,
                use_reals: true,
                kinks_zero: false,
                checkpoints: None,
                steps: None,
                lowered: false,
            });
            elab.module.entry = Some(FuncId(999));
        }
        assert!(ad::lower_staged_ad(&mut s_mix, &interner).is_err());
    }

    // Pending sites hitting error propagation paths across Hvp, Jvp, Vjp, Grad, and symbolic ops
    // (out-of-bounds primal/target, splice target OOB, or non-boolean formula for normal forms).
    for (kind, primal, target) in [
        (ZirAdKind::Hvp, FuncId(999), FuncId(0)),
        (ZirAdKind::Hvp, FuncId(0), FuncId(999)),
        (ZirAdKind::Jvp, FuncId(999), FuncId(0)),
        (ZirAdKind::Jvp, FuncId(0), FuncId(999)),
        (ZirAdKind::Vjp, FuncId(999), FuncId(0)),
        (ZirAdKind::Vjp, FuncId(0), FuncId(999)),
        (ZirAdKind::Grad, FuncId(999), FuncId(0)),
        (ZirAdKind::Grad, FuncId(0), FuncId(999)),
        (ZirAdKind::SymDiff, FuncId(999), FuncId(0)),
        (ZirAdKind::SymDiff, FuncId(0), FuncId(999)),
        (ZirAdKind::SymNnf, FuncId(0), FuncId(0)),
        (ZirAdKind::SymAnf, FuncId(0), FuncId(0)),
        (ZirAdKind::SymDnf, FuncId(0), FuncId(0)),
        (ZirAdKind::SymCnf, FuncId(0), FuncId(0)),
    ] {
        let mut s_err = zed_stage::compile_unit_interleaved_with_mode(
            FileId(0),
            "p(x: f64) -> f64 = x * x;\nmain() -> f64 = p(2.0);\n",
            icfg,
            &mut interner,
            StageLimits::default(),
            SyntaxMode::DotAssign,
        )
        .expect("stage err");
        if let Some(elab) = s_err.elaborated.as_mut() {
            elab.module.ad_sites.push(ZirAdSite {
                func: target,
                primal_func: primal,
                kind,
                axis: 0,
                use_reals: false,
                kinks_zero: false,
                checkpoints: None,
                steps: None,
                lowered: false,
            });
        }
        assert!(
            ad::lower_staged_ad(&mut s_err, &interner).is_err(),
            "expected error for {kind:?} primal={primal:?} target={target:?}"
        );
    }

    // Exercise `from_zir_region_with_math` error path (unsupported primop in symbolic primal) and
    // `SymIntegral` error path (non-integrable rational division `1 / x`).
    for (src, kind) in [
        (
            "p(x: f64) -> f64 = x / x;\nmain() -> f64 = p(2.0);\n",
            ZirAdKind::SymIntegral,
        ),
        (
            "p(x: int) -> Utf8String = \"hi\";\nmain() -> Utf8String = p(1);\n",
            ZirAdKind::SymSimplify,
        ),
        (
            "p(x: Utf8String) -> Utf8String = x;\nmain() -> Utf8String = p(\"a\");\n",
            ZirAdKind::Hvp,
        ),
        (
            "p(x: Utf8String) -> Utf8String = x;\nmain() -> Utf8String = p(\"a\");\n",
            ZirAdKind::Jvp,
        ),
        (
            "p(x: Utf8String) -> Utf8String = x;\nmain() -> Utf8String = p(\"a\");\n",
            ZirAdKind::Grad,
        ),
        (
            "p(x: Utf8String) -> Utf8String = x;\nmain() -> Utf8String = p(\"a\");\n",
            ZirAdKind::Vjp,
        ),
    ] {
        let mut s_err = zed_stage::compile_unit_interleaved_with_mode(
            FileId(0),
            src,
            icfg,
            &mut interner,
            StageLimits::default(),
            SyntaxMode::DotAssign,
        )
        .expect("stage sym err");
        if let Some(elab) = s_err.elaborated.as_mut() {
            elab.module.ad_sites.push(ZirAdSite {
                func: FuncId(0),
                primal_func: FuncId(0),
                kind,
                axis: 0,
                use_reals: false,
                kinks_zero: false,
                checkpoints: None,
                steps: None,
                lowered: false,
            });
        }
        assert!(
            ad::lower_staged_ad(&mut s_err, &interner).is_err(),
            "expected symbolic error for {kind:?}"
        );
    }

    // `elaborated == None` returns `Ok(())`.
    staged.elaborated = None;
    assert!(ad::lower_staged_ad(&mut staged, &interner).is_ok());
}

#[test]
fn prelude_linker_covers_no_seed_refs_mangling_and_all_decl_kinds() {
    // 1. No embedded prelude exports referenced -> unchanged, `trusted_prelude_start == None`.
    let plain = prelude::prepare_with_prelude("main() -> int = 1;");
    assert_eq!(plain.effective, "main() -> int = 1;");
    assert_eq!(plain.trusted_prelude_start, None);

    // 2. Real prelude export (`popcount`) without trailing newline appends prelude hygienically.
    let with_pop = prelude::prepare_with_prelude("main() -> int = popcount(15i64);");
    assert!(with_pop.trusted_prelude_start.is_some());
    assert!(with_pop.effective.len() > "main() -> int = popcount(15i64);".len());

    // 3. User definitions colliding with prelude value/type/struct names trigger mangling across
    //    `Function`, `Method`, `Signature`, `Bind` (named + wildcard), `Struct`, `TypeAlias`,
    //    `Law` (other decl), and `@pure` wrappers.
    let collide_src = r#"
@pure
abs(x: int) -> int = x;
struct Box { v: int }
type MyAlias = int;
sig_only: int;
Box.m() -> int = this.v;
val_bind = 1;
_ = 2;
law triv() = true;
main() -> int = popcount(7i64) + abs(val_bind);
"#;
    let mangled = prelude::prepare_with_prelude(collide_src);
    assert!(mangled.trusted_prelude_start.is_some());
    assert!(mangled.effective.contains("popcount"));

    // 4. `push_rewritten_decl` with empty mangled set + `compute_mangled` OOB idx guard.
    let mut buf = String::new();
    prelude::push_rewritten_decl(
        &mut buf,
        "local f() = 1;",
        &zed_hash::FastHashSet::default(),
    );
    assert_eq!(buf, "f() = 1;");
    let iface = zed_resolve::build_embedded_prelude_interface();
    let empty_set = std::collections::BTreeSet::new();
    assert!(prelude::compute_mangled(&iface, &[u32::MAX], &empty_set, &empty_set).is_empty());
}

#[test]
fn json_formatters_and_diagnostic_encoders_cover_all_value_variants_and_escapes() {
    let mut interner = Interner::new();
    let k_ok = interner.intern("ok");
    let k_some = interner.intern("some");
    let k_a = interner.intern("a");
    let k_res = interner.intern("result");

    // 1. JSON string escapes including control chars.
    let mut esc = String::new();
    json::push_json_str(&mut esc, "\"\\\n\r\t\x07abc");
    assert_eq!(esc, "\"\\\"\\\\\\n\\r\\t\\u0007abc\"");

    // 2. End-to-end evaluation covering Int, BigInt (`1 << 70`), Rat, F64 (whole, frac, 1e20, NaN,
    //    +inf, -inf), Range, Closure, and Seq/Map Families through `format_surface`/`format_canonical`.
    let val_progs = [
        "main() = (42, 2 ^ 70, 1r / 3r, 2.0, 2.5, 1.0e20);",
        "main() = (0.0 / 0.0, 1.0 / 0.0, -1.0 / 0.0);",
        "f(x: int) -> int = x;\nmain() = (f, 0..<5, [1, 2], { \"a\" -> 1 });",
    ];
    for src in val_progs {
        let out = evaluate_source(src, true);
        assert!(out.contains("\"ok\":true"), "{src}\n=> {out}");
    }

    // 3. Direct `Value` variants covering every remaining branch in `json.rs`.
    let empty_rec = BTreeMap::new();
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
        Value::Record(empty_rec),
        Value::Record(rec),
        Value::KeyPath(vec![Value::Str("x".to_owned())]),
        Value::IntervalSet(vec![(3, 3), (5, 9)]),
        Value::Family(BTreeMap::new()),
        Value::Family(map_fam),
        closure,
        Value::Lazy(FamilyId(0)),
        Value::UnboundKey,
    ];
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
    for v in &values {
        let s = json::format_surface(v, &interner);
        let c = json::format_canonical(v, &interner);
        assert!(!s.is_empty() && !c.is_empty());
        let enc = json::encode_success(
            v,
            "out",
            &["a: int".to_owned(), "b: int".to_owned()],
            &diags,
            &sources,
            &interner,
        );
        assert!(enc.contains("\"ok\":true"), "{enc}");
    }
    let err_with_src = json::encode_error("boom", &diags, Some(&sources));
    assert!(
        err_with_src.contains("\"severity\":\"warning\""),
        "{err_with_src}"
    );
    assert!(
        err_with_src.contains("\"severity\":\"note\""),
        "{err_with_src}"
    );
    let err_no_src = json::encode_error("boom", &[], None);
    assert!(err_no_src.contains("\"diagnostics\":[]"), "{err_no_src}");
}
