//! Wave 2 upper-crate coverage suite D for `zed-check`:
//! Keypath (`keypath_check.rs`), kernel call args & reachability (`elab/kernel_call_args.rs`,
//! `elab/reach.rs`), atom fields (`atom_fields.rs`), ports & verify (`elab/lower_ports.rs`,
//! `elab/verify.rs`), overloads (`elab/lower_overload_val.rs`), WTO fixpoint
//! (`rec/wto.rs`, `rec/wto_bridge.rs`), gen facets & indexed bounds (`gen/facet_check.rs`,
//! `gen/indexed_bounds.rs`), patterns & flow & ops & calls & cone_walk
//! (`elab/lower_expr_pat_pred.rs`, `elab/kernel_bridge_pat.rs`, `elab/lower_expr_enter.rs`,
//! `elab/kernel_bridge_ops.rs`, `elab/kernel_bridge_flow.rs`, `ops.rs`, `calls.rs`, `cone_walk.rs`).

#![forbid(unsafe_code)]

use std::error::Error;

use zed_check::elab::{ElabReachRoots, elaborate_unit_checked, elaborate_unit_checked_with_roots};
use zed_check::{MustConsumeDecl, check_unit, standard_prelude_with_collections};
use zed_intern::Interner;
use zed_resolve::resolve_unit;
use zed_span::{FileId, Span};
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
    let typed = check_unit(
        &parsed.arena,
        &parsed.top_decls,
        &resolved,
        &mut interner,
        Some(src),
    );
    let errs = typed.diags.error_count();
    Ok((typed, errs))
}

fn check_and_elab(src: &str) -> Result<zed_check::elab::ElaboratedUnit, Box<dyn Error>> {
    let mut interner = Interner::new();
    let parsed = parse_module(FileId(0), src, &mut interner);
    assert!(
        parsed.errors.is_empty(),
        "unexpected parse errors in:\n{src}\nerrors: {:?}",
        parsed.errors
    );
    let prelude = standard_prelude_with_collections(&mut interner);
    let resolved = resolve_unit(&parsed.arena, &parsed.top_decls, &interner, &prelude);
    let typed = check_unit(
        &parsed.arena,
        &parsed.top_decls,
        &resolved,
        &mut interner,
        Some(src),
    );
    assert_eq!(
        typed.diags.error_count(),
        0,
        "unexpected type errors in:\n{src}\ndiags: {:?}",
        typed.diags.as_slice()
    );
    let elab = elaborate_unit_checked(
        &parsed.arena,
        &parsed.top_decls,
        &resolved,
        &typed,
        &interner,
    )?;
    Ok(elab)
}

#[test]
fn kernel_call_args_reach_verify_and_overload_val_cover_reordering_roots_and_must_consume()
-> TestRes {
    // 1. `elab/kernel_call_args.rs`:
    //    - Named out-of-order call with defaulting & bubbling explicit arg (lines 214, 241-264)
    //    - Dependent default parameter (`b: int = a + 1`) with bubbling `a` -> hits `split_kernel_phase_bubbles`!
    //    - Indirect call with reordered named args (lines 306-374)!
    let call_args_src = r#"
sub_named(a: int, b: int = 10, c: int = 20) -> int = a - b + c;
dep_def(a: int, b: int = a + 1) -> int = a + b;
apply_named(f: (a: int, b: int) -> int, x: int) -> int = f(b: x div 1, a: 100) else _ -> 0;

main(d: int) -> int {
    r1 = sub_named(c: 5, a: 30 div d) else _ -> 0;
    r2 = sub_named(b: 4 div d, a: 50) else _ -> 0;
    r_dep = dep_def(10 div d) else _ -> 0;
    lam = (a: int, b: int) -> a - b;
    r3 = apply_named(lam, 7);
    r1 + r2 + r_dep + r3
}
"#;
    let _ = check_and_elab(call_args_src)?;

    // 2. `elab/reach.rs`:
    //    - Top-level indexed def + explicit `ElabReachRoots::Explicit` + no-entry exported unit
    //    - Default parameter expressions on 3rd+ param + Field callee
    let reach_src = r#"
helper(a: int, b: int = 1, c: int = 2) -> int = a + b + c;
tbl[i in 0..<4] = i * 2 with tbl[-1] = 0;
dead_fn() -> int = 999;
"#;
    {
        let mut interner = Interner::new();
        let parsed = parse_module(FileId(0), reach_src, &mut interner);
        assert!(parsed.errors.is_empty(), "{:?}", parsed.errors);
        let prelude = standard_prelude_with_collections(&mut interner);
        let resolved = resolve_unit(&parsed.arena, &parsed.top_decls, &interner, &prelude);
        let typed = check_unit(
            &parsed.arena,
            &parsed.top_decls,
            &resolved,
            &mut interner,
            Some(reach_src),
        );
        assert_eq!(typed.diags.error_count(), 0, "{:?}", typed.diags.as_slice());
        // `EntryAndExported` AND `EntryAndExplicitExports` with NO `main` -> exported defs path (lines 313-316)!
        let _e1 = elaborate_unit_checked_with_roots(
            &parsed.arena,
            &parsed.top_decls,
            &resolved,
            &typed,
            &[],
            &ElabReachRoots::EntryAndExported,
            &interner,
        )?;
        let _e1b = elaborate_unit_checked_with_roots(
            &parsed.arena,
            &parsed.top_decls,
            &resolved,
            &typed,
            &[],
            &ElabReachRoots::EntryAndExplicitExports,
            &interner,
        )?;
        // `Explicit` roots path (line 318)!
        let exp_defs: Vec<_> = parsed
            .top_decls
            .iter()
            .filter_map(|&d| resolved.decl_def(d))
            .take(1)
            .collect();
        let _e2 = elaborate_unit_checked_with_roots(
            &parsed.arena,
            &parsed.top_decls,
            &resolved,
            &typed,
            &[],
            &ElabReachRoots::Explicit(exp_defs),
            &interner,
        )?;
        // `EntryAndExplicitExports` WITH `main()` (lines 309-311) AND on an empty module (line 314)!
        for extra_src in ["main() -> int = 1;", ""] {
            let mut ei = Interner::new();
            let ep = parse_module(FileId(0), extra_src, &mut ei);
            let epre = standard_prelude_with_collections(&mut ei);
            let er = resolve_unit(&ep.arena, &ep.top_decls, &ei, &epre);
            let et = check_unit(&ep.arena, &ep.top_decls, &er, &mut ei, Some(extra_src));
            let _ = elaborate_unit_checked_with_roots(
                &ep.arena,
                &ep.top_decls,
                &er,
                &et,
                &[],
                &ElabReachRoots::EntryAndExplicitExports,
                &ei,
            )?;
        }
    }

    // 3. `elab/verify.rs` + `elab/lower_ports.rs` + `cone_walk.rs`: trigger ALL `ConsumeViolationKind` formatting arms
    //    using real `storeBegin` (`seeds_store_txn: true`) + custom `MustConsumeDecl` specs!
    //    AND put `logWrite` + `local arr[i in 0..<4] = i with arr[-1] = 0;` inside a `loop` so
    //    `port_prelude_domain` (`lower_ports.rs:117`) AND `cone_walk.rs:144-149` run!
    let port_loop_src = r#"
main() -> int | #ioError | #invalid | #contractMismatch | #timeout {
    arr[i in 0..<4] = i with arr[-1] = 0;
    lp = loop i {
        initial .acc = 0;
        while i < 2;
        _w = logWrite("hi");
        acc' = acc + 1;
    };
    lp.acc + arr.len()
}
"#;
    let _ = check_and_elab(port_loop_src);

    let mc_cases: [(&str, Vec<&str>, Option<&str>); 8] = [
        // EmptyConsumerSet
        (
            "main() -> int | #notFound | #contractMismatch | #timeout | #collision | #overflow { s = storeNew() else _ -> 0; tx = storeBegin(s); _c = storeCommit(s, tx); 1 }",
            vec![],
            None,
        ),
        // UnconsumedAtExit (uses builtin StoreTxn mustConsume when extra_must_consume is empty!)
        (
            "main() -> int | #notFound | #contractMismatch | #timeout | #collision | #overflow { s = storeNew() else _ -> 0; _tx = storeBegin(s); 1 }",
            vec!["storeCommit", "storeRollback"],
            Some("storeRollback"),
        ),
        // DoubleConsumed
        (
            "main() -> int | #notFound | #contractMismatch | #timeout | #collision | #overflow { s = storeNew() else _ -> 0; tx = storeBegin(s); _c1 = storeCommit(s, tx); _c2 = storeCommit(s, tx); 1 }",
            vec!["storeCommit", "storeRollback"],
            Some("storeRollback"),
        ),
        // UnauthorizedConsumer (is_on_abort: true)
        (
            "main() -> int | #notFound | #contractMismatch | #timeout | #collision | #overflow { s = storeNew() else _ -> 0; tx = storeBegin(s); _r = storeRollback(s, tx); 1 }",
            vec!["storeCommit"],
            Some("storeRollback"),
        ),
        // UnauthorizedConsumer (is_on_abort: false)
        (
            "use_tx(x: Any) -> int = 1; main() -> int | #notFound | #contractMismatch | #timeout | #collision | #overflow { s = storeNew() else _ -> 0; tx = storeBegin(s); use_tx(tx) }",
            vec!["storeCommit"],
            None,
        ),
        // CapturedByLambda (consume `tx` afterward so ONLY `CapturedByLambda` fires, not `UnconsumedAtExit`!)
        (
            "main() -> int | #notFound | #contractMismatch | #timeout | #collision | #overflow { s = storeNew() else _ -> 0; tx = storeBegin(s); f = (x: int) -> { _t = tx; x }; r = f(1); _c = storeCommit(s, tx); r }",
            vec!["storeCommit", "storeRollback"],
            Some("storeRollback"),
        ),
        // BranchConsumptionMismatch (consume `tx` afterward so `Gamma`'s mismatch fires BEFORE any exit check!)
        (
            "main(flag: bool) -> int | #notFound | #contractMismatch | #timeout | #collision | #overflow { s = storeNew() else _ -> 0; tx = storeBegin(s); r = if flag { _c = storeCommit(s, tx); 1 } else { 0 }; _c2 = storeCommit(s, tx); r }",
            vec!["storeCommit", "storeRollback"],
            Some("storeRollback"),
        ),
        // PackedIntoPrimitive (consume `tx` afterward so ONLY `PackedIntoPrimitive` fires!)
        (
            "main() -> int | #notFound | #contractMismatch | #timeout | #collision | #overflow { s = storeNew() else _ -> 0; tx = storeBegin(s); p = (tx, 1); _c = storeCommit(s, tx); p[1] }",
            vec!["storeCommit", "storeRollback"],
            Some("storeRollback"),
        ),
    ];
    for (idx, (src, consumers, on_abort)) in mc_cases.iter().enumerate() {
        let mut interner = Interner::new();
        let parsed = parse_module(FileId(0), src, &mut interner);
        assert!(parsed.errors.is_empty(), "{:?}", parsed.errors);
        let prelude = standard_prelude_with_collections(&mut interner);
        let resolved = resolve_unit(&parsed.arena, &parsed.top_decls, &interner, &prelude);
        let typed = check_unit(
            &parsed.arena,
            &parsed.top_decls,
            &resolved,
            &mut interner,
            Some(src),
        );
        assert_eq!(
            typed.diags.error_count(),
            0,
            "mc_cases[{idx}] type error:\n{src}\n{:?}",
            typed.diags.as_slice()
        );
        if idx == 1 {
            // Trigger `append_builtin_store_txn_must_consume` with empty extra_must_consume!
            let _ = elaborate_unit_checked(
                &parsed.arena,
                &parsed.top_decls,
                &resolved,
                &typed,
                &interner,
            );
        } else {
            let tag = interner.intern("StoreTxn");
            let cons: Vec<_> = consumers.iter().map(|c| interner.intern(c)).collect();
            let abort = on_abort.map(|a| interner.intern(a));
            let decl = MustConsumeDecl {
                resource_tag: tag,
                consumers: cons,
                else_msg: "close StoreTxn".to_owned(),
                on_abort: abort,
                decl_span: Span::synthetic(),
            };
            let res = elaborate_unit_checked_with_roots(
                &parsed.arena,
                &parsed.top_decls,
                &resolved,
                &typed,
                &[decl],
                &ElabReachRoots::EntryAndExported,
                &interner,
            );
            if idx == 5 {
                let msg = format!("{res:?}");
                assert!(msg.contains("closure"), "mc_cases[5] got: {msg}");
            } else if idx == 6 {
                let msg = format!("{res:?}");
                assert!(msg.contains("branches disagree"), "mc_cases[6] got: {msg}");
            } else if idx == 7 {
                let msg = format!("{res:?}");
                assert!(msg.contains("primitive"), "mc_cases[7] got: {msg}");
            }
        }
    }
    // Also hit LeakedInLoop (tx carried into loop as `initial cur = tx; cur' = 0` -> `in_spec != back_spec`!),
    // plus `StoreTxn` interned before elab!
    let mc_loop_src = "main() -> int | #notFound | #contractMismatch | #timeout | #collision | #overflow { s = storeNew() else _ -> 0; tx = storeBegin(s); _lp = loop i { initial .acc = 0; while i < 2; _c = storeCommit(s, tx); acc' = acc + 1; }; _c2 = storeCommit(s, tx); 1 }";
    {
        let mut interner = Interner::new();
        let _ = interner.intern("StoreTxn");
        let parsed = parse_module(FileId(0), mc_loop_src, &mut interner);
        assert!(parsed.errors.is_empty(), "{:?}", parsed.errors);
        let prelude = standard_prelude_with_collections(&mut interner);
        let resolved = resolve_unit(&parsed.arena, &parsed.top_decls, &interner, &prelude);
        let typed = check_unit(
            &parsed.arena,
            &parsed.top_decls,
            &resolved,
            &mut interner,
            Some(mc_loop_src),
        );
        assert_eq!(
            typed.diags.error_count(),
            0,
            "mc_loop type error: {:?}",
            typed.diags.as_slice()
        );
        let res = elaborate_unit_checked(
            &parsed.arena,
            &parsed.top_decls,
            &resolved,
            &typed,
            &interner,
        );
        let msg = format!("{res:?}");
        assert!(
            msg.contains("leaked in loop"),
            "mc_loop expected LeakedInLoop, got: {msg}"
        );
    }
    // Hit `elab/verify.rs:135` (`interner.get("StoreTxn") == None` using a fresh empty `Interner`!)
    {
        let min_src = "main() = true;";
        let mut interner = Interner::new();
        let parsed = parse_module(FileId(0), min_src, &mut interner);
        let empty_prelude = zed_resolve::PreludeConfig::default();
        let resolved = resolve_unit(&parsed.arena, &parsed.top_decls, &interner, &empty_prelude);
        let typed = check_unit(
            &parsed.arena,
            &parsed.top_decls,
            &resolved,
            &mut interner,
            Some(min_src),
        );
        assert_eq!(typed.diags.error_count(), 0);
        let fresh_interner = Interner::new();
        let _ = elaborate_unit_checked(
            &parsed.arena,
            &parsed.top_decls,
            &resolved,
            &typed,
            &fresh_interner,
        )?;
    }

    // 4. `elab/lower_overload_val.rs`:
    //    - Clean call-arg punning (`apply_f(f:)`) + record-field punning (`({ f: })`) WITH empty `selected_puns`
    //      via `TypeEnv` clone -> hits `resolve_pun_fallback` lines 72, 74, 79, 84!
    //    - Overloaded fn without defaults coerced to `(int) -> int`, prelude `abs` coerced to `(int) -> int`,
    //      and chained trailing defaults (`b = a + 1, c = b + 1`) -> hits lines 158, 212, 258, 261!
    let ov_pun_src = r#"
f(x: int) -> int = x + 1;
ov_plain(x: int) -> int = x + 2;
ov_plain(x: Utf8String) -> Utf8String = x;
ov_chain(a: int, b: int = a + 1, c: int = b + 1) -> int = c;
ov_chain(a: Utf8String) -> int = a.len();
apply_f(f: int -> int) -> int = f(1);
take_x(x: int) -> int = x * 2;
mk_rec() -> { f: int -> int } = ({ f: });
main() -> int {
    x = 5;
    r = mk_rec();
    g = r.f;
    rx = ({ x: });
    g_plain: int -> int = ov_plain;
    g_chain: int -> int = ov_chain;
    g_abs: int -> int = abs;
    apply_f(f:) + g(2) + take_x(x:) + rx.x + g_plain(3) + g_chain(4) + g_abs(-5)
}
"#;
    {
        let mut interner = Interner::new();
        let parsed = parse_module(FileId(0), ov_pun_src, &mut interner);
        assert!(parsed.errors.is_empty(), "{:?}", parsed.errors);
        let prelude = standard_prelude_with_collections(&mut interner);
        let resolved = resolve_unit(&parsed.arena, &parsed.top_decls, &interner, &prelude);
        let typed = check_unit(
            &parsed.arena,
            &parsed.top_decls,
            &resolved,
            &mut interner,
            Some(ov_pun_src),
        );
        assert_eq!(typed.diags.error_count(), 0, "{:?}", typed.diags.as_slice());
        let _ = elaborate_unit_checked(
            &parsed.arena,
            &parsed.top_decls,
            &resolved,
            &typed,
            &interner,
        )?;
        // Also elaborate a copy with empty `selected_puns` to exercise `resolve_pun_fallback` (L72, L74, L79, L84)!
        let mut env = zed_check::env::TypeEnv::new(&resolved, &mut interner);
        env.arena = typed.arena.clone();
        env.def_types = typed.def_types.clone();
        env.expr_types = typed.expr_types.clone();
        env.selected_calls = typed.selected_calls.clone();
        env.struct_defs = typed.structs.clone();
        let stripped = env.into_typed_unit();
        let _ = elaborate_unit_checked(
            &parsed.arena,
            &parsed.top_decls,
            &resolved,
            &stripped,
            &interner,
        );
    }
    //    - Trailing default containing an unsupported dynamic `is [int; 3]` -> hits error propagation
    //      in `lower_overload_val.rs:62,174,214,235,275,318` (both ZIR and kernel paths)!
    {
        let err_def_src = r#"
type RecDef = () | (int, RecDef);
f_err(x: Any, b: bool = (x is RecDef)) -> int = 1;
f_err(a: int, b: int) -> int = a + b;
apply_err(f_err: Any -> int) -> int = f_err(1);
main(x: Any) -> int {
    g: Any -> int = f_err;
    apply_err(f_err:) + g(x)
}
"#;
        let mut interner = Interner::new();
        let parsed = parse_module(FileId(0), err_def_src, &mut interner);
        assert!(parsed.errors.is_empty(), "{:?}", parsed.errors);
        let prelude = standard_prelude_with_collections(&mut interner);
        let resolved = resolve_unit(&parsed.arena, &parsed.top_decls, &interner, &prelude);
        let typed = check_unit(
            &parsed.arena,
            &parsed.top_decls,
            &resolved,
            &mut interner,
            Some(err_def_src),
        );
        assert_eq!(typed.diags.error_count(), 0, "{:?}", typed.diags.as_slice());
        assert!(
            elaborate_unit_checked(
                &parsed.arena,
                &parsed.top_decls,
                &resolved,
                &typed,
                &interner
            )
            .is_err()
        );
        assert!(
            zed_check::elab::lower_unit_to_kernel(
                &parsed.arena,
                &parsed.top_decls,
                &resolved,
                &typed,
                &interner
            )
            .is_err()
        );
    }

    //    - Multi-arm overload value escaping via local binding -> hits `Err(UnsupportedExpr { kind: "multi-arm overload value" })`!
    let ov_multi_src = r#"
ov(x: int) -> int = x + 1;
ov(x: Utf8String) -> Utf8String = x;
main() -> int {
    ov_ref = ov;
    ov_ref(1)
}
"#;
    {
        let mut interner = Interner::new();
        let parsed = parse_module(FileId(0), ov_multi_src, &mut interner);
        if parsed.errors.is_empty() {
            let prelude = standard_prelude_with_collections(&mut interner);
            let resolved = resolve_unit(&parsed.arena, &parsed.top_decls, &interner, &prelude);
            let typed = check_unit(
                &parsed.arena,
                &parsed.top_decls,
                &resolved,
                &mut interner,
                Some(ov_multi_src),
            );
            if typed.diags.error_count() == 0 {
                let _ = elaborate_unit_checked(
                    &parsed.arena,
                    &parsed.top_decls,
                    &resolved,
                    &typed,
                    &interner,
                );
            }
        }
    }
    Ok(())
}

#[test]
fn wto_atom_fields_keypath_gen_bounds_ops_calls_and_cone_walk_cover_remaining_edges() -> TestRes {
    // 1. `rec/wto.rs` & `rec/wto_bridge.rs`:
    //    - Unannotated mutual & self recursive functions + mixed annotated/unannotated 3-node SCC (`u1` <-> `a1` <-> `u2`)!
    let wto_src = r#"
grow(n: int) = if n <= 0 { 0 } else { grow(n - 1) + 1 };
ping(n: int) = if n <= 0 { 0 } else { pong(n - 1) + 1 };
pong(n: int) = if n <= 0 { 1 } else { ping(n - 1) + 2 };
u1(n: int) = if n <= 0 { 0 } else { if n == 1 { 1 } else { a1(n - 1) + 1 } };
a1(n: int) -> int = if n <= 0 { 0 } else { u2(n - 1) + 1 };
u2(n: int) = if n <= 0 { 1 } else { u1(n - 1) + 2 };
f_ann(n: int) -> int = if n <= 0 { 0 } else { g_unann(n - 1) + 1 };
g_unann(n: int) = if n <= 0 { 1 } else { f_ann(n - 1) + 2 };
wide_u(n: int) = if n <= 0 { 0 } else { if n == 1 { 1 } else { if n == 2 { 2 } else { wide_u(n - 1) + 3 } } };
a_head(n: int) -> int = if n <= 0 { 0 } else { u_tail(n - 1) + 1 };
u_tail(n: int) = if n <= 0 { 0 } else { if n == 1 { 1 } else { if n == 2 { 2 } else { if n == 3 { 3 } else { a_head(n - 1) + u_tail(n - 1) + 1 } } } };
c_a = 1;
c_b = c_a + 2;
main() -> int = grow(5) + ping(4) + u1(4) + f_ann(3) + wide_u(6) + a_head(5) + c_b;
"#;
    let _ = check_and_elab(wto_src)?;

    // Direct `zed_check::rec::infer_recursive_fn_scc_wto` probes for all-annotated SCC (`wto.rs:113-114`)
    // and `Decl::Bind` SCC (`wto.rs:159,205-207,214`) + bare `Stmt::IndexedDef` inside closure (`cone_walk.rs:144-149`)!
    {
        let ann_scc_src = "fa(n: int) -> int = if n <= 0 { 0 } else { fa(n - 1) };";
        let mut interner = Interner::new();
        let parsed = parse_module(FileId(0), ann_scc_src, &mut interner);
        let prelude = standard_prelude_with_collections(&mut interner);
        let resolved = resolve_unit(&parsed.arena, &parsed.top_decls, &interner, &prelude);
        let mut env = zed_check::env::TypeEnv::new(&resolved, &mut interner);
        let inputs = zed_check::CheckInputs {
            ast: &parsed.arena,
            resolved: &resolved,
            interner: &interner,
            source: Some(ann_scc_src),
        };
        let g = zed_ds::DiGraph::from_edges(1, &[(zed_ds::NodeId(0), zed_ds::NodeId(0))]);
        let wto = zed_ds::bourdoncle_wto_all(&g);
        zed_check::rec::infer_recursive_fn_scc_wto(&mut env, &inputs, &parsed.top_decls, &g, &wto);
    }
    {
        let bind_scc_src = "bx = 1 + by; by = 2;";
        let mut interner = Interner::new();
        let parsed = parse_module(FileId(0), bind_scc_src, &mut interner);
        let prelude = standard_prelude_with_collections(&mut interner);
        let resolved = resolve_unit(&parsed.arena, &parsed.top_decls, &interner, &prelude);
        let mut env = zed_check::env::TypeEnv::new(&resolved, &mut interner);
        let inputs = zed_check::CheckInputs {
            ast: &parsed.arena,
            resolved: &resolved,
            interner: &interner,
            source: Some(bind_scc_src),
        };
        let g = zed_ds::DiGraph::from_edges(
            2,
            &[
                (zed_ds::NodeId(0), zed_ds::NodeId(1)),
                (zed_ds::NodeId(1), zed_ds::NodeId(0)),
            ],
        );
        let wto = zed_ds::bourdoncle_wto_all(&g);
        zed_check::rec::infer_recursive_fn_scc_wto(&mut env, &inputs, &parsed.top_decls, &g, &wto);
        // Also pass a graph larger than `scc_decls` -> hits `wto_bridge.rs:153-156` (`ctx.members.get(idx) == None`)!
        let g2 = zed_ds::DiGraph::from_edges(
            2,
            &[
                (zed_ds::NodeId(0), zed_ds::NodeId(1)),
                (zed_ds::NodeId(1), zed_ds::NodeId(0)),
            ],
        );
        let wto2 = zed_ds::bourdoncle_wto_all(&g2);
        zed_check::rec::infer_recursive_fn_scc_wto(
            &mut env,
            &inputs,
            &parsed.top_decls[..1],
            &g2,
            &wto2,
        );
    }
    {
        // Bare `Stmt::IndexedDef` (without `local`!) walked directly via `find_pending_barriers`
        // -> hits `cone_walk.rs:24,144-149`!
        let cone_idx_src = r#"
main() -> int {
    k = 3;
    arr[i in 0..<4] = i + k with arr[-1] = 0;
    arr.len()
}
"#;
        let mut interner = Interner::new();
        let parsed = parse_module(FileId(0), cone_idx_src, &mut interner);
        assert!(parsed.errors.is_empty(), "{:?}", parsed.errors);
        let prelude = standard_prelude_with_collections(&mut interner);
        let resolved = resolve_unit(&parsed.arena, &parsed.top_decls, &interner, &prelude);
        let inputs = zed_check::CheckInputs {
            ast: &parsed.arena,
            resolved: &resolved,
            interner: &interner,
            source: Some(cone_idx_src),
        };
        let mut bar = zed_check::cone::PendingPeBarrier::new();
        bar.block_def(zed_resolve::DefId(99_999));
        for i in 0..parsed.arena.expr_count() {
            let _ = zed_check::cone::find_pending_barriers(
                &inputs,
                &bar,
                zed_syntax::ast::ExprId(i as u32),
            );
        }
        let _ =
            zed_check::cone::find_pending_barriers(&inputs, &bar, zed_syntax::ast::ExprId(999_999));
    }

    // 2. `keypath_check.rs`:
    //    `discardTopDown` + `::origin` & `::keypath` across field (`r.sub`), call (`id_m(m)`),
    //    remap (`m as ...`), and general expr (`if flag { m } else { m }`) -> hits lines 432-489!
    let kp_src = r#"
id_m(m: Map(int, int)) -> Map(int, int) = m;
main(r: { sub: Map(int, int) }, flag: bool) -> int {
    m = { 1 -> 10, 2 -> 20 };
    d1 = discardTopDown(r.sub, (_k, v) -> v > 5);
    d2 = discardTopDown(id_m(m), (_k, v) -> v > 5);
    d3 = discardTopDown((m as k -> v into k -> v), (_k, v) -> v > 5);
    d4 = discardTopDown([m][0], (_k, v) -> v > 5);
    o1 = (r.sub)::origin;
    o2 = id_m(m)::origin;
    o3 = (m as k -> v into k -> v)::origin;
    o4 = (if flag { m } else { m })::origin;
    kp_s = (r.sub[1] else _ -> 0)::keypath;
    d1.len() + d2.len() + d3.len() + d4.len() + o1.show.len() + o2.show.len() + o3.show.len() + o4.show.len() + kp_s.len()
}
"#;
    let _ = check_and_elab(kp_src)?;

    // 3. `atom_fields.rs`:
    //    Multi-layout labeled atom payload `#pt(x: int)` | `#pt(x: int, y: int)` | `#pt(int)` matched on union & `Any`!
    let atom_src = r#"
type Pt = #pt(x: int) | #pt(x: int, y: int);
type Pt3 = #pt(x: int) | #pt(x: int, y: int) | #pt(int);
test_atoms(x: Any, p: Pt, p3: Pt3, a: #pair(int, int) | #one(int) | #none) -> int {
    r0 = match p {
        #pt(x: vx) -> vx,
        _ -> 0
    };
    r0c = match p3 {
        #pt(x: vx) -> vx,
        _ -> 0
    };
    r0b = match x {
        #pt(x: vx, y: vy) -> vx + vy,
        #pt(x: vx) -> vx,
        #pt(x: v1, x: v2) -> v1 + v2,
        #pair(q1, q2) -> q1 + q2,
        #one(v) -> v,
        #none -> 0,
        _ -> 1
    };
    r2 = match a {
        #pair(q1, q2) -> q1 + q2,
        #pair(only_one) -> 0,
        #one(v) -> v,
        #none -> 0,
        _ -> 2
    };
    r0 + r0c + r0b + r2
}
main() -> int = test_atoms(#none, #pt(x: 1), #pt(x: 1), #none);
"#;
    let _ = check_src(atom_src)?;

    // 4. `gen/facet_check.rs`, `gen/indexed_bounds.rs`, `cone_walk.rs`, `ops.rs`, `calls.rs`:
    let gen_ops_src = r#"
pure_f(x: int) -> int = x + 1;
ufcs_add(a: int, b: int) -> int = a + b;
ufcs_apply(a: int, f: int -> int, extra: int = 0) -> int = f(a) + extra;
idx_sym(n: int where n >= 2 && n <= 10) -> [int] {
    arr[i in 0..<n] = i + 1 with arr[-1] = 0;
    arr
}
idx_split(k: int where k >= 1 && k <= 4, n: int where n >= k && n <= 8) -> [int] {
    a[i in 0..<k] = i;
    a[i in k..<n] = a[i - 1] + 1;
    a
}
idx_rev(n: int where n >= 2 && n <= 6) -> [int] {
    r[i in 0..<n] = r[i + 1] + 1 with r[n] = 0;
    r
}
main(
    s: Utf8String,
    bl: bool | #e1,
    br: bool | #e2,
    d_arr: ([int] | bool) \ bool
) -> int {
    re = pure_f::readsExternal;
    we = pure_f::writesExternal;
    sl = s::len;
    u = 1.ufcs_add(2);
    ua = 3.ufcs_apply((z) -> z + 1);
    ua_named = 3.ufcs_apply(f: (z) -> z + 1);
    a1 = idx_sym(4);
    a2 = idx_split(2, 5);
    a3 = idx_rev(3);
    b1 = (bl && br) else _ -> false;
    b2 = (bl || br) else _ -> false;
    cat_d = d_arr ++ [1];
    _bad_red = 1 >< (+);
    _ = (re, we, b1, b2, cat_d, ua_named);
    sl + u + ua + a1.len() + a2.len() + a3.len()
}
"#;
    let _ = check_src(gen_ops_src)?;

    // Direct `zed_check::calls::expected_call_param_types` probe for `Resolution::Ufcs` (`calls.rs:466-468`)!
    {
        let ufcs_src = "ufcs_two(a: int, b: int) -> int = a + b; main() -> int = 1.ufcs_two(2);";
        let mut interner = Interner::new();
        let parsed = parse_module(FileId(0), ufcs_src, &mut interner);
        let prelude = standard_prelude_with_collections(&mut interner);
        let resolved = resolve_unit(&parsed.arena, &parsed.top_decls, &interner, &prelude);
        let typed = check_unit(
            &parsed.arena,
            &parsed.top_decls,
            &resolved,
            &mut interner,
            Some(ufcs_src),
        );
        let mut env = zed_check::env::TypeEnv::new(&resolved, &mut interner);
        if let Some(did) = resolved.decl_def(parsed.top_decls[0]) {
            let a_sym = interner.intern("a");
            let b_sym = interner.intern("b");
            let fn_sym = interner.intern("ufcs_two");
            let int_ty = env.arena.int_ty;
            env.fn_sigs.insert(
                did,
                zed_check::env::FnSig {
                    def_id: did,
                    name: fn_sym,
                    params: vec![
                        zed_check::env::ParamSig {
                            name: a_sym,
                            ty: int_ty,
                            has_default: false,
                            span: zed_span::Span::synthetic(),
                        },
                        zed_check::env::ParamSig {
                            name: b_sym,
                            ty: int_ty,
                            has_default: false,
                            span: zed_span::Span::synthetic(),
                        },
                    ],
                    ret_ty: int_ty,
                    is_method: false,
                    is_prelude: false,
                    span: zed_span::Span::synthetic(),
                    ret_span: None,
                },
            );
        }
        let _ = typed;
        for i in 0..parsed.arena.expr_count() {
            let eid = zed_syntax::ast::ExprId(i as u32);
            if matches!(
                resolved.expr_resolution(eid),
                Some(zed_resolve::Resolution::Ufcs { .. })
            ) {
                let got =
                    zed_check::calls::expected_call_param_types(&env, &resolved, eid, None, 1);
                assert!(got.is_some());
            }
        }
    }

    // Also cover `elab/lower_expr_pat_pred.rs:175` (non-integer float range pattern bound)!
    let float_range_pat_src = "main(x: f64) -> int = match x { (0.0..=1.0) -> 1, _ -> 0 };";
    {
        let mut interner = Interner::new();
        let parsed = parse_module(FileId(0), float_range_pat_src, &mut interner);
        if parsed.errors.is_empty() {
            let prelude = standard_prelude_with_collections(&mut interner);
            let resolved = resolve_unit(&parsed.arena, &parsed.top_decls, &interner, &prelude);
            let typed = check_unit(
                &parsed.arena,
                &parsed.top_decls,
                &resolved,
                &mut interner,
                Some(float_range_pat_src),
            );
            if typed.diags.error_count() == 0 {
                let _ = elaborate_unit_checked(
                    &parsed.arena,
                    &parsed.top_decls,
                    &resolved,
                    &typed,
                    &interner,
                );
            }
        }
    }

    // 5. `elab/kernel_bridge_flow.rs`, `elab/lower_expr_enter.rs`, `elab/kernel_bridge_ops.rs`,
    //    `elab/lower_expr_pat_pred.rs`, `elab/kernel_bridge_pat.rs`:
    //    - `emit` bare statement inside loop + `for` with post-statements
    //    - Match patterns: `is` dynamic pattern, `else` invalid pattern, range pattern with int bounds,
    //      `with` facet expr in ZIR & kernel lowering, `xs >< (+)` reduction with policy!
    let flow_pat_src = r#"
ret_early(flag: bool) -> int {
    a = if flag { 1 } else { 2 };
    a + 10;
    _after = a + 1;
}
main(xs: [int], v: int | bool | #err, n: int, flag: bool) -> int {
    red = xs >< (+);
    red_pol = @canonicalTree (xs >< (+));
    wf = (10 with units("m"));
    m1 = match v {
        (k is int) -> k,
        true -> 1,
        false -> 0,
        #err -> -1
    };
    m2 = match n {
        (0..=3) -> 1,
        (4..<10) -> 2,
        (10..) -> 3,
        _ -> 4
    };
    lp = loop i {
        initial .acc = 0;
        while i < 3;
        acc' = acc + i;
    };
    red_v = red else _ -> 0;
    red_pv = red_pol else _ -> 0;
    red_v + red_pv + wf + m1 + m2 + lp.acc + ret_early(flag)
}
"#;
    let _ = check_and_elab(flow_pat_src)?;
    Ok(())
}

#[test]
fn user_grammar_encode_bitfield_tagged_length_and_rec_fold_cov() -> TestRes {
    // 1. Binary grammar covering MSB + LSB bitfields, BytesLit, endian(#big|#little),
    //    length(n), tagged(tag, ...), all binary scalars, and wrapped struct!
    let bin_src = r#"
struct PayA grammar { a: u8 }
struct PayB grammar { b: u16 with endian(#big) }
struct AllScalars grammar {
  bytes(72, 73)
  le16: u16 with endian(#little)
  u32v: u32 with endian(#big)
  u64v: u64 with endian(#big)
  i8v: i8
  i16v: i16 with endian(#little)
  i32v: i32 with endian(#big)
  i64v: i64 with endian(#big)
  f32v: f32 with endian(#big)
  f64v: f64 with endian(#big)
  bv: bool
}
struct Frame grammar {
  hi: u8 with bits(4) with bitorder(#msb)
  lo: u8 with bits(4) with bitorder(#lsb)
  n: u8 with at(1)
  xs: u8* with length(n)
  tag: u8
  body: (PayA | PayB) with tagged(tag, 1, 2)
}
struct Wrap { frame: Frame }
main() -> int {
  f = Frame(hi: 3, lo: 5, n: 0, xs: [], tag: 1, body: PayA(a: 7));
  w = Wrap(frame: f);
  raw = w.frame.serializeBytes;
  s = AllScalars(le16: 1, u32v: 2, u64v: 3, i8v: -1, i16v: -2, i32v: -3, i64v: -4, f32v: 1.0, f64v: 2.0, bv: true);
  raw2 = s.serializeBytes;
  raw.len + raw2.len
}
"#;
    let _ = check_and_elab(bin_src)?;

    // 2. Text union grammar covering RuleKind::Union, all CharClass arms (alpha/digit/alnum/space/any),
    //    ScalarType::Int, and RepeatKind (One/ZeroOrMore/OneOrMore/Optional) + sep!
    let txt_src = r#"
type Word = Utf8String matching grammar { alpha digit alnum space any };
struct A grammar { "a" w: Word* sep "," ";" opt: Word? }
struct B grammar { "b" n: int ws: Word+ }
type U = A | B;
main() -> int {
  u = U.parseText("b 7 hi") else _ -> A(w: [], opt: #none);
  _ = u.serializeText;
  0
}
"#;
    let _ = check_and_elab(txt_src)?;

    // 3. Mutually recursive SCC fold-eligibility paths in `rec/types.rs` (`is_scc_member_fold_eligible`:
    //    Union, Tuple, Record, AtomPayload, Array, finite Morphism, non-finite Morphism, non-foldable)!
    let rec_src = r#"
type EvenList = #nil | #even(int, OddList);
type OddList = #odd({ v: int, pair: (int, EvenList), kids: [EvenList], m: Map(int[0..=2], EvenList) });
type BadA = #nil | #a(BadB);
type BadB = #b((int -> BadA));
type BadMapA = #nil | #a(BadMapB);
type BadMapB = #b(Map(int, BadMapA));
main(e: EvenList, o: OddList, ba: BadA, bb: BadB, ma: BadMapA, mb: BadMapB) -> int {
  _ = (e, o, ba, bb, ma, mb);
  0
}
"#;
    let mut interner = Interner::new();
    let parsed = parse_module(FileId(0), rec_src, &mut interner);
    assert!(
        parsed.errors.is_empty(),
        "rec_src parse errors: {:?}",
        parsed.errors
    );
    let prelude = standard_prelude_with_collections(&mut interner);
    let resolved = resolve_unit(&parsed.arena, &parsed.top_decls, &interner, &prelude);
    let _typed = check_unit(
        &parsed.arena,
        &parsed.top_decls,
        &resolved,
        &mut interner,
        Some(rec_src),
    );
    Ok(())
}
