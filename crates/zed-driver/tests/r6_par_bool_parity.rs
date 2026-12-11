//! End-to-end 4-way differential parity (`zed-kernel == Pre-PE JIT == Post-PE JIT == stripped AOT ELF < 1 MB`),
//! real multi-worker temporal cancellation (`live_objects() == 0`), `@cryptosafe`
//! branch-free `full_scan`, failure-atom bubbling, `ZirView` introspection, and
//! direct `zed-kernel` `Term::ParBool` tests for `R6-00b/par-bool-rt-lower`.

#![forbid(unsafe_code)]

use std::collections::BTreeMap;
use std::error::Error;
use std::time::{Duration, Instant};

use zed_check::introspect::{EvalStage, ZirNodeKindView, ZirView};
use zed_codegen::{JitConfig, JitModule, OptLevel, dump_module_clif};
use zed_driver::{
    CompileConfig, MAX_STANDALONE_AOT_BYTES, OracleConfig, compile_source, verify_differential,
};
use zed_hash::Digest;
use zed_intern::Interner;
use zed_kernel::{
    BuiltinAtoms, KernelError, MemoryPorts, ParBoolOp as KernelParBoolOp, PortOp, Term, TermArena,
    Value, analysis::has_eager_port_push, eval, free_vars, term_node_digest_with_interner,
};
use zed_rt::RtContext;
use zed_span::Span;
use zed_zir::{NodeKind, ParBoolOp, ShareMode};

type TestRes = Result<(), Box<dyn Error>>;

#[test]
fn r6_par_bool_nary_heap_captures_post_pe_and_4way_parity() -> TestRes {
    let src = r#"
check_prefix(s: Utf8String, expected: Utf8String) -> bool = (s ++ "!") == expected;

has_min_len(xs: [int], min_len: int) -> bool = xs.len() >= min_len;

eval_bundle(s: Utf8String, xs: [int], flag: bool) -> (bool, bool, bool, bool) = {
    a = check_prefix(s, "hello!") &&& has_min_len(xs, 3) &&& flag;
    b = check_prefix(s, "wrong!") &&& has_min_len(xs, 3) &&& true;
    c = check_prefix(s, "nope!") ||| has_min_len(xs, 99) ||| flag;
    d = (check_prefix(s, "hello!") &&& has_min_len(xs, 2)) ||| false;
    (a, b, c, d)
};

main() -> (bool, bool, bool, bool) = {
    s = "hello";
    xs = [1, 2, 3, 4];
    eval_bundle(s, xs, true)
};
"#;
    // 1. Verify flat N-ary `NodeKind::ParBool` survives BOTH Pre-PE and Post-PE ZIR + ZirView!
    let compiled = compile_source("par_bool_nary.zed", src, CompileConfig::default())?;
    assert!(!compiled.has_errors(), "errors: {:?}", compiled.diagnostics);
    let elab = compiled.elaborated().ok_or("missing elab")?;
    let pre_pb_nodes: Vec<_> = elab
        .module
        .nodes
        .iter_enumerated()
        .filter_map(|(nid, n)| match n.kind {
            NodeKind::ParBool {
                op,
                full_scan,
                branches,
            } => Some((
                nid,
                op,
                full_scan,
                elab.module.par_bool_branches(branches)?.len(),
            )),
            _ => None,
        })
        .collect();
    assert!(
        pre_pb_nodes
            .iter()
            .any(|&(_, op, fs, len)| op == ParBoolOp::And && !fs && len == 3),
        "expected flat 3-ary And ParBool in Pre-PE ZIR: {pre_pb_nodes:?}"
    );
    assert!(
        pre_pb_nodes
            .iter()
            .any(|&(_, op, fs, len)| op == ParBoolOp::Or && !fs && len == 3),
        "expected flat 3-ary Or ParBool in Pre-PE ZIR: {pre_pb_nodes:?}"
    );

    // ZirView compile-time introspection sees `ZirNodeKindView::ParBool`, deterministic address,
    // and reachable children across all ParBool branches; `mem_report_source` walks ParBool regions.
    let view = ZirView::build(&elab.module, &compiled.interner, Vec::new());
    let pb_nid = pre_pb_nodes[0].0;
    let pb_reg = elab
        .module
        .nodes
        .get(pb_nid)
        .ok_or("missing pb node")?
        .region;
    assert_eq!(view.kind(pb_nid), Some(ZirNodeKindView::ParBool));
    let reach = view.reachable(pb_reg);
    assert!(reach.contains(&pb_nid));
    let addr = view
        .address(pb_nid, EvalStage::CompileTime, Span::synthetic())
        .map_err(|d| format!("{d:?}"))?;
    assert_eq!(addr.len(), 64);
    let mem_rep = zed_driver::mem_report_source("par_bool_nary.zed", src)?;
    assert!(!mem_rep.functions.is_empty());

    // Post-PE residual ZIR preserves flat `NodeKind::ParBool`!
    let residual = compiled.residual().ok_or("missing residual")?;
    let post_pb_count = residual
        .residual_module
        .nodes
        .iter_enumerated()
        .filter(|(_, n)| matches!(n.kind, NodeKind::ParBool { .. }))
        .count();
    assert!(
        post_pb_count >= 1,
        "Post-PE residual ZIR must preserve NodeKind::ParBool"
    );

    // 2. Full 4-way differential parity (`zed-kernel == Pre-PE JIT == Post-PE JIT == AOT ELF`).
    let rep = verify_differential("r6_par_bool_nary", src, &OracleConfig::default())?;
    assert!(rep.aot_size_bytes < MAX_STANDALONE_AOT_BYTES);
    assert_eq!(
        rep.kernel_canonical,
        "tuple:(bool:true,bool:false,bool:true,bool:true)"
    );
    assert_eq!(rep.jit_pre_pe_canonical, rep.kernel_canonical);
    assert_eq!(rep.jit_post_pe_canonical, rep.kernel_canonical);
    assert_eq!(rep.aot_canonical, rep.kernel_canonical);
    Ok(())
}

#[test]
fn r6_par_bool_real_multi_worker_temporal_cancellation_zero_leaks() -> TestRes {
    // 1. Moderate loop count: verify 4-way differential parity including heap allocations in loops.
    let parity_src = r#"
spin_alloc(limit: int, tag: Utf8String) -> bool = {
    sim = loop t {
        while t < limit;
        initial .acc = 0;
        tmp = tag ++ "!";
        acc' = acc + tmp.len();
    };
    sim.acc > 0
};

fast_false(n: int) -> bool = n < 0;
fast_true(n: int) -> bool = n > 0;

main() -> (bool, bool, bool) = {
    a = spin_alloc(30, "work") &&& fast_false(5);
    b = fast_false(5) &&& spin_alloc(30, "work");
    c = spin_alloc(30, "work") ||| fast_true(5);
    (a, b, c)
};
"#;
    let rep = verify_differential(
        "r6_par_bool_spin_parity",
        parity_src,
        &OracleConfig::default(),
    )?;
    assert!(rep.aot_size_bytes < MAX_STANDALONE_AOT_BYTES);
    assert_eq!(
        rep.kernel_canonical,
        "tuple:(bool:false,bool:false,bool:true)"
    );
    assert_eq!(rep.aot_canonical, rep.kernel_canonical);

    // 2. Real multi-worker temporal cancellation: lane 0 spins for 25,000,000 iterations
    //    allocating & dropping transient heap strings while lane 1 returns `false` immediately!
    //    Must cancel promptly (< 2s) and leave `ctx.heap.live_objects() == 0`!
    let cancel_src = r#"
heavy_spin(limit: int, prefix: Utf8String) -> bool = {
    sim = loop t {
        while t < limit;
        initial .acc = 0;
        s = prefix ++ "-iter";
        acc' = acc + s.len();
    };
    sim.acc >= 0
};

fast_decide(x: int) -> bool = x < 0;

main() -> bool = heavy_spin(25_000_000, "cancel-me") &&& fast_decide(10);
"#;
    let compiled = compile_source("par_bool_cancel.zed", cancel_src, CompileConfig::default())?;
    assert!(!compiled.has_errors(), "errors: {:?}", compiled.diagnostics);
    let elab = compiled.elaborated().ok_or("missing elab")?;
    let jit = JitModule::compile(
        &elab.module,
        &elab.rc_plan,
        JitConfig {
            opt_level: OptLevel::Speed,
            atoms: compiled.atoms,
            ..JitConfig::default()
        },
    )?;
    // Verify SharePlan promoted captured heap string `"cancel-me"` to atomic RC!
    assert!(
        jit.share_plan()
            .value_modes
            .iter()
            .any(|(_, &m)| m == ShareMode::MaybeShared),
        "captured heap string crossing parallel ParBool must be promoted to MaybeShared"
    );
    let main_fid = elab.module.entry.ok_or("missing entry")?;
    let mut ctx = RtContext::new(256);
    let started = Instant::now();
    let val = jit.call_func_owned(main_fid, &mut ctx, &[])?;
    let elapsed = started.elapsed();
    assert_eq!(val.as_bool(), Some(false));
    assert!(
        elapsed < Duration::from_secs(2),
        "expected prompt multi-worker temporal cancellation, took {elapsed:?}"
    );
    assert_eq!(
        ctx.heap.live_objects(),
        0,
        "cancelled parallel lane must leak zero heap objects"
    );

    // 3. Inline `loop` directly inside a `&&&` branch (direct cancel_ptr load inside thunk)
    //    plus non-tail recursive helper inside `&&&` cancelling via `zed_rt_stack_enter`.
    let inline_loop_src = r#"
main() -> bool = {
    inline_ok = (
        loop t {
            while t < 40;
            initial .acc = 0;
            acc' = acc + 1;
        }.acc > 0
    ) &&& (1 < 2);
    inline_ok
};
"#;
    let rep_inline = verify_differential(
        "r6_par_bool_inline_loop",
        inline_loop_src,
        &OracleConfig::default(),
    )?;
    assert_eq!(rep_inline.kernel_canonical, "bool:true");
    assert_eq!(rep_inline.aot_canonical, "bool:true");

    let rec_src = r#"
deep_rec(n: int, s: Utf8String) -> bool = if n <= 0 {
    s.len() > 0
} else {
    sub = deep_rec(n - 1, s ++ "x");
    sub && (s.len() > 0)
};

main() -> bool = deep_rec(20, "a") &&& false;
"#;
    let rep_rec = verify_differential("r6_par_bool_rec_cancel", rec_src, &OracleConfig::default())?;
    assert!(rep_rec.aot_size_bytes < MAX_STANDALONE_AOT_BYTES);
    assert_eq!(rep_rec.kernel_canonical, "bool:false");
    assert_eq!(rep_rec.aot_canonical, rep_rec.kernel_canonical);
    Ok(())
}

#[test]
fn r6_par_bool_cryptosafe_full_scan_and_failure_atom_bubbling_4way_parity() -> TestRes {
    // 1. `@cryptosafe` full_scan == true: branch-free inline lowering + ShareMode::Local + 4-way parity.
    let crypto_src = r#"
@cryptosafe
check_secrets(
    a: bool with taint(#secret),
    b: bool with taint(#secret),
    c: bool with taint(#secret),
) -> (bool, bool) = {
    both = a &&& b &&& c;
    either = a ||| b ||| c;
    (both, either)
};

main() -> ((bool, bool), (bool, bool)) = (
    check_secrets(true, false, true),
    check_secrets(false, false, true),
);
"#;
    let compiled = compile_source("par_bool_crypto.zed", crypto_src, CompileConfig::default())?;
    assert!(!compiled.has_errors(), "errors: {:?}", compiled.diagnostics);
    let elab = compiled.elaborated().ok_or("missing elab")?;
    let has_full_scan = elab.module.nodes.iter_enumerated().any(|(_, n)| {
        matches!(
            n.kind,
            NodeKind::ParBool {
                full_scan: true,
                ..
            }
        )
    });
    assert!(
        has_full_scan,
        "expected NodeKind::ParBool with full_scan == true"
    );

    let clif = dump_module_clif(
        &elab.module,
        &elab.rc_plan,
        compiled.atoms,
        OptLevel::Speed,
        true,
    )?;
    assert!(
        !clif.contains("= u0:55 "),
        "@cryptosafe full_scan ParBool must lower inline without calling zed_rt_par_bool_run (u0:55):\n{clif}"
    );
    let rep_crypto =
        verify_differential("r6_par_bool_crypto", crypto_src, &OracleConfig::default())?;
    assert!(rep_crypto.aot_size_bytes < MAX_STANDALONE_AOT_BYTES);
    assert_eq!(
        rep_crypto.kernel_canonical,
        "tuple:(tuple:(bool:false,bool:true),tuple:(bool:false,bool:true))"
    );
    assert_eq!(rep_crypto.aot_canonical, rep_crypto.kernel_canonical);

    // 1b. `@cryptosafe` full_scan with failure-atom payload (`ValRepr::BoxedWord` path -> `zed_rt_par_bool_combine_full_scan`).
    let crypto_atom_src = r#"
@cryptosafe
secret_or_err(a: bool with taint(#secret), ok: bool) -> bool | #secretFail(Utf8String) =
    if ok { a } else { #secretFail("denied") };

@cryptosafe
check_secret_err(a: bool with taint(#secret), b: bool with taint(#secret), ok: bool) -> bool | #secretFail(Utf8String) =
    secret_or_err(a, ok) &&& b;

run_sec(a: bool, b: bool, ok: bool) -> Utf8String = {
    v = check_secret_err(a, b, ok) else #secretFail(msg) -> msg;
    match v {
        true -> "ok",
        false -> "no",
        s -> s,
    }
};

main() -> (Utf8String, Utf8String) = (run_sec(true, false, true), run_sec(true, true, false));
"#;
    let rep_crypto_atom = verify_differential(
        "r6_par_bool_crypto_atom",
        crypto_atom_src,
        &OracleConfig::default(),
    )?;
    assert_eq!(
        rep_crypto_atom.kernel_canonical,
        "tuple:(str:\"no\",str:\"denied\")"
    );
    assert_eq!(
        rep_crypto_atom.aot_canonical,
        rep_crypto_atom.kernel_canonical
    );

    // 1c. Direct ZIR `ParBool` with forwarded branch parameter inputs lowered through `JitModule::compile`.
    {
        use zed_zir::{
            ConstVal, EdgeFact, ModuleBuilder, ParamSpec, PrimOp, RegionKind, ZirType,
            plan_module_rc, validate_module,
        };
        let mut ti = Interner::new();
        let mut b = ModuleBuilder::new();
        let f_bool = EdgeFact::typed(ZirType::Bool);
        let (fid, body, ps) = b.begin_function(
            ti.intern("fwd_pb"),
            &[ParamSpec::named(ti.intern("x"), f_bool.clone())],
            true,
            Span::synthetic(),
        )?;
        b.set_entry(fid);
        let (b0, p0) = b.create_region(
            RegionKind::ParBoolBranch,
            &[ParamSpec::named(ti.intern("a"), f_bool.clone())],
        )?;
        b.set_region_results(b0, &[p0[0]])?;
        let (b1, p1) = b.create_region(
            RegionKind::ParBoolBranch,
            &[ParamSpec::named(ti.intern("b"), f_bool.clone())],
        )?;
        let f_unk = EdgeFact::unknown();
        let (tb, tps) = b.create_region(
            RegionKind::ThetaBody,
            &[ParamSpec::named(ti.intern("tv"), f_unk.clone())],
        )?;
        let (_, f_const) =
            b.emit_const(tb, ConstVal::Bool(false), f_unk.clone(), Span::synthetic())?;
        b.set_region_results(tb, &[f_const, tps[0]])?;
        let (_, th_outs) = b.emit_theta(b1, tb, &[p1[0]], &[f_unk], Span::synthetic())?;
        let (_, t) = b.emit_const(b1, ConstVal::Bool(true), f_bool.clone(), Span::synthetic())?;
        let (_, eq) = b.emit_prim(
            b1,
            PrimOp::Eq,
            &[th_outs[0], t],
            f_bool.clone(),
            Span::synthetic(),
        )?;
        b.set_region_results(b1, &[eq])?;
        let (_, out) = b.emit_par_bool(
            body,
            ParBoolOp::And,
            false,
            &[ps[0]],
            &[b0, b1],
            f_bool,
            Span::synthetic(),
        )?;
        b.emit_return(body, &[out], Span::synthetic())?;
        b.set_region_results(body, &[out])?;
        let m = b.finish();
        validate_module(&m)?;
        let rc = plan_module_rc(&m)?;
        let jit = JitModule::compile(&m, &rc, JitConfig::default())?;
        let mut ctx = RtContext::new(64);
        assert_eq!(
            jit.call_func_owned(fid, &mut ctx, &[&zed_rt::OwnedWord::bool(true)])?
                .as_bool(),
            Some(true)
        );
        assert_eq!(
            jit.call_func_owned(fid, &mut ctx, &[&zed_rt::OwnedWord::bool(false)])?
                .as_bool(),
            Some(false)
        );
        assert_eq!(ctx.heap.live_objects(), 0);
    }

    // 2. Failure-atom bubbling (bare + heap-allocated payloaded atom) across `&&&` and `|||`.
    let atom_src = r#"
may_fail(ok: bool, tag: Utf8String) -> bool | #badCheck(Utf8String) =
    if ok { true } else { #badCheck(tag ++ "-err") };

run_case(ok: bool, tag: Utf8String) -> Utf8String = {
    v = (may_fail(ok, tag) &&& true &&& true) else #badCheck(msg) -> msg;
    match v {
        true -> "ok",
        false -> "false",
        s -> s,
    }
};

main() -> (Utf8String, Utf8String) = (run_case(true, "a"), run_case(false, "b"));
"#;
    let rep_atom = verify_differential("r6_par_bool_atoms", atom_src, &OracleConfig::default())?;
    assert!(rep_atom.aot_size_bytes < MAX_STANDALONE_AOT_BYTES);
    assert_eq!(
        rep_atom.kernel_canonical,
        "tuple:(str:\"ok\",str:\"b-err\")"
    );
    assert_eq!(rep_atom.aot_canonical, rep_atom.kernel_canonical);
    Ok(())
}

#[test]
fn zed_kernel_term_par_bool_direct_semantics_analysis_and_hashing() -> TestRes {
    let mut interner = Interner::new();
    let atoms = BuiltinAtoms::from_interner(&mut interner);
    let x_sym = interner.intern("x");
    let err_sym = interner.intern("boom");
    let port_sym = interner.intern("out");

    let mut arena = TermArena::new();
    let t_true = arena.alloc(Term::Lit(Value::Bool(true)));
    let t_false = arena.alloc(Term::Lit(Value::Bool(false)));
    let t_err = arena.alloc(Term::Atom {
        name: err_sym,
        payload: Vec::new(),
    });
    let t_int = arena.alloc(Term::Lit(Value::Int(zed_num::Int::from(7i64))));
    let t_var = arena.alloc(Term::Var(x_sym));
    let t_push = arena.alloc(Term::Port(PortOp::Push {
        port: port_sym,
        key: None,
        value: t_true,
    }));

    // Empty operands return operator identity.
    let empty_and = arena.alloc(Term::ParBool {
        op: KernelParBoolOp::And,
        full_scan: false,
        operands: Vec::new(),
    });
    let empty_or = arena.alloc(Term::ParBool {
        op: KernelParBoolOp::Or,
        full_scan: false,
        operands: Vec::new(),
    });
    let mut env = BTreeMap::new();
    assert_eq!(eval(&arena, empty_and, &mut env, atoms)?, Value::Bool(true));
    assert_eq!(eval(&arena, empty_or, &mut env, atoms)?, Value::Bool(false));

    // Short-circuit vs full-scan failure-atom semantics.
    let sc_and = arena.alloc(Term::ParBool {
        op: KernelParBoolOp::And,
        full_scan: false,
        operands: vec![t_false, t_err],
    });
    assert_eq!(eval(&arena, sc_and, &mut env, atoms)?, Value::Bool(false));

    let fs_and = arena.alloc(Term::ParBool {
        op: KernelParBoolOp::And,
        full_scan: true,
        operands: vec![t_false, t_err],
    });
    assert_eq!(eval(&arena, fs_and, &mut env, atoms)?, Value::atom(err_sym));

    let sc_err = arena.alloc(Term::ParBool {
        op: KernelParBoolOp::Or,
        full_scan: false,
        operands: vec![t_err, t_true],
    });
    assert_eq!(eval(&arena, sc_err, &mut env, atoms)?, Value::atom(err_sym));

    let sc_or_win = arena.alloc(Term::ParBool {
        op: KernelParBoolOp::Or,
        full_scan: false,
        operands: vec![t_true, t_err],
    });
    assert_eq!(eval(&arena, sc_or_win, &mut env, atoms)?, Value::Bool(true));

    // Non-bool operand raises `InvalidCondition { context: "par_bool" }`.
    let bad_pb = arena.alloc(Term::ParBool {
        op: KernelParBoolOp::And,
        full_scan: false,
        operands: vec![t_int, t_true],
    });
    assert!(matches!(
        eval(&arena, bad_pb, &mut env, atoms),
        Err(KernelError::InvalidCondition {
            context: "par_bool"
        })
    ));

    // Free variables, eager port push, and distinct node digests.
    let with_var_and_push = arena.alloc(Term::ParBool {
        op: KernelParBoolOp::Or,
        full_scan: true,
        operands: vec![t_var, t_push],
    });
    assert!(free_vars(&arena, with_var_and_push, &[]).contains(&x_sym));
    let ports = MemoryPorts::new();
    assert!(has_eager_port_push(&arena, with_var_and_push, &ports));
    assert!(!has_eager_port_push(&arena, sc_and, &ports));

    let d1 = term_node_digest_with_interner(&arena, sc_and, Digest::ZERO, Some(&interner));
    let d2 = term_node_digest_with_interner(&arena, fs_and, Digest::ZERO, Some(&interner));
    let d3 = term_node_digest_with_interner(&arena, sc_or_win, Digest::ZERO, Some(&interner));
    assert_ne!(d1, d2);
    assert_ne!(d1, d3);
    Ok(())
}

#[test]
fn r6_par_bool_nested_cancel_propagates_promptly_zero_leaks() -> TestRes {
    let nested_cancel_src = r#"
heavy_spin(limit: int, prefix: Utf8String) -> bool = {
    sim = loop t {
        while t < limit;
        initial .acc = 0;
        s = prefix ++ "-nest";
        acc' = acc + s.len();
    };
    sim.acc >= 0
};

fast_false(x: int) -> bool = x < 0;

main() -> bool = (heavy_spin(25_000_000, "a") &&& heavy_spin(25_000_000, "b")) &&& fast_false(10);
"#;
    let c_nest = compile_source(
        "pb_nested_cancel.zed",
        nested_cancel_src,
        CompileConfig::default(),
    )?;
    assert!(!c_nest.has_errors(), "errors: {:?}", c_nest.diagnostics);
    let elab_nest = c_nest.elaborated().ok_or("missing elab")?;
    let jit_nest = JitModule::compile(
        &elab_nest.module,
        &elab_nest.rc_plan,
        JitConfig {
            opt_level: OptLevel::Speed,
            atoms: c_nest.atoms,
            ..JitConfig::default()
        },
    )?;
    let mut ctx_nest = RtContext::new(256);
    let t_nest = Instant::now();
    let v_nest =
        jit_nest.call_func_owned(elab_nest.module.entry.ok_or("entry")?, &mut ctx_nest, &[])?;
    assert_eq!(v_nest.as_bool(), Some(false));
    assert!(
        t_nest.elapsed() < Duration::from_secs(2),
        "nested ParBool cancellation took {:?}",
        t_nest.elapsed()
    );
    assert_eq!(ctx_nest.heap.live_objects(), 0);
    Ok(())
}

#[test]
fn r6_par_bool_clif_promotes_outer_captures_before_spawning_lanes() -> TestRes {
    let clif_src = r#"
check_len(s: Utf8String, k: int) -> bool = s.len() >= k;

main() -> bool = {
    s = "shared-parent-string";
    check_len(s, 3) &&& check_len(s, 5)
};
"#;
    let c_clif = compile_source("pb_clif_promote.zed", clif_src, CompileConfig::default())?;
    assert!(!c_clif.has_errors(), "errors: {:?}", c_clif.diagnostics);
    let elab_clif = c_clif.elaborated().ok_or("missing elab")?;
    let clif_text = dump_module_clif(
        &elab_clif.module,
        &elab_clif.rc_plan,
        c_clif.atoms,
        OptLevel::Speed,
        true,
    )?;
    let mut verified_ordering = false;
    for section in clif_text.split("function ").skip(1) {
        let mut prom_fn: Option<&str> = None;
        let mut run_fn: Option<&str> = None;
        let mut par_bool_sig: Option<&str> = None;
        for line in section.lines() {
            if let Some((lhs, rhs)) = line.trim().split_once(" = ") {
                if lhs.trim().starts_with("sig")
                    && rhs.starts_with("(i64, i8, i64, i64, i64, i64) -> i64, i64")
                {
                    par_bool_sig = Some(lhs.trim());
                } else if rhs.starts_with("u0:2 ") || rhs.starts_with("u0:2(") {
                    prom_fn = Some(lhs.trim());
                } else if par_bool_sig.is_some_and(|sig| rhs.ends_with(sig)) {
                    run_fn = Some(lhs.trim());
                }
            }
        }
        if let Some(rf) = run_fn {
            let pf = prom_fn.ok_or_else(|| {
                format!("missing u0:2 promote_rc_atomic in ParBool parent CLIF:\n{section}")
            })?;
            let prom_pos = section
                .find(&format!("call {pf}("))
                .ok_or("missing call to promote_rc_atomic")?;
            let run_pos = section
                .find(&format!("call {rf}("))
                .ok_or("missing call to par_bool_run")?;
            assert!(
                prom_pos < run_pos,
                "zed_rt_promote_rc_atomic must execute strictly before zed_rt_par_bool_run:\n{section}"
            );
            verified_ordering = true;
        }
    }
    assert!(
        verified_ordering,
        "expected parent function calling zed_rt_par_bool_run in CLIF:\n{clif_text}"
    );
    Ok(())
}

#[test]
fn r6_par_bool_cancel_uncatchable_by_else_while_real_overflow_still_caught() -> TestRes {
    let rec_else_src = r#"
rec_catch_ovf(n: int) -> bool = (
    if n <= 0 { true } else { rec_catch_ovf(n - 1) && true }
) else #stackOverflow -> rec_catch_ovf(n);

rec_catch_wild(n: int) -> bool = (
    if n <= 0 { true } else { rec_catch_wild(n - 1) && true }
) else _ -> rec_catch_wild(n);

fast_false(x: int) -> bool = x < 0;

main() -> (bool, bool) = (
    rec_catch_ovf(500_000) &&& fast_false(1),
    rec_catch_wild(500_000) &&& fast_false(1),
);
"#;
    let c_else = compile_source("pb_rec_else.zed", rec_else_src, CompileConfig::default())?;
    assert!(!c_else.has_errors(), "errors: {:?}", c_else.diagnostics);
    let elab_else = c_else.elaborated().ok_or("missing elab")?;
    let jit_else = JitModule::compile(
        &elab_else.module,
        &elab_else.rc_plan,
        JitConfig {
            opt_level: OptLevel::Speed,
            atoms: c_else.atoms,
            ..JitConfig::default()
        },
    )?;
    let mut ctx_else = RtContext::new(4096);
    let t_else = Instant::now();
    let v_else =
        jit_else.call_func_owned(elab_else.module.entry.ok_or("entry")?, &mut ctx_else, &[])?;
    assert!(
        t_else.elapsed() < Duration::from_secs(2),
        "recursive else cancel took {:?}",
        t_else.elapsed()
    );
    let elems = ctx_else
        .heap
        .inspect_tuple_items(v_else.as_ref(&ctx_else.heap)?)?;
    assert_eq!(elems[0].as_bool(), Some(false));
    assert_eq!(elems[1].as_bool(), Some(false));
    ctx_else.heap.release(v_else)?;
    assert_eq!(ctx_else.heap.live_objects(), 0);

    let real_ovf_src = r#"
blow(n: int) -> int = if n <= 0 { 0 } else { 1 + blow(n - 1) };

main() -> int = blow(500) else #stackOverflow -> 999;
"#;
    let c_ovf = compile_source("pb_real_ovf.zed", real_ovf_src, CompileConfig::default())?;
    assert!(!c_ovf.has_errors(), "errors: {:?}", c_ovf.diagnostics);
    let elab_ovf = c_ovf.elaborated().ok_or("missing elab")?;
    let jit_ovf = JitModule::compile(
        &elab_ovf.module,
        &elab_ovf.rc_plan,
        JitConfig {
            opt_level: OptLevel::Speed,
            atoms: c_ovf.atoms,
            ..JitConfig::default()
        },
    )?;
    let mut ctx_ovf = RtContext::new(32);
    let v_ovf =
        jit_ovf.call_func_owned(elab_ovf.module.entry.ok_or("entry")?, &mut ctx_ovf, &[])?;
    assert_eq!(v_ovf.as_int(), Some(999));
    assert_eq!(ctx_ovf.heap.live_objects(), 0);
    Ok(())
}

#[test]
fn r6_par_bool_fuel_budget_preserved_4way_parity() -> TestRes {
    let fuel_src = r#"
@fuel(2)
f_and(n: int) -> bool | #fuelExhausted = if n <= 0 { true } else { f_and(n - 1) &&& true };

@fuel(2)
f_or(n: int) -> bool | #fuelExhausted = if n <= 0 { false } else { f_or(n - 1) ||| false };

@fuel(2)
f_uncatch(n: int) -> bool | #fuelExhausted = if n <= 0 { true } else { (f_uncatch(n - 1) &&& true) else _ -> true };

wrap_and(n: int) -> int = (if f_and(n) { 1 } else { 0 }) else #fuelExhausted -> -1;

wrap_or(n: int) -> int = (if f_or(n) { 1 } else { 0 }) else #fuelExhausted -> -1;

wrap_uncatch(n: int) -> int = (if f_uncatch(n) { 1 } else { 0 }) else #fuelExhausted -> -1;

main() -> (int, int, int, int, int) = (
    wrap_and(2),
    wrap_and(5),
    wrap_or(2),
    wrap_or(5),
    wrap_uncatch(5),
);
"#;
    let rep_fuel = verify_differential("r6_par_bool_fuel", fuel_src, &OracleConfig::default())?;
    assert!(rep_fuel.aot_size_bytes < MAX_STANDALONE_AOT_BYTES);
    assert_eq!(
        rep_fuel.kernel_canonical,
        "tuple:(int:1,int:-1,int:0,int:-1,int:-1)"
    );
    assert_eq!(rep_fuel.jit_pre_pe_canonical, rep_fuel.kernel_canonical);
    assert_eq!(rep_fuel.jit_post_pe_canonical, rep_fuel.kernel_canonical);
    assert_eq!(rep_fuel.aot_canonical, rep_fuel.kernel_canonical);
    Ok(())
}

#[test]
fn r6_par_bool_container_failure_payloads_4way_parity() -> TestRes {
    let payload_src = r#"
fail_vec(flag: bool) -> bool | #badVec([int]) = if flag { true } else { #badVec([1, 2, 3]) };

fail_map(flag: bool) -> bool | #badMap(Map(int, int)) =
    if flag { true } else { #badMap(Map((1, 10), (2, 20))) };

fail_set(flag: bool) -> bool | #badSet(Set(int)) =
    if flag { true } else { #badSet(Set(5, 10, 15, 20)) };

fail_rng(flag: bool) -> bool | #badRng(Range(int)) =
    if flag { true } else { #badRng(1..=5) };

run_vec() -> int = match (fail_vec(false) &&& true) else #badVec(xs) -> xs.len {
    true -> -1,
    false -> -2,
    n -> n,
};

run_map() -> int = match (fail_map(false) &&& true) else #badMap(m) -> m.len {
    true -> -1,
    false -> -2,
    n -> n,
};

run_set() -> int = match (fail_set(false) ||| false) else #badSet(s) -> s.len {
    true -> -1,
    false -> -2,
    n -> n,
};

run_rng() -> Range(int) = match (fail_rng(false) ||| false) else #badRng(r) -> r {
    true -> 0..=0,
    false -> 0..=0,
    r -> r,
};

main() -> (int, int, int, Range(int)) = (run_vec(), run_map(), run_set(), run_rng());
"#;
    let rep_pay = verify_differential(
        "r6_par_bool_payloads",
        payload_src,
        &OracleConfig::default(),
    )?;
    assert!(rep_pay.aot_size_bytes < MAX_STANDALONE_AOT_BYTES);
    assert_eq!(rep_pay.jit_pre_pe_canonical, rep_pay.kernel_canonical);
    assert_eq!(rep_pay.jit_post_pe_canonical, rep_pay.kernel_canonical);
    assert_eq!(rep_pay.aot_canonical, rep_pay.kernel_canonical);
    assert!(
        rep_pay
            .kernel_canonical
            .starts_with("tuple:(int:3,int:2,int:4,"),
        "unexpected payload canonical: {}",
        rep_pay.kernel_canonical
    );
    Ok(())
}
