//! Permanent differential oracle test suite (`R1-09` `oracle`).
//!
//! Verifies bit-for-bit semantic equivalence across ALL execution tiers:
//! `zed-kernel == JIT (Pre-PE) == JIT (Post-PE) == standalone AOT ELF`,
//! covering R1 arithmetic, IEEE-754 `-0.0`/`+0.0`/canonical `NaN`, `BigInt`,
//! `Rat`, strings, tuples, arrays, closures, direct & mutual recursion,
//! `#stackOverflow`, failure atoms & `else` recovery, interleaved staging
//! dead-branch pruning (`max_check_executions <= 1`), stripped AOT `< 1 MB`
//! + zero compiler symbols, and deterministic `ZEDRLOG2` port replay parity.

use std::error::Error;

use zed_codegen::{AtomTable, CodegenError};
use zed_driver::{
    DriverError, MAX_STANDALONE_AOT_BYTES, OptLevel, OracleConfig, PortCaps, ReplayLog, RunConfig,
    replay_zir, run_zir_recorded, verify_differential, verify_native_parity,
    verify_port_replay_parity,
};
use zed_intern::Interner;
use zed_kernel::KernelError;
use zed_rt::MemoryPortHost;
use zed_span::Span;
use zed_zir::{ConstVal, EdgeFact, ModuleBuilder, PortOp, ZirType, plan_module_rc};

type TestRes = Result<(), Box<dyn Error>>;

#[test]
fn oracle_arith_bigint_rat_ieee_floats_strings_tuples_and_arrays() -> TestRes {
    let src = r#"
neg_zero() -> f64 = -0.0;
pos_zero() -> f64 = 0.0;
make_nan() -> f64 = 0.0 / 0.0;

main() -> (int, int, int, int, bool, f64, f64, f64, rat, Utf8String, int) = {
    local big = (9223372036854775807 * 9223372036854775807) + 1;
    local neg_big = -big;
    local q = (-7 div 2) else #divByZero -> -999;
    local r = (-7 mod 2) else #divByZero -> -888;
    local sc = (false && ((10 div 0) > 0)) || true;
    local nz = neg_zero() + neg_zero();
    local pz = pos_zero() + neg_zero();
    local nan_v = make_nan();
    local rt = (0.5r + 1r) * 2r;
    local st = "zed" ++ "-" ++ "driver!";
    local arr = [10, 20, 30, 40];
    local elem = arr[2] else #outOfBounds -> -1;
    (big, neg_big, q, r, sc, nz, pz, nan_v, rt, st, elem)
};
"#;
    let speed = verify_differential("oracle_arith_speed", src, &OracleConfig::default())?;
    let fast = verify_differential(
        "oracle_arith_fast",
        src,
        &OracleConfig {
            opt_level: OptLevel::Fast,
            enable_proof_opts: false,
            ..OracleConfig::default()
        },
    )?;
    assert_eq!(speed.kernel_canonical, fast.kernel_canonical);
    assert_eq!(speed.max_check_executions, 1);
    assert!(speed.aot_size_bytes < MAX_STANDALONE_AOT_BYTES);
    assert!(speed.kernel_canonical.contains("f64:0x8000000000000000"));
    assert!(speed.kernel_canonical.contains("f64:0x0000000000000000"));
    assert!(speed.kernel_canonical.contains("f64:0x7ff8000000000000"));
    assert!(
        speed
            .kernel_canonical
            .contains("int:85070591730234615847396907784232501250")
    );
    assert!(speed.kernel_canonical.contains("rat:3/1"));
    assert!(speed.kernel_canonical.contains("str:\"zed-driver!\""));
    assert!(speed.kernel_canonical.contains("int:30"));

    // Regression: returning arrays directly (`[int]`, `[[int]]`, and `(int, [int], f64)`)
    // preserves exact `array:[...]` wire parity across Pre-PE JIT == Post-PE JIT == AOT
    // while proving bit-identical equivalence against `zed-kernel` via `values_bit_identical`.
    let arr_rep = verify_differential(
        "oracle_ret_array",
        "main() -> [int] = [1, 2, 3];\n",
        &OracleConfig::default(),
    )?;
    assert_eq!(arr_rep.jit_pre_pe_canonical, "array:[int:1,int:2,int:3]");
    assert_eq!(arr_rep.jit_post_pe_canonical, "array:[int:1,int:2,int:3]");
    assert_eq!(arr_rep.aot_canonical, "array:[int:1,int:2,int:3]");
    assert_eq!(arr_rep.max_check_executions, 1);

    let nested_arr_src = "main() -> ([[int]], f64) = ([[1, 2], [3, 4]], -0.0);\n";
    let nested_rep = verify_differential(
        "oracle_ret_nested_array",
        nested_arr_src,
        &OracleConfig::default(),
    )?;
    assert_eq!(
        nested_rep.jit_post_pe_canonical,
        "tuple:(array:[array:[int:1,int:2],array:[int:3,int:4]],f64:0x8000000000000000)"
    );
    assert_eq!(nested_rep.aot_canonical, nested_rep.jit_post_pe_canonical);
    Ok(())
}

#[test]
fn oracle_closures_recursion_match_and_failure_atoms() -> TestRes {
    let src = r#"
fact(n: int) -> int = if n <= 1 { 1 } else { n * fact(n - 1) };
is_even(n: int) -> bool = if n == 0 { true } else { is_odd(n - 1) };
is_odd(n: int) -> bool = if n == 0 { false } else { is_even(n - 1) };

make_adder(base: int, tag: Utf8String) -> (int -> (int, Utf8String)) {
    ((x: int) -> (base + x, tag ++ "!"))
}

apply_twice(f: int -> int, x: int) -> int = f(f(x));
safe_div(a: int, b: int) -> int | #divByZero = a div b;

classify(x: int) -> Utf8String = match x {
    0 -> "zero",
    1 -> "one",
    _ -> "many",
};

main() -> (int, bool, bool, int, Utf8String, int, int, Utf8String, Utf8String) = {
    local f = fact(8);
    local ev = is_even(10);
    local od = is_odd(9);
    local add = make_adder(5, "hi");
    local v1, s1 = add(7);
    local nested = (k: int) -> {
        local inner = (m: int) -> m + k + 3;
        inner(2)
    };
    local v2 = apply_twice(nested, 4);
    local recovered = safe_div(9, 0) else #divByZero -> -42;
    local pay = (if true { #err("boom") } else { "ok" }) else #err(msg) -> msg ++ "!";
    local cls = classify(1) ++ "/" ++ classify(7);
    (f, ev, od, v1, s1, v2, recovered, pay, cls)
};
"#;
    let rep = verify_differential("oracle_closures", src, &OracleConfig::default())?;
    assert_eq!(rep.max_check_executions, 1);
    assert!(rep.aot_size_bytes < MAX_STANDALONE_AOT_BYTES);
    assert!(rep.kernel_canonical.contains("int:40320"));
    assert!(rep.kernel_canonical.contains("str:\"boom!\""));
    assert!(rep.kernel_canonical.contains("str:\"one/many\""));
    Ok(())
}

#[test]
fn oracle_interleaved_pre_pe_equals_post_pe_with_pruning() -> TestRes {
    let src = r#"
step(v: int) -> int = v * 3 + 1;
c0 = step(4);
c1 = step(c0);

compute(x: int) -> int = if c1 < 0 {
    x / 0
} else {
    x + c1
};

main() -> int = compute(2);
"#;
    let rep = verify_differential("oracle_pe_prune", src, &OracleConfig::default())?;
    assert_eq!(rep.max_check_executions, 1);
    assert!(rep.folded_values >= 1, "expected folded static values");
    assert_eq!(rep.kernel_canonical, "int:42");
    assert_eq!(rep.jit_pre_pe_canonical, "int:42");
    assert_eq!(rep.jit_post_pe_canonical, "int:42");
    assert_eq!(rep.aot_canonical, "int:42");

    // Forward-referenced top-level default param + match guard + punned arg + nested decl
    // must evaluate identically across zed-kernel, Pre-PE JIT, Post-PE JIT, and AOT ELF.
    let scc_src = r#"
m_def = with_def();
with_def(x: int = c_def) -> int = x + 2;
c_def = 10;
pred(v: int) -> bool = v > 0;
k_guard = match 5 { x where pred(x) -> x, _ -> 0 };
apply_k(k_pun: int -> int) -> int = k_pun(10);
k_pun(x: int) -> int = x + 1;
m_pun = apply_k(k_pun:);
main() -> int = m_def + k_guard + m_pun;
"#;
    let scc_rep = verify_differential("oracle_scc_edges", scc_src, &OracleConfig::default())?;
    assert_eq!(scc_rep.kernel_canonical, "int:28");
    assert_eq!(scc_rep.aot_canonical, "int:28");
    Ok(())
}

#[test]
fn oracle_stack_overflow_caught_and_uncaught_native_parity() -> TestRes {
    let caught = r#"
burn(n: int) -> int | #stackOverflow = if n <= 0 { 0 } else { 1 + burn(n - 1) };
main() -> int = burn(100) else #stackOverflow -> 777;
"#;
    let uncaught = r#"
burn(n: int) -> int | #stackOverflow = if n <= 0 { 0 } else { 1 + burn(n - 1) };
main() -> int | #stackOverflow = burn(100);
"#;
    let cfg = OracleConfig {
        stack_limit: 8,
        ..OracleConfig::default()
    };
    let r_caught = verify_native_parity("oracle_so_caught", caught, &cfg)?;
    assert_eq!(r_caught.jit_pre_pe_canonical, "int:777");
    assert_eq!(r_caught.jit_post_pe_canonical, "int:777");
    assert_eq!(r_caught.aot_canonical, "int:777");
    assert!(r_caught.aot_size_bytes < MAX_STANDALONE_AOT_BYTES);

    let cfg_no_po = OracleConfig {
        enable_proof_opts: false,
        ..cfg.clone()
    };
    let r_uncaught = verify_native_parity("oracle_so_uncaught", uncaught, &cfg_no_po)?;
    let mut probe_interner = Interner::new();
    let probe_atoms = AtomTable::from_interner(&mut probe_interner);
    assert_eq!(
        probe_interner.resolve(zed_intern::SymId(probe_atoms.stack_overflow)),
        Some("stackOverflow")
    );
    let want_so = format!("atom:{}", probe_atoms.stack_overflow);
    assert_eq!(want_so, "atom:4");
    assert_eq!(r_uncaught.jit_pre_pe_canonical, want_so);
    assert_eq!(r_uncaught.jit_post_pe_canonical, want_so);
    assert_eq!(r_uncaught.aot_canonical, want_so);
    Ok(())
}

#[test]
fn oracle_ports_recording_zedrlog1_replay_and_aot_parity() -> TestRes {
    let mut interner = Interner::new();
    let atoms = AtomTable::from_interner(&mut interner);
    let stdout_sym = interner.intern("stdout");
    let stderr_sym = interner.intern("stderr");
    let clock_sym = interner.intern("clock");

    let mut b = ModuleBuilder::new();
    let sp = Span::synthetic();
    let (fid, rid, _) = b.begin_function(interner.intern("main"), &[], true, sp)?;
    b.set_entry(fid);
    let (_, st_tok) = b.emit_const(rid, ConstVal::Unit, EdgeFact::typed(ZirType::Unit), sp)?;
    let (_, out_msg) = b.emit_const(
        rid,
        ConstVal::Str("oracle-stdout\n".to_owned()),
        EdgeFact::typed(ZirType::Str),
        sp,
    )?;
    let (_, err_msg) = b.emit_const(
        rid,
        ConstVal::Str("oracle-stderr\n".to_owned()),
        EdgeFact::typed(ZirType::Str),
        sp,
    )?;
    let (_, _s1) = b.emit_port_call(
        rid,
        stdout_sym,
        PortOp::Push,
        &[st_tok, out_msg],
        &[EdgeFact::typed(ZirType::State(stdout_sym))],
        sp,
    )?;
    let (_, _s2) = b.emit_port_call(
        rid,
        stderr_sym,
        PortOp::Push,
        &[st_tok, err_msg],
        &[EdgeFact::typed(ZirType::State(stderr_sym))],
        sp,
    )?;
    let (_, s3) = b.emit_port_call(
        rid,
        clock_sym,
        PortOp::Sync,
        &[st_tok],
        &[
            EdgeFact::typed(ZirType::State(clock_sym)),
            EdgeFact::typed(ZirType::Int),
        ],
        sp,
    )?;
    b.set_region_results(rid, &[s3[1]])?;
    let module = b.finish();
    let rc_plan = plan_module_rc(&module)?;

    let caps = PortCaps {
        stdin: false,
        stdout: true,
        stderr: true,
        clock: true,
        ..PortCaps::default()
    };
    let rep = verify_port_replay_parity(
        "oracle_ports",
        &module,
        &rc_plan,
        atoms,
        &interner,
        caps.clone(),
    )?;
    assert_eq!(rep.events_verified, 3);
    assert_eq!(rep.stdout, b"oracle-stdout\n");
    assert_eq!(rep.stderr, b"oracle-stderr\n");
    assert!(rep.aot_size_bytes < MAX_STANDALONE_AOT_BYTES);
    assert!(rep.encoded_log_bytes > 16);

    // Tampered replay log must be rejected cleanly by `replay_zir`.
    let run_cfg = RunConfig {
        port_caps: caps.clone(),
        ..RunConfig::default()
    };
    let (_, log) = run_zir_recorded(
        &module,
        &rc_plan,
        atoms,
        &interner,
        &run_cfg,
        MemoryPortHost::new(caps),
    )?;
    let truncated = ReplayLog::from_events(log.events()[..1].to_vec());
    let mismatch = replay_zir(&module, &rc_plan, atoms, &interner, truncated, &run_cfg);
    assert!(
        matches!(mismatch, Err(DriverError::Port(_))),
        "truncated replay log must fail with DriverError::Port, got {mismatch:?}"
    );

    // Verify public oracle error paths across differential, native, and port tiers.
    let cfg = OracleConfig::default();
    assert_eq!(
        verify_differential("no_main", "x = 1;\n", &cfg),
        Err(DriverError::MissingEntry)
    );
    assert!(
        matches!(
            verify_differential("arity", "main(x: int) -> int = x;\n", &cfg),
            Err(DriverError::Kernel(KernelError::ArityMismatch {
                expected: 1,
                got: 0,
                ..
            }))
        ),
        "wrong-arity main must fail with KernelError::ArityMismatch"
    );
    let clos_err = verify_differential(
        "closure_ret",
        "main() -> (int -> int) = (x: int) -> x;\n",
        &cfg,
    )
    .expect_err("closure return must fail value conversion");
    assert!(
        matches!(
            &clos_err,
            DriverError::Codegen(CodegenError::Runtime(msg))
                if msg.contains("closure value cannot escape")
        ),
        "expected CodegenError::Runtime escaping closure rejection, got {clos_err:?}"
    );
    assert_eq!(
        verify_native_parity("no_main", "x = 1;\n", &cfg),
        Err(DriverError::Codegen(CodegenError::MissingEntry))
    );
    let nul_nat = verify_native_parity("bad\0tag", "main() -> int = 1;\n", &cfg)
        .expect_err("NUL byte in tag must fail");
    assert!(
        matches!(&nul_nat, DriverError::Io(msg) if msg.contains("NUL")),
        "expected DriverError::Io NUL tag error, got {nul_nat:?}"
    );
    let native_ok = verify_native_parity("native_ok", "main() -> int = 40 + 2;\n", &cfg)?;
    assert_eq!(native_ok.max_check_executions, 1);
    assert_eq!(native_ok.jit_pre_pe_canonical, "int:42");
    assert_eq!(native_ok.jit_post_pe_canonical, "int:42");
    assert_eq!(native_ok.aot_canonical, "int:42");
    let empty_m = zed_zir::ZirModule::new();
    let empty_rc = plan_module_rc(&empty_m)?;
    assert_eq!(
        verify_port_replay_parity(
            "empty",
            &empty_m,
            &empty_rc,
            atoms,
            &interner,
            PortCaps::default(),
        ),
        Err(DriverError::Codegen(CodegenError::MissingEntry))
    );
    let nul_port = verify_port_replay_parity(
        "bad\0tag",
        &module,
        &rc_plan,
        atoms,
        &interner,
        run_cfg.port_caps,
    )
    .expect_err("NUL byte in port oracle tag must fail");
    assert!(
        matches!(&nul_port, DriverError::Io(msg) if msg.contains("NUL")),
        "expected DriverError::Io NUL tag error, got {nul_port:?}"
    );
    Ok(())
}

#[test]
fn oracle_r2_multi_atom_errs_map_ctor_eq_boundary_and_range_in_4way_parity() -> TestRes {
    let cfg = OracleConfig::default();

    // Negative soundness guards: unhandled `#errs`, wrong `#ok == #ok` return type,
    // and unhandled `Range` `in` / `.contains` key atoms MUST fail check.
    let bad_errs = "add_both(a: int | #e1, b: int | #e2) -> int = (a + b) else (#e1 | #e2) -> -1;\n\
                    main() -> int = add_both(#e1, #e2);\n";
    let c_bad_errs = zed_driver::compile_source("bad_errs.zed", bad_errs, Default::default())?;
    assert!(c_bad_errs.has_errors(), "unhandled #errs must fail check");

    let bad_eq = "f() -> #ok = (#ok == #ok);\nmain() -> int = 0;\n";
    let c_bad_eq = zed_driver::compile_source("bad_eq.zed", bad_eq, Default::default())?;
    assert!(c_bad_eq.has_errors(), "== must return bool, not bubble #ok");

    let bad_rng_in = "g(d: int) -> bool = (10 div d) in (0..=5);\nmain() -> int = 0;\n";
    let c_bad_rng_in =
        zed_driver::compile_source("bad_rng_in.zed", bad_rng_in, Default::default())?;
    assert!(
        c_bad_rng_in.has_errors(),
        "unhandled key atom in Range `in` must fail check"
    );

    let bad_rng_c = "h(d: int) -> bool = (0..=5).contains(10 div d);\nmain() -> int = 0;\n";
    let c_bad_rng_c = zed_driver::compile_source("bad_rng_c.zed", bad_rng_c, Default::default())?;
    assert!(
        c_bad_rng_c.has_errors(),
        "unhandled key atom in Range `.contains` must fail check"
    );

    // Full 4-way differential parity (`zed-kernel == Pre-PE JIT == Post-PE JIT == AOT ELF`, 0 leaks).
    let src = r#"
add_errs(a: int | #e1, b: int | #e2) -> int =
    (a + b) else (#e1 | #e2) -> -1 else #errs(s) -> s.len;

same_atom(x: int, y: int) -> int =
    ((10 div x) + (20 div y)) else #divByZero -> -7;

map_one(p: (int, int) | #err) -> int = {
    local m = Map(p) else #err -> ({ 9 -> 99 });
    m[9] else #notFound -> (m[1] else #notFound -> -1)
};

map_two(p1: (int, int) | #e1, p2: (int, int) | #e2) -> int = {
    local m = Map(p1, p2) else (#e1 | #e2) -> ({ 0 -> -5 }) else #errs(s) -> ({ 0 -> s.len });
    m[0] else #notFound -> (m[2] else #notFound -> -9)
};

map_mix(p: (int, int) | #err) -> int = {
    local m = Map((1, 10), p) else #err -> ({ 0 -> -3 });
    m[0] else #notFound -> (m[2] else #notFound -> -8)
};

eq_atoms(x: int | #none, d: int) -> (bool, bool, bool) =
    (#ok == #ok, x == #none, (10 div d) == 5);

rng_in(d: int) -> (bool, bool, bool) = (
    ((10 div d) in (0..=5)) else #divByZero -> false,
    ((10 div d) not in (0..=5)) else #divByZero -> true,
    (0..=5).contains(10 div d) else #divByZero -> false,
);

rng_both(k: int | #e1, lo: int | #e2) -> int = {
    local r = (lo..=5);
    local b = (k in r) else (#e1 | #e2) -> false else #errs(s) -> (s.len == 2);
    if b { 1 } else { 0 }
};

main() -> (int, int, int, int, int, int, int, int, int, int, int, (bool, bool, bool), (bool, bool, bool), (bool, bool, bool), int) = (
    add_errs(#e1, #e2),
    add_errs(#e1, 5),
    same_atom(0, 0),
    map_one(#err),
    map_one((1, 42)),
    map_two(#e1, #e2),
    map_two(#e1, (2, 25)),
    map_two((1, 10), #e2),
    map_two((1, 10), (2, 25)),
    map_mix(#err),
    map_mix((2, 77)),
    eq_atoms(#none, 0),
    rng_in(0),
    rng_in(2),
    rng_both(#e1, #e2),
);
"#;
    let rep = verify_differential("r2_soundness_4way", src, &cfg)?;
    assert_eq!(
        rep.kernel_canonical,
        "tuple:(int:2,int:-1,int:-7,int:99,int:42,int:2,int:-5,int:-5,int:25,int:-3,int:77,tuple:(bool:true,bool:true,bool:false),tuple:(bool:false,bool:true,bool:false),tuple:(bool:true,bool:false,bool:true),int:1)"
    );
    Ok(())
}
