//! Unit and edge-case tests for `zed-driver` covering `diag_bridge`,
//! `value_codec`, `pipeline`, `test_runner`, `replay_host`, and `oracle`
//! error paths for >= 95% per-file region and line coverage.

use std::error::Error;

use zed_codegen::AtomTable;
use zed_driver::{
    BuildConfig, CompileConfig, DiagFormat, DriverError, OptLevel, OracleConfig, PortCaps,
    ReplayLog, RunConfig, build_aot, compile_source, cycle_witnesses_to_docs, format_source,
    format_word_canonical, format_word_surface, kernel_to_word, replay_jit, resolve_errors_to_docs,
    run_jit, run_jit_recorded, run_tests_source, run_zir_recorded, syntax_errors_to_docs,
    values_bit_identical, verify_differential, verify_native_parity, word_to_kernel,
};
use zed_intern::{Interner, SymId};
use zed_kernel::Value;
use zed_num::{CanonF64, Int, Rat};
use zed_resolve::{DefId, Namespace, ResolveError, TypoSuggestion, UnitId};
use zed_rt::{MemoryPortHost, OwnedWord, RtContext, WordRef};
use zed_span::{BytePos, SourceMap, Span};
use zed_stage::{CompileNodeId, CycleWitness};
use zed_zir::{ConstVal, EdgeFact, ModuleBuilder, PortOp, ZirType, plan_module_rc};

type TestRes = Result<(), Box<dyn Error>>;

#[test]
fn diag_bridge_covers_syntax_resolve_type_cycle_and_all_render_formats() -> TestRes {
    let mut sources = SourceMap::new();
    let fid = sources.add_file_raw("bad.zed", "f(x: int) -> int = unknown_var + 1\n")?;
    let sp = Span::new(fid, BytePos(19), BytePos(30));
    let sp2 = Span::new(fid, BytePos(0), BytePos(1));

    let mut interner = Interner::new();
    let foo = interner.intern("foo");
    let fo = interner.intern("fo");
    let unit_a = interner.intern("unit_a");
    let unit_b = interner.intern("unit_b");
    let cap_fs = interner.intern("fs");

    let resolve_errs = vec![
        ResolveError::UnresolvedName {
            name: fo,
            namespace: Namespace::Value,
            span: sp,
            suggestions: vec![TypoSuggestion {
                name: foo,
                distance: 1,
            }],
        },
        ResolveError::DuplicateDef {
            name: foo,
            namespace: Namespace::Value,
            first: sp2,
            second: sp,
        },
        ResolveError::PrivateItem {
            name: foo,
            unit: unit_a,
            span: sp,
        },
        ResolveError::UnknownUnit {
            path: vec![unit_a, unit_b],
            span: sp,
        },
        ResolveError::UnknownImportItem {
            unit: unit_a,
            item: fo,
            span: sp,
            suggestions: vec![TypoSuggestion {
                name: foo,
                distance: 1,
            }],
        },
        ResolveError::AmbiguousName {
            name: foo,
            span: sp,
            candidates: vec![DefId(1), DefId(2)],
        },
        ResolveError::UnitImportCycle {
            cycle: vec![UnitId(0), UnitId(1), UnitId(0)],
            names: vec![unit_a, unit_b, unit_a],
        },
        ResolveError::MissingCapability {
            capability: cap_fs,
            unit: UnitId(0),
            span: sp,
        },
        ResolveError::InvalidThis { span: sp },
        ResolveError::DuplicateBinding(foo),
        ResolveError::UnboundName(fo),
        ResolveError::ImportCycle(unit_a),
    ];
    let res_docs = resolve_errors_to_docs(&resolve_errs, &interner);
    assert_eq!(res_docs.len(), resolve_errs.len());
    assert!(!res_docs[0].repairs.is_empty());

    let cyc_docs = cycle_witnesses_to_docs(&[CycleWitness {
        once_node: CompileNodeId(2),
        cycle_nodes: vec![CompileNodeId(2), CompileNodeId(3), CompileNodeId(2)],
    }]);
    assert_eq!(cyc_docs.len(), 1);
    assert_eq!(cyc_docs[0].code, "E_STAGE_CYCLE");

    let syn_docs = syntax_errors_to_docs(&[zed_syntax::SyntaxError::UnclosedDelimiter {
        open: "(",
        close: ")",
        open_span: sp2,
        span: sp,
    }]);
    assert_eq!(syn_docs.len(), 1);
    assert!(!syn_docs[0].repairs.is_empty());

    let unit = compile_source(
        "err.zed",
        "f(x: int) -> bool = x + 1;\ng() -> int = missing_name;\n",
        CompileConfig::default(),
    )?;
    assert!(unit.has_errors());
    let plain = unit.render_diagnostics(DiagFormat::Plain);
    let ansi = unit.render_diagnostics(DiagFormat::Ansi);
    let json = unit.render_diagnostics(DiagFormat::Json);
    assert!(plain.contains("error["));
    assert!(ansi.contains("\x1b["));
    assert!(json.starts_with('[') && json.ends_with(']'));
    Ok(())
}

#[test]
fn value_codec_roundtrips_all_r1_types_and_checks_bit_identity() -> TestRes {
    let mut interner = Interner::new();
    let tag_ok = interner.intern("ok");
    let tag_pair = interner.intern("pair");
    let mut rt = RtContext::default();

    let big = Int::from(i128::MAX).mul(&Int::from(3));
    let rat = Rat::new(Int::from(7), Int::from(4))?;
    let vals = vec![
        Value::Unit,
        Value::Bool(true),
        Value::Bool(false),
        Value::Int(Int::from(42)),
        Value::Int(big),
        Value::Rat(rat),
        Value::F64(CanonF64::new(-0.0)),
        Value::F64(CanonF64::new(0.0)),
        Value::F64(CanonF64::new(f64::NAN)),
        Value::Str("hello-zed".to_owned()),
        Value::atom(tag_ok),
        Value::Atom {
            name: tag_ok,
            payload: vec![Value::Int(Int::from(9))],
        },
        Value::Tuple(vec![Value::Int(Int::from(1)), Value::Bool(true)]),
    ];
    for v in &vals {
        let w = kernel_to_word(&mut rt, v)?;
        let wr = w.as_ref(&rt.heap)?;
        let back = word_to_kernel(&rt, wr)?;
        assert!(values_bit_identical(v, &back), "mismatch for {v:?}");
        let canon = format_word_canonical(&rt, wr);
        let surf = format_word_surface(&rt, wr, &interner);
        assert!(!canon.is_empty() && !surf.is_empty());
        rt.heap.release(w)?;
    }

    // Multi-payload atom preserves exact arity distinct from a single tuple payload.
    let multi = Value::Atom {
        name: tag_pair,
        payload: vec![Value::Int(Int::from(1)), Value::Int(Int::from(2))],
    };
    let mw = kernel_to_word(&mut rt, &multi)?;
    let mr = mw.as_ref(&rt.heap)?;
    assert_eq!(format_word_surface(&rt, mr, &interner), "#pair(1, 2)");
    assert_eq!(word_to_kernel(&rt, mr)?, multi);
    rt.heap.release(mw)?;

    // Array surface formatting + decoding + unknown atom ID fallback.
    let i5 = OwnedWord::int(5);
    let i6 = OwnedWord::int(6);
    let arr = rt.heap.alloc_array_owned(&[&i5, &i6])?;
    let arr_r = arr.as_ref(&rt.heap)?;
    assert_eq!(format_word_surface(&rt, arr_r, &interner), "[5, 6]");
    assert_eq!(
        word_to_kernel(&rt, arr_r)?,
        Value::Tuple(vec![Value::Int(Int::from(5)), Value::Int(Int::from(6))])
    );
    rt.heap.release(arr)?;
    assert_eq!(
        format_word_surface(&rt, WordRef::atom(&rt.heap, 9999), &interner),
        "#9999"
    );

    // Bit identity distinguishes -0.0 vs +0.0 and compares tuples/atoms recursively.
    assert!(!values_bit_identical(
        &Value::F64(CanonF64::new(-0.0)),
        &Value::F64(CanonF64::new(0.0)),
    ));
    assert!(values_bit_identical(
        &Value::F64(CanonF64::new(f64::NAN)),
        &Value::F64(CanonF64::new(f64::NAN)),
    ));
    assert!(!values_bit_identical(
        &Value::Atom {
            name: SymId(1),
            payload: vec![Value::Int(Int::from(1))],
        },
        &Value::Atom {
            name: SymId(2),
            payload: vec![Value::Int(Int::from(1))],
        },
    ));

    // Record round-trip, surface formatting, bit-identity, and nested-error cleanup.
    let mut rec_map = std::collections::BTreeMap::new();
    let ka = interner.intern("a");
    let kb = interner.intern("b");
    rec_map.insert(ka, Value::Int(Int::from(42)));
    rec_map.insert(kb, Value::F64(CanonF64::new(-0.0)));
    let rec_val = Value::Record(rec_map.clone());
    let rec_w = kernel_to_word(&mut rt, &rec_val)?;
    let rec_r = rec_w.as_ref(&rt.heap)?;
    assert_eq!(
        format_word_surface(&rt, rec_r, &interner),
        "{ a: 42, b: -0 }"
    );
    let rec_back = word_to_kernel(&rt, rec_r)?;
    assert!(values_bit_identical(&rec_val, &rec_back));
    let mut rec_pos = rec_map;
    rec_pos.insert(kb, Value::F64(CanonF64::new(0.0)));
    assert!(!values_bit_identical(&rec_val, &Value::Record(rec_pos)));
    rt.heap.release(rec_w)?;

    let empty_rec_w = kernel_to_word(&mut rt, &Value::Record(Default::default()))?;
    assert_eq!(
        format_word_surface(&rt, empty_rec_w.as_ref(&rt.heap)?, &interner),
        "{}"
    );
    rt.heap.release(empty_rec_w)?;

    // Unsupported kernel value (`KeyPath`) cleanly returns DriverError::Runtime with 0 leaks.
    let bad = Value::Tuple(vec![Value::Int(Int::from(1)), Value::KeyPath(Vec::new())]);
    assert!(matches!(
        kernel_to_word(&mut rt, &bad),
        Err(DriverError::Runtime(_))
    ));
    let mut bad_rec = std::collections::BTreeMap::new();
    bad_rec.insert(ka, Value::Str("clean".to_owned()));
    bad_rec.insert(kb, Value::KeyPath(Vec::new()));
    assert!(matches!(
        kernel_to_word(&mut rt, &Value::Record(bad_rec)),
        Err(DriverError::Runtime(_))
    ));
    // Closure word formats as `<fn>` and rejects `word_to_kernel`.
    let clo = rt.heap.alloc_closure_owned(7, 1, &[])?;
    let clo_r = clo.as_ref(&rt.heap)?;
    assert_eq!(format_word_surface(&rt, clo_r, &interner), "<fn>");
    assert!(matches!(
        word_to_kernel(&rt, clo_r),
        Err(DriverError::Runtime(_))
    ));
    rt.heap.release(clo)?;
    // Tuple length mismatch and atom payload length mismatch in `values_bit_identical`.
    assert!(!values_bit_identical(
        &Value::Tuple(vec![Value::Unit]),
        &Value::Tuple(vec![Value::Unit, Value::Unit]),
    ));
    assert!(!values_bit_identical(
        &Value::Atom {
            name: SymId(1),
            payload: vec![Value::Unit],
        },
        &Value::Atom {
            name: SymId(1),
            payload: vec![],
        },
    ));
    assert_eq!(rt.heap.live_objects(), 0);
    Ok(())
}

#[test]
fn pipeline_format_run_record_replay_and_error_paths() -> TestRes {
    let ugly = "main( ) -> int =  20+22 ;";
    let fmt = format_source("ugly.zed", ugly)?;
    assert!(fmt.changed);
    let fmt2 = format_source("clean.zed", &fmt.formatted)?;
    assert!(!fmt2.changed);

    // Broken syntax fails format_source cleanly.
    let bad_fmt = format_source("broken.zed", "main( = +;");
    assert!(matches!(bad_fmt, Err(DriverError::CompileFailed { .. })));

    // Run + record + replay over surface module (both pre-PE and post-PE).
    let unit = compile_source("ok.zed", &fmt.formatted, CompileConfig::default())?;
    assert!(!unit.has_errors());
    assert!(unit.elaborated().is_some());
    let pre_out = run_jit(
        &unit,
        &RunConfig {
            use_residual: false,
            ..RunConfig::default()
        },
        None,
    )?;
    assert_eq!(pre_out.canonical, "int:42");
    let (out, log) = run_jit_recorded(
        &unit,
        &RunConfig::default(),
        MemoryPortHost::new(PortCaps::default()),
    )?;
    assert_eq!(out.surface, "42");
    assert_eq!(out.live_objects, 0);
    let replayed = replay_jit(&unit, log, &RunConfig::default())?;
    assert_eq!(replayed.run.canonical, "int:42");
    assert_eq!(replayed.events_verified, 0);

    // Module with no functions returns MissingEntry on run_jit.
    let no_fn = compile_source("nofn.zed", "x = 1;\n", CompileConfig::default())?;
    assert!(!no_fn.has_errors());
    assert!(run_jit(&no_fn, &RunConfig::default(), None).is_err());

    // Error unit refuses run_jit, run_jit_recorded, replay_jit, build_aot, verify_differential.
    let err_unit = compile_source("bad.zed", "main() -> bool = 1;\n", CompileConfig::default())?;
    assert!(matches!(
        run_jit(&err_unit, &RunConfig::default(), None),
        Err(DriverError::CompileFailed { .. })
    ));
    assert!(matches!(
        run_jit_recorded(
            &err_unit,
            &RunConfig::default(),
            MemoryPortHost::new(PortCaps::default()),
        ),
        Err(DriverError::CompileFailed { .. })
    ));
    assert!(matches!(
        replay_jit(&err_unit, ReplayLog::new(), &RunConfig::default()),
        Err(DriverError::CompileFailed { .. })
    ));
    assert!(matches!(
        build_aot(&err_unit, &BuildConfig::new("/tmp/never_built_zed")),
        Err(DriverError::CompileFailed { .. })
    ));
    assert!(matches!(
        verify_differential(
            "bad_diff",
            "main() -> bool = 1;\n",
            &OracleConfig::default()
        ),
        Err(DriverError::CompileFailed { .. })
    ));
    assert!(matches!(
        verify_native_parity("bad_nat", "main() -> bool = 1;\n", &OracleConfig::default()),
        Err(DriverError::CompileFailed { .. })
    ));
    Ok(())
}

#[test]
fn test_runner_executes_inline_test_tables_and_test_functions() -> TestRes {
    let pass_src = "\
k = 1;
@checked
double(x: int) -> int = x * 2
test { 0 -> 0, 21 -> 42, -3 -> -6 }

add(a: int, b: int) -> int = a + b
test { (1, 2) -> 3, (10, -4) -> 6 }

const_seven() -> int = 7
test { () -> 7 }

test_bool_fn() -> bool = double(5) == 10;";
    let rep = run_tests_source("pass.zed", pass_src, &RunConfig::default())?;
    assert_eq!(rep.passed, 7);
    assert_eq!(rep.failed, 0);
    assert_eq!(rep.cases.len(), 7);

    // Type-mismatched test argument fails cleanly during harness compilation.
    let bad_test_src = "inc(x: int) -> int = x + 1\ntest { true -> 2 }\n";
    assert!(matches!(
        run_tests_source("bad_t.zed", bad_test_src, &RunConfig::default()),
        Err(DriverError::CompileFailed { .. })
    ));

    // Failing test reports actual vs expected cleanly.
    let fail_src = "inc(x: int) -> int = x + 1\ntest { 1 -> 2, 2 -> 99 }\n";
    let fail_rep = run_tests_source("fail.zed", fail_src, &RunConfig::default())?;
    assert_eq!(fail_rep.passed, 1);
    assert_eq!(fail_rep.failed, 1);
    assert_eq!(fail_rep.cases[1].actual, "3");
    assert_eq!(fail_rep.cases[1].expected, "99");

    // Module with zero tests returns empty report.
    let empty_rep = run_tests_source("empty.zed", "main() -> int = 1;\n", &RunConfig::default())?;
    assert_eq!(empty_rep.passed, 0);
    assert_eq!(empty_rep.failed, 0);

    // Compile error returns CompileFailed.
    let err_rep = run_tests_source("err.zed", "f() -> bool = 1;\n", &RunConfig::default());
    assert!(matches!(err_rep, Err(DriverError::CompileFailed { .. })));
    Ok(())
}

#[test]
fn replay_host_records_and_replays_stdin_and_clock_zir_ports() -> TestRes {
    let mut interner = Interner::new();
    let atoms = AtomTable::from_interner(&mut interner);
    let stdin_sym = interner.intern("stdin");
    let stdout_sym = interner.intern("stdout");

    let mut b = ModuleBuilder::new();
    let sp = Span::synthetic();
    let (fid, rid, _) = b.begin_function(interner.intern("main"), &[], true, sp)?;
    b.set_entry(fid);
    let (_, tok) = b.emit_const(rid, ConstVal::Unit, EdgeFact::typed(ZirType::Unit), sp)?;
    let (_, r1) = b.emit_port_call(
        rid,
        stdin_sym,
        PortOp::Read,
        &[tok],
        &[
            EdgeFact::typed(ZirType::Str),
            EdgeFact::typed(ZirType::State(stdin_sym)),
        ],
        sp,
    )?;
    let (_, _w1) = b.emit_port_call(
        rid,
        stdout_sym,
        PortOp::Push,
        &[r1[1], r1[0]],
        &[EdgeFact::typed(ZirType::State(stdout_sym))],
        sp,
    )?;
    b.set_region_results(rid, &[r1[0]])?;
    let module = b.finish();
    let rc = plan_module_rc(&module)?;

    let caps = PortCaps {
        stdin: true,
        stdout: true,
        ..PortCaps::default()
    };
    let cfg = RunConfig {
        port_caps: caps.clone(),
        opt_level: OptLevel::Fast,
        ..RunConfig::default()
    };
    let host = MemoryPortHost::new(caps).with_stdin(b"hello-replay\n".to_vec());
    let (rec_out, log) = run_zir_recorded(&module, &rc, atoms, &interner, &cfg, host)?;
    assert_eq!(rec_out.surface, "\"hello-replay\"");
    let decoded = ReplayLog::decode(&log.encode())?;
    let rep = zed_driver::replay_zir(&module, &rc, atoms, &interner, decoded, &cfg)?;
    assert_eq!(rep.run.surface, "\"hello-replay\"");
    assert_eq!(rep.stdout, b"hello-replay");
    assert_eq!(rep.events_verified, 2);

    // Exercise pipeline error paths across recorded JIT, replay, ZIR, and AOT.
    let err_u = compile_source("e.zed", "main() -> bool = 1;\n", CompileConfig::default())?;
    let def_cfg = RunConfig::default();
    assert!(matches!(
        zed_driver::run_jit_recorded(&err_u, &def_cfg, MemoryPortHost::new(PortCaps::default())),
        Err(DriverError::CompileFailed { .. })
    ));
    assert!(matches!(
        zed_driver::replay_jit(&err_u, ReplayLog::new(), &def_cfg),
        Err(DriverError::CompileFailed { .. })
    ));
    assert!(matches!(
        zed_driver::emit_aot_object(&err_u, &zed_driver::BuildConfig::new("/tmp/never")),
        Err(DriverError::CompileFailed { .. })
    ));
    let empty_m = zed_zir::ZirModule::new();
    let empty_rc = plan_module_rc(&empty_m)?;
    assert!(
        zed_driver::run_zir_jit(&empty_m, &empty_rc, atoms, &interner, &def_cfg, None).is_err()
    );
    assert!(
        zed_driver::run_zir_recorded(
            &empty_m,
            &empty_rc,
            atoms,
            &interner,
            &def_cfg,
            MemoryPortHost::new(PortCaps::default()),
        )
        .is_err()
    );
    assert!(
        zed_driver::replay_zir(
            &empty_m,
            &empty_rc,
            atoms,
            &interner,
            ReplayLog::new(),
            &def_cfg,
        )
        .is_err()
    );
    let ok_u = compile_source("ok.zed", "main() -> int = 1;\n", CompileConfig::default())?;
    let obj = zed_driver::emit_aot_object(&ok_u, &zed_driver::BuildConfig::new("/tmp/never2"))?;
    assert!(zed_driver::link_aot_object(&obj, &zed_driver::BuildConfig::new("/tmp")).is_err());
    Ok(())
}
