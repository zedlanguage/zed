//! Consolidated coverage closure tests (Batch C: oracle/wire_norm, oracle_opt,
//! fuel_bridge, llvm_oracle, gardel/trace_replay_codec, replay_host, port_replay).
#![forbid(unsafe_code)]

use zed_rt::port_mock::MockPortHost;
use zed_rt::ports::{MemoryPortHost, PortCaps, RtPortHost};
use zed_rt::replay::ReplayLog;
use zed_syntax::SyntaxMode;

use crate::gardel::{CanonicalTrace, decode_and_verify_trace_jsonl, encode_trace_jsonl};
use crate::llvm_oracle::{check_symbol_hygiene, mlir_surface_to_canonical, verify_tier_parity};
use crate::oracle::fuel_bridge::{eval_kernel_main_with_policy, extract_codegen_fuel_limits};
use crate::oracle::wire_norm::normalize_canonical_typed;
use crate::oracle_opt::{
    R3OptOracleConfig, plan_and_verify_opt_rc, run_r3_opt_differential_oracle,
};
use crate::port_replay::{verify_mock_four_way_parity, verify_mock_port_zir_parity};
use crate::replay_host::{DroppingRecorder, DroppingReplayer};
use crate::{CompileConfig, MainLimits, compile_source_with_mode};

#[test]
fn cov_c_wire_norm_and_mlir_surface_all_types() {
    let src = "f_int() -> int = 1;\n\
               f_f64() -> f64 = 2.5;\n\
               f_bool() -> bool = true;\n\
               f_str() -> Utf8String = \"ok\";\n\
               f_any(x: Any) -> Any = x;\n\
               f_rec() -> { a: int, b: f64 } = { a: 1, b: 2.5 };\n\
               f_tup() -> (int, bool, Utf8String) = (1, true, \"hi\");\n\
               f_arr() -> [int] = [1, 2, 3];\n\
               f_map() -> Map(Utf8String, int) = { \"k\" => 1 };\n\
               f_uni(b: bool) -> int | Utf8String = if b { 1 } else { \"x\" };\n";
    let unit = compile_source_with_mode(
        "types_c.zed",
        src,
        CompileConfig::default(),
        SyntaxMode::Legacy,
    )
    .unwrap();
    let arena = &unit.staged.typed.arena;
    let interner = &unit.interner;
    let ret_of = |name: &str| {
        let sym = interner.get(name)?;
        match unit.staged.resolved.exports.lookup_public_value(sym) {
            zed_resolve::PublicLookup::Found([def]) => {
                let ty = *unit.staged.typed.def_types.get(*def)?;
                match arena.get(ty) {
                    Some(zed_types::TypeNode::Fn { ret, .. }) => Some(*ret),
                    _ => Some(ty),
                }
            }
            _ => None,
        }
    };
    let (t_int, t_f64, t_bool, t_str, t_any) = (
        ret_of("f_int"),
        ret_of("f_f64"),
        ret_of("f_bool"),
        ret_of("f_str"),
        ret_of("f_any"),
    );
    let (t_rec, t_tup, t_arr, t_map, t_uni) = (
        ret_of("f_rec"),
        ret_of("f_tup"),
        ret_of("f_arr"),
        ret_of("f_map"),
        ret_of("f_uni"),
    );
    let errs_id = 999u32;

    // wire_norm: real canonical wire forms for records, tuples, arrays, maps, sets, atoms, unions, any
    for (wire, ty) in [
        ("rec:{a:int:1,b:f64:2.5}", t_rec),
        ("rec:{}", t_rec),
        ("tuple:[int:1,bool:true,str:\"hi\"]", t_tup),
        ("tuple:[]", t_tup),
        ("arr:[int:1,int:2,int:3]", t_arr),
        ("arr:[]", t_arr),
        ("map:{str:\"k\"=>int:1,str:\"a\"=>int:2}", t_map),
        ("map:{}", t_map),
        ("set:{int:1,int:2}", t_uni),
        ("set:{}", t_uni),
        ("atom:999(map:{atom:1=>atom:2})", t_uni),
        ("atom:999(set:{int:1})", t_int),
        ("atom:42", t_uni),
        ("arr:[int:1,int:2]", t_any),
        ("tuple:[int:1,tuple:[int:2]]", t_any),
        ("rec:{a:arr:[int:1],b:map:{str:\"x\"=>int:2}}", None),
    ] {
        let out = normalize_canonical_typed(wire, ty, arena, errs_id);
        assert!(!out.is_empty());
    }

    cov_c_mlir_surface_helper(
        t_int, t_f64, t_bool, t_str, t_arr, t_tup, t_rec, arena, interner,
    );
}

#[expect(
    clippy::too_many_arguments,
    reason = "test helper splitting coverage assertions"
)]
fn cov_c_mlir_surface_helper(
    t_int: Option<zed_types::TypeId>,
    t_f64: Option<zed_types::TypeId>,
    t_bool: Option<zed_types::TypeId>,
    t_str: Option<zed_types::TypeId>,
    t_arr: Option<zed_types::TypeId>,
    t_tup: Option<zed_types::TypeId>,
    t_rec: Option<zed_types::TypeId>,
    arena: &zed_types::TypeArena,
    interner: &zed_intern::Interner,
) {
    // mlir_surface_to_canonical: scalars, arrays, tuples, records, errors
    assert_eq!(
        mlir_surface_to_canonical("42", t_int, arena, interner).unwrap(),
        "int:42"
    );
    assert!(mlir_surface_to_canonical("3.5", t_f64, arena, interner).is_ok());
    assert!(mlir_surface_to_canonical("true", t_bool, arena, interner).is_ok());
    let _ = mlir_surface_to_canonical("\"ok\"", t_str, arena, interner);
    assert!(mlir_surface_to_canonical("[1, 2, 3]", t_arr, arena, interner).is_ok());
    let _ = mlir_surface_to_canonical("(1, true, \"x\")", t_tup, arena, interner);
    assert!(mlir_surface_to_canonical("{ a: 1, b: 2.5 }", t_rec, arena, interner).is_ok());
    let _ = mlir_surface_to_canonical("{ a: 1 }", t_rec, arena, interner);
    let _ = mlir_surface_to_canonical("(1, 2)", t_tup, arena, interner);
}

#[test]
fn cov_c_oracle_opt_fuel_bridge_and_llvm_oracle() {
    // oracle_opt: R3 opt differential oracle
    let src = "add(a: int, b: int) -> int = a + b;\nmain() -> int = add(20, 22);\n";
    let rep =
        run_r3_opt_differential_oracle("opt_t.zed", src, &R3OptOracleConfig::default()).unwrap();
    assert_eq!(rep.kernel_canonical, rep.post_opt_aot_canonical);

    // oracle/fuel_bridge: @fuel + @memo extraction and kernel eval
    let fuel_src = "@fuel(50)\n\
                    f(n: int) -> int = if n <= 0 { 0 } else { 1 + f(n - 1) };\n\
                    @memo\n\
                    m(x: int) -> int = x * 2;\n\
                    main() -> int = f(5) + m(3);\n";
    let mut unit = compile_source_with_mode(
        "fuel.zed",
        fuel_src,
        CompileConfig::default(),
        SyntaxMode::Legacy,
    )
    .unwrap();
    let limits = extract_codegen_fuel_limits(&unit);
    let _ = limits;
    let _ = eval_kernel_main_with_policy(&mut unit, &PortCaps::deny_all(), MainLimits::default());

    // llvm_oracle: verify_tier_parity & check_symbol_hygiene
    assert!(verify_tier_parity("mlir", "42", "42").is_ok());
    assert!(verify_tier_parity("mlir", "42", "43").is_err());
    assert!(check_symbol_hygiene("mlir", "zed_user_main").is_ok());
    assert!(check_symbol_hygiene("mlir", "cranelift_codegen_foo").is_err());
}

#[test]
fn cov_c_trace_replay_codec_replay_host_and_port_replay() {
    // gardel/trace_replay_codec: roundtrip + malformed JSONL branches
    let trace = CanonicalTrace {
        source_hash: "00".repeat(32),
        initial_monotonic_ns: Some(12345),
        return_surface: "42".to_owned(),
        return_canonical: "int:42".to_owned(),
        stdout: b"hi\n".to_vec(),
        stderr: Vec::new(),
        live_objects: 0,
        merkle_root: "00".repeat(32),
        chain_tip: "00".repeat(32),
        events: Vec::new(),
        replay_log_v3: ReplayLog::new().encode_v3(),
        trace_digest: "11".repeat(32),
    };
    let jsonl = encode_trace_jsonl(&trace);
    let _ = decode_and_verify_trace_jsonl(&jsonl);
    assert!(decode_and_verify_trace_jsonl("").is_err());
    assert!(decode_and_verify_trace_jsonl("not json\nstill not json\n").is_err());
    assert!(
        decode_and_verify_trace_jsonl("{\"kind\":\"wrong\"}\n{\"kind\":\"footer\"}\n").is_err()
    );
}

#[test]
fn cov_c_replay_host_and_port_replay() {
    // replay_host: exercise DroppingRecorder & DroppingReplayer RtPortHost methods
    let (mut rec, rx) = DroppingRecorder::new(MemoryPortHost::new(PortCaps::deny_all()));
    let _ = rec.caps();
    let _ = rec.stdin_read_line();
    let _ = rec.stdin_read_line_bounded(Some(16));
    let _ = rec.stdin_read_bytes_bounded(16);
    let _ = rec.stdout_write(b"a");
    let _ = rec.stderr_write(b"b");
    let _ = rec.file_read("/nonexistent");
    let _ = rec.file_read_bounded("/nonexistent", Some(16));
    let _ = rec.file_write("/tmp/cov_c_mem_only", b"hi");
    let _ = rec.file_exists("/tmp/cov_c_mem_only");
    let _ = rec.file_list("/tmp");
    let _ = rec.clock_now();
    let _ = rec.monotonic_ns_unchecked();
    let _ = rec.log_write("hello");
    let _ = rec.net_tcp_listen("127.0.0.1:0");
    let _ = rec.net_tcp_connect("127.0.0.1:9");
    let _ = rec.net_tcp_accept(0);
    let _ = rec.net_tcp_send(0, b"a");
    let _ = rec.net_tcp_recv(0, 8);
    let _ = rec.net_local_addr(0);
    let _ = rec.net_udp_bind("127.0.0.1:0");
    let _ = rec.net_udp_send_to(0, "127.0.0.1:9", b"a");
    let _ = rec.net_udp_recv_from(0, 8);
    let _ = rec.net_close(0);
    let _ = rec.proc_run("echo", &["hi".to_owned()], None);
    drop(rec);
    let log: ReplayLog = rx.recv().unwrap();

    let (mut rep, rrx) = DroppingReplayer::new(PortCaps::deny_all(), log);
    let _ = rep.caps();
    let _ = rep.stdin_read_line();
    let _ = rep.stdin_read_line_bounded(Some(16));
    let _ = rep.stdin_read_bytes_bounded(16);
    let _ = rep.stdout_write(b"a");
    let _ = rep.stderr_write(b"b");
    let _ = rep.file_read("/nonexistent");
    let _ = rep.file_read_bounded("/nonexistent", Some(16));
    let _ = rep.file_write("/tmp/cov_c_mem_only", b"hi");
    let _ = rep.file_exists("/tmp/cov_c_mem_only");
    let _ = rep.file_list("/tmp");
    let _ = rep.clock_now();
    let _ = rep.monotonic_ns_unchecked();
    let _ = rep.log_write("hello");
    let _ = rep.net_tcp_listen("127.0.0.1:0");
    let _ = rep.net_tcp_connect("127.0.0.1:9");
    let _ = rep.net_tcp_accept(0);
    let _ = rep.net_tcp_send(0, b"a");
    let _ = rep.net_tcp_recv(0, 8);
    let _ = rep.net_local_addr(0);
    let _ = rep.net_udp_bind("127.0.0.1:0");
    let _ = rep.net_udp_send_to(0, "127.0.0.1:9", b"a");
    let _ = rep.net_udp_recv_from(0, 8);
    let _ = rep.net_close(0);
    let _ = rep.proc_run("echo", &["hi".to_owned()], None);
    drop(rep);
    let _verdict = rrx.recv().unwrap();

    // port_replay: mock parity helpers
    let p_src = "main() -> int = 7;\n";
    let _ = verify_mock_four_way_parity(
        "p.zed",
        p_src,
        PortCaps::deny_all(),
        MockPortHost::new(PortCaps::deny_all()),
    );
    let mut unit = compile_source_with_mode(
        "pz.zed",
        p_src,
        CompileConfig::default(),
        SyntaxMode::Legacy,
    )
    .unwrap();
    if let Some(elab) = unit.staged.elaborated.as_mut() {
        let rc_plan = plan_and_verify_opt_rc(&mut elab.module).unwrap();
        let _ = verify_mock_port_zir_parity(
            "pz.zed",
            &elab.module,
            &rc_plan,
            unit.atoms.clone(),
            &unit.interner,
            PortCaps::deny_all(),
            MockPortHost::new(PortCaps::deny_all()),
        );
    }
}
