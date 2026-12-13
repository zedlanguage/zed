//! Exhaustive branch-coverage regression suite for all Step 6 Gardel Tier-A
//! modules (`gardel/*`, `doc_site/trust_box.rs`, `@foreign` return refinements,
//! and `MockPortHost::from_replay_log`).

#![forbid(unsafe_code)]

use std::collections::{BTreeMap, BTreeSet};
use std::error::Error;
use std::fs;
use std::path::PathBuf;
use std::sync::atomic::{AtomicU64, Ordering};

use zed_codegen::ffi_call::lower_ssa::encode_ffi_desc;
use zed_driver::{
    AstCursor, BlackBoxReport, BlackBoxViolation, CanonicalTrace, CompatClass, CompatType,
    CompileConfig, DocSiteConfig, DocTrustBoundary, LawCategory, MockPortHost, PortCaps, RunConfig,
    SyntaxMode, TraceCheckReport, TraceDivergence, ValueCursor, ValuePathStep,
    build_canonical_trace, check_black_box_unit, compat_is_subtype, compile_source_with_mode,
    decode_and_verify_trace_jsonl, diff_compat_paths, diff_compat_sources, encode_trace_jsonl,
    extract_doc_module_source, fixed_int_bounds, is_public_top_symbol, query_relevant_laws,
    render_black_box_report, render_compat_diff_json, render_compat_diff_plain,
    render_module_markdown, render_relevant_laws, render_trace_check_json,
    render_trace_check_plain, render_trust_boundary_html, render_trust_boundary_markdown,
    replay_check_trace,
};
use zed_intern::Interner;
use zed_kernel::Value;
use zed_num::Int;
use zed_rt::port_log::LogMode;
use zed_rt::port_proc::{ExitCode, ProcStatus};
use zed_rt::port_types::PortAck;
use zed_rt::{
    ClockReading, FsDirEvent, LogEvent, NetEvent, PolicyEvent, ProcEvent, RandomEvent, ReplayEvent,
    ReplayFsDirOp, ReplayLog, ReplayNetOp, ReplayPolicyKind, ReplayPolicyOutcome, ReplayStoreOp,
    ReplayWaveStamp, RtPortHost, StoreEvent, check_ffi_ret_refinement, decode_ffi_desc,
};
use zed_zir::{
    EdgeFact, ModuleBuilder, ZirFfiPrim, ZirFfiRetRefinement, ZirForeignImport, ZirType,
    alpha_hash_module,
};

type TestRes = Result<(), Box<dyn Error>>;
static SEQ: AtomicU64 = AtomicU64::new(0);

fn tmp_dir(tag: &str) -> Result<PathBuf, Box<dyn Error>> {
    let d = std::env::temp_dir().join(format!(
        "zed_r10_cov_{tag}_{}_{}",
        std::process::id(),
        SEQ.fetch_add(1, Ordering::Relaxed)
    ));
    let _ = fs::remove_dir_all(&d);
    fs::create_dir_all(&d)?;
    Ok(d)
}

#[test]
fn cov_compat_diff_types_extract_compare_decls() -> TestRes {
    assert_eq!(CompatClass::Compatible.as_str(), "compatible");
    assert_eq!(CompatClass::Breaking.as_str(), "breaking");

    // All fixed_int_bounds and c_abi_layout branches.
    let known = BTreeMap::from([("MyStruct".to_owned(), (16u64, 8u64))]);
    for name in [
        "int", "i8", "u8", "i16", "u16", "i32", "u32", "Fd", "i64", "u64", "isize", "usize",
    ] {
        let (lo, hi) = fixed_int_bounds(name).ok_or(name)?;
        let ty = CompatType::IntRange {
            lo,
            hi,
            c_width: (name != "int").then(|| name.to_owned()),
        };
        assert!(!ty.display_str().is_empty());
        assert!(ty.c_abi_layout(&known).is_some());
    }
    assert!(fixed_int_bounds("bogus").is_none());
    let r_open_lo = CompatType::IntRange {
        lo: Some(5),
        hi: None,
        c_width: None,
    };
    let r_open_hi = CompatType::IntRange {
        lo: None,
        hi: Some(5),
        c_width: None,
    };
    let r_unb = CompatType::IntRange {
        lo: None,
        hi: None,
        c_width: Some("custom".to_owned()),
    };
    assert_eq!(r_open_lo.display_str(), "int[5..]");
    assert_eq!(r_open_hi.display_str(), "int[..=5]");
    assert_eq!(r_unb.c_abi_layout(&known), Some((8, 8)));

    // Named, Unit, Ptr, Array, Tuple, Record, Fn, Union display_str + c_abi_layout + subtype.
    for n in ["bool", "f16", "bf16", "f32", "f64", "Unit", "MyStruct"] {
        assert!(
            CompatType::Named(n.to_owned())
                .c_abi_layout(&known)
                .is_some()
        );
    }
    assert_eq!(CompatType::Unit.display_str(), "()");
    assert_eq!(CompatType::Unit.c_abi_layout(&known), Some((0, 1)));
    let ptr = CompatType::Ptr(Box::new(CompatType::Named("u8".to_owned())));
    assert_eq!(ptr.display_str(), "Ptr(u8)");
    assert_eq!(ptr.c_abi_layout(&known), Some((8, 8)));
    let arr_fix = CompatType::Array {
        elem: Box::new(CompatType::Named("f32".to_owned())),
        len: Some(4),
    };
    let arr_dyn = CompatType::Array {
        elem: Box::new(CompatType::Named("f32".to_owned())),
        len: None,
    };
    assert_eq!(arr_fix.display_str(), "[f32; 4]");
    assert_eq!(arr_dyn.display_str(), "[f32]");
    assert_eq!(arr_fix.c_abi_layout(&known), Some((16, 4)));
    assert_eq!(arr_dyn.c_abi_layout(&known), None);
    assert!(compat_is_subtype(&arr_fix, &arr_dyn));
    assert!(!compat_is_subtype(&arr_dyn, &arr_fix));

    let tup = CompatType::Tuple(vec![CompatType::Unit, CompatType::Named("bool".to_owned())]);
    assert_eq!(tup.display_str(), "((), bool)");
    assert_eq!(tup.c_abi_layout(&known), None);
    assert!(compat_is_subtype(&tup, &tup));
    let rec1 = CompatType::Record(BTreeMap::from([
        (
            "a".to_owned(),
            CompatType::IntRange {
                lo: Some(0),
                hi: Some(5),
                c_width: None,
            },
        ),
        ("b".to_owned(), CompatType::Named("bool".to_owned())),
    ]));
    let rec2 = CompatType::Record(BTreeMap::from([(
        "a".to_owned(),
        CompatType::IntRange {
            lo: Some(0),
            hi: Some(10),
            c_width: None,
        },
    )]));
    assert!(rec1.display_str().contains("a: int[0..=5]"));
    assert!(compat_is_subtype(&rec1, &rec2));
    let fn1 = CompatType::Fn {
        params: vec![CompatType::IntRange {
            lo: Some(0),
            hi: Some(100),
            c_width: None,
        }],
        ret: Box::new(CompatType::IntRange {
            lo: Some(0),
            hi: Some(10),
            c_width: None,
        }),
    };
    let fn2 = CompatType::Fn {
        params: vec![CompatType::IntRange {
            lo: Some(0),
            hi: Some(10),
            c_width: None,
        }],
        ret: Box::new(CompatType::IntRange {
            lo: Some(0),
            hi: Some(100),
            c_width: None,
        }),
    };
    assert!(fn1.display_str().contains("->"));
    assert!(compat_is_subtype(&fn1, &fn2));
    assert!(!compat_is_subtype(&fn2, &fn1));
    assert!(compat_is_subtype(
        &CompatType::Named("Never".to_owned()),
        &fn1
    ));
    assert!(compat_is_subtype(
        &fn1,
        &CompatType::Named("Any".to_owned())
    ));
    assert!(!compat_is_subtype(&r_open_lo, &r_open_hi));
    assert!(!compat_is_subtype(&r_open_hi, &r_open_lo));
    assert!(compat_is_subtype(
        &CompatType::IntRange {
            lo: None,
            hi: Some(1),
            c_width: None
        },
        &CompatType::IntRange {
            lo: None,
            hi: None,
            c_width: None
        }
    ));
    let ptr_lo = CompatType::Ptr(Box::new(CompatType::IntRange {
        lo: Some(0),
        hi: Some(5),
        c_width: None,
    }));
    let ptr_hi = CompatType::Ptr(Box::new(CompatType::IntRange {
        lo: Some(0),
        hi: Some(10),
        c_width: None,
    }));
    assert!(compat_is_subtype(&ptr_lo, &ptr_hi));
    let tup_lo = CompatType::Tuple(vec![CompatType::IntRange {
        lo: Some(0),
        hi: Some(5),
        c_width: None,
    }]);
    let tup_hi = CompatType::Tuple(vec![CompatType::IntRange {
        lo: Some(0),
        hi: Some(10),
        c_width: None,
    }]);
    assert!(compat_is_subtype(&tup_lo, &tup_hi));
    assert!(!compat_is_subtype(&tup_lo, &ptr_hi));
    let pure_atom_u = CompatType::Union {
        values: Vec::new(),
        atoms: BTreeSet::from(["ok".to_owned()]),
    };
    assert_eq!(pure_atom_u.c_abi_layout(&known), Some((4, 4)));
    let single_u = CompatType::Union {
        values: vec![CompatType::Named("f64".to_owned())],
        atoms: BTreeSet::from(["err".to_owned()]),
    };
    assert_eq!(single_u.c_abi_layout(&known), None);
    let single_val_u = CompatType::Union {
        values: vec![CompatType::Named("f64".to_owned())],
        atoms: BTreeSet::new(),
    };
    assert_eq!(single_val_u.c_abi_layout(&known), Some((8, 8)));

    // Full AST extraction + diff covering methods, @packed/@align, @export("c"), @requires,
    // all port field names, negative range bounds, generic Apply, Record, Tuple, Arrow, etc.
    let src_old = r#"
@foreign @packed(2) @align(4) struct Wire { x: u8, y: u32, arr: [u16; 2], ptr: Ptr(u8) }
@foreign @packed("bad") struct NonC { s: Utf8String }
@export("dlpack")
dl_fn(x: i32) -> i32 = x;
@export("c", name: 123)
c_bad_name(x: i32) -> i32 = x;
@foreign(123, 456)
bad_f: (x: i32) -> i32;
sig_non_arrow: int;
struct Box { a: int[0..=10], b: int = 1, w: int[0..=5], local priv_hidden: int }
_ = 1;
Box.get(x: int[-10..<10], f: int -> int, r: { k: int }, t: (int, bool), m: Map(int, int)) -> () = ();
@export("c", name: "c_add")
c_add(x: i32, y: i32) -> i64 = x + y;
@requires(Fs, "Net", #Clock, 1)
use_all_ports(m: MainArgs) -> int {
  m.stdout <- "a";
  m.fs; m.net; m.clock; m.random; m.proc; m.log; m.store; m.pmu;
  0
}
unannot_fn(x) = x;
UNANNOT_BIND = 1;
sig_unnamed: (int) -> int;
type AtomOnly = #onlyAtom;
type AtomPay = #payAtom(int);
type FRange = f64[0.0..=1.0];
type EquivA = int[0..=10];
type DropAlias = int;
interface DropIf { x: int, law l(a: int) = a == a }
DROP_VAL: int[0..=10] = 5;
NARROW_VAL: int[0..=100] = 5;
SAME_VAL: int = 1;
SHRINK_FN(a: int, b: int) -> int = a + b;
GROW_REQ(a: int) -> int = a;
struct DropStruct { x: int }
"#;
    let src_new = r#"
@foreign @packed(1) @align(8) struct Wire { x: u8, y: u32, arr: [u16; 2], ptr: Ptr(u8) }
struct Box { a: int[0..=5], c: int = 2, w: int[0..=50] }
Box.get(x: int[-10..=9], f: int -> int, r: { k: int }, t: (int, bool), m: Map(int, int)) -> () = ();
@export("c", name: "c_add_v2")
c_add(x: i32, y: i32, z: i32 = 0) -> i32 = x + y;
use_all_ports(m: MainArgs) -> int = 0;
unannot_fn(x) = x;
UNANNOT_BIND = 1;
sig_unnamed: (int) -> int;
type AtomOnly = #onlyAtom;
type AtomPay = #payAtom(int);
type FRange = f64[0.0..=1.0];
type EquivA = int[0..<11];
type AddAlias = int;
interface AddIf { y: int }
NARROW_VAL: int[0..=50] = 5;
SAME_VAL: int = 1;
ADD_VAL: int = 1;
SHRINK_FN(a: int) -> int = a;
GROW_REQ(a: int, b: int) -> int = a + b;
struct AddStruct { x: int }
"#;
    let rep = diff_compat_sources("o.zed", src_old, "n.zed", src_new, SyntaxMode::DotAssign)?;
    assert!(!rep.compatible);
    assert!(render_compat_diff_json(&rep).contains("abi-layout-drift"));
    assert!(render_compat_diff_plain(&rep).contains("BREAKING"));

    // Parse error & missing path & git spec path.
    assert!(
        diff_compat_sources(
            "bad.zed",
            "broken( = ;",
            "ok.zed",
            "f() = 1;",
            SyntaxMode::DotAssign
        )
        .is_err()
    );
    assert!(
        diff_compat_paths(
            "/nonexistent_a.zed",
            "/nonexistent_b.zed",
            SyntaxMode::DotAssign
        )
        .is_err()
    );
    let d = tmp_dir("compat_dir2")?;
    let da = d.join("a");
    let db = d.join("b");
    fs::create_dir_all(da.join("sub"))?;
    fs::create_dir_all(db.join("sub"))?;
    fs::write(da.join("only_old.zed"), "f() -> int = 1;\n")?;
    fs::write(db.join("only_new.zed"), "g() -> int = 2;\n")?;
    let dr = diff_compat_paths(
        &da.display().to_string(),
        &db.display().to_string(),
        SyntaxMode::DotAssign,
    )?;
    assert!(!dr.compatible);
    // Exercise git `<rev>:<path>` loader against committed HEAD file.
    let math_path =
        std::path::Path::new(env!("CARGO_MANIFEST_DIR")).join("../../zed/prelude/math.zed");
    let git_rep = diff_compat_paths(
        "HEAD:zed/prelude/math.zed",
        &math_path.display().to_string(),
        SyntaxMode::DotAssign,
    )?;
    assert!(git_rep.compatible);
    let _ = fs::remove_dir_all(&d);
    Ok(())
}

#[test]
fn cov_trace_replay_all_events_codec_errors_and_mock_from_log() -> TestRes {
    let mut log = ReplayLog::new().with_initial_monotonic_ns(12345);
    log.push(ReplayEvent::StdinRead {
        line: Some("hello".to_owned()),
    });
    log.push(ReplayEvent::StdoutWrite {
        bytes: b"out\n\t\"\\".to_vec(),
    });
    log.push(ReplayEvent::StderrWrite {
        bytes: b"\xab\xcd".to_vec(),
    });
    log.push(ReplayEvent::ClockNow(ClockReading {
        wall_ns: 1000,
        monotonic_ns: 200,
    }));
    log.push(ReplayEvent::FileRead {
        path: "a.txt".to_owned(),
        content: Some(b"data".to_vec()),
    });
    log.push(ReplayEvent::FileWrite {
        path: "b.txt".to_owned(),
        bytes: b"w".to_vec(),
    });
    log.push(ReplayEvent::FsDir(FsDirEvent {
        op: ReplayFsDirOp::List,
        path: ".".to_owned(),
        entries: Vec::new(),
        reason: None,
    }));
    log.push(ReplayEvent::Net(NetEvent {
        op: ReplayNetOp::TcpSend,
        addr: "127.0.0.1:80".to_owned(),
        payload: b"hi".to_vec(),
        ack: PortAck::Ok,
    }));
    log.push(ReplayEvent::Proc(ProcEvent {
        executable: "/bin/echo".to_owned(),
        args: vec!["ok".to_owned()],
        stdout: b"ok".to_vec(),
        stderr: Vec::new(),
        status: ProcStatus::Exit(ExitCode::from_u8(0)),
    }));
    log.push(ReplayEvent::Log(LogEvent {
        mode: LogMode::Precise,
        keypath: vec![1],
        rendered: "log-line".to_owned(),
        discarded: false,
    }));
    log.push(ReplayEvent::Random(RandomEvent {
        keypath: vec![1],
        draw_index: 0,
        bytes: vec![0xAA, 0xBB],
    }));
    log.push(ReplayEvent::Store(StoreEvent {
        op: ReplayStoreOp::Get,
        key: "k".to_owned(),
        generation: 1,
        row: None,
        collision: false,
    }));
    log.push(ReplayEvent::Policy(PolicyEvent {
        kind: ReplayPolicyKind::Retry,
        target: "t".to_owned(),
        clock_ns: 10,
        outcome: ReplayPolicyOutcome::Ok,
    }));
    log.push(ReplayEvent::WaveBoundary {
        stamp: ReplayWaveStamp::new(1, 2),
        input_digest: 0xDEAD,
    });
    log.push(ReplayEvent::PortError {
        op: "fs.read".to_owned(),
        target: "x".to_owned(),
        kind: 1,
        detail: "missing".to_owned(),
    });
    log.push(ReplayEvent::BudgetExceeded {
        op: "stdin".to_owned(),
        target: "".to_owned(),
        bytes: 100,
        limit: 50,
    });
    log.push(ReplayEvent::WriteError {
        op: "fs.write".to_owned(),
        target: "y".to_owned(),
        kind: 2,
        capability: "fs.write".to_owned(),
        detail: "ro".to_owned(),
        bytes: b"z".to_vec(),
    });
    log.push(ReplayEvent::PermissionError {
        op: "net".to_owned(),
        capability: "net".to_owned(),
        target: "t".to_owned(),
    });

    let trace = build_canonical_trace("main() = 1;", "a\"b\\c\nd\re\tf", "int:1", 0, &log)?;
    let jsonl = encode_trace_jsonl(&trace);
    let (dec, _) = decode_and_verify_trace_jsonl(&jsonl)?;
    assert_eq!(dec.events.len(), 18);
    assert_eq!(dec.return_surface, "a\"b\\c\nd\re\tf");

    // Exercise uppercase hex, corrupt stdout_hex/stderr_hex, whitespace/trailing comma, non-string key, unterminated escape.
    let bad_stdout = jsonl.replacen(
        "\"stdout_hex\":\"6f75740a09225c\"",
        "\"stdout_hex\":\"ZZ\"",
        1,
    );
    assert!(decode_and_verify_trace_jsonl(&bad_stdout).is_err());
    let bad_stderr = jsonl.replacen("\"stderr_hex\":\"abcd\"", "\"stderr_hex\":\"ZZ\"", 1);
    assert!(decode_and_verify_trace_jsonl(&bad_stderr).is_err());
    let upper_hex = jsonl.replacen("\"stderr_hex\":\"abcd\"", "\"stderr_hex\":\"ABCD\"", 1);
    let _ = decode_and_verify_trace_jsonl(&upper_hex);
    assert!(decode_and_verify_trace_jsonl("{ 1 : 2 }\n{}").is_err());
    assert!(decode_and_verify_trace_jsonl("{\"a\" : \"b\" , }\n{}").is_err());
    assert!(decode_and_verify_trace_jsonl("{\"a\":\"x\\\"\n{}").is_err());
    assert!(decode_and_verify_trace_jsonl("{\"a\":\"x\\").is_err());
    let bad_esc = "{\"a\":\"b\\x\"}\n{}";
    assert!(decode_and_verify_trace_jsonl(bad_esc).is_err());
    let empty_mono = build_canonical_trace("main() = 1;", "1", "int:1", 0, &ReplayLog::new())?;
    let empty_jsonl = encode_trace_jsonl(&empty_mono);
    assert!(decode_and_verify_trace_jsonl(&empty_jsonl).is_ok());

    // Exercise MockPortHost::from_replay_log across StdinRead, ClockNow, FileRead, Proc, and initial_monotonic_ns.
    let mut caps = PortCaps::stdio();
    caps.clock = true;
    caps.read_paths.insert("a.txt".to_owned());
    let mut mock = MockPortHost::from_replay_log(caps.clone(), &log);
    assert_eq!(mock.stdin_read_line()?.as_deref(), Some("hello"));
    assert_eq!(mock.clock_now()?.monotonic_ns, 200);
    assert_eq!(mock.file_read("a.txt")?, b"data");
    let mono_only = ReplayLog::new().with_initial_monotonic_ns(777);
    let m2 = MockPortHost::from_replay_log(caps, &mono_only);
    assert_eq!(m2.clock_reading().monotonic_ns, 777);

    // Fail-closed JSONL decoder negative controls.
    for bad in [
        "",
        "not-json\nnot-json",
        "{}\n{}",
        "{\"kind\":\"header\",\"schema\":\"wrong\"}\n{\"kind\":\"footer\"}",
        "{\"kind\":\"header\",\"schema\":\"zedc.trace.v1\",\"replay_log_v3_hex\":\"abc\"}\n{\"kind\":\"footer\"}",
        "{\"kind\":\"header\",\"schema\":\"zedc.trace.v1\",\"replay_log_v3_hex\":\"zz\"}\n{\"kind\":\"footer\"}",
        "{\"kind\":\"header\",\"schema\":\"zedc.trace.v1\",\"replay_log_v3_hex\":\"00\"}\n{\"kind\":\"footer\"}",
        "{\"k\"}\n{}",
        "{\"k\":\"unterminated}\n{}",
        "{\"k\":\"bad\\}\n{}",
    ] {
        assert!(
            decode_and_verify_trace_jsonl(bad).is_err(),
            "expected error for `{bad}`"
        );
    }
    let bad_root = jsonl.replacen(&trace.merkle_root, &"0".repeat(64), 1);
    assert!(decode_and_verify_trace_jsonl(&bad_root).is_err());
    let dropped_ev = format!(
        "{}\n{}",
        jsonl.lines().next().unwrap_or(""),
        jsonl.lines().last().unwrap_or("")
    );
    assert!(decode_and_verify_trace_jsonl(&dropped_ev).is_err());
    let bad_step = jsonl.replacen(&trace.events[0].step_hash, &"f".repeat(64), 1);
    assert!(decode_and_verify_trace_jsonl(&bad_step).is_err());

    // Render all divergence paths (with and without seq).
    let div_rep = TraceCheckReport {
        matched: false,
        events_verified: 1,
        live_objects: 2,
        expected_merkle_root: "a".repeat(64),
        actual_merkle_root: "b".repeat(64),
        expected_return: "int:1".to_owned(),
        actual_return: "int:2".to_owned(),
        divergences: vec![
            TraceDivergence {
                kind: "live_objects",
                seq: None,
                expected: "0".into(),
                actual: "2".into(),
            },
            TraceDivergence {
                kind: "event_count",
                seq: Some(1),
                expected: "2".into(),
                actual: "1".into(),
            },
        ],
    };
    assert!(render_trace_check_json(&div_rep).contains("\"seq\":1"));
    assert!(render_trace_check_plain(&div_rep).contains("@event#1"));

    // Event count & stderr divergence in replay_check_trace.
    let s_one = "main(m: MainArgs) -> int { m.stderr <- \"e1\"; 1 }\n";
    let s_two = "main(m: MainArgs) -> int { m.stderr <- \"e2\"; m.stdout <- \"extra\"; 1 }\n";
    let u1 = compile_source_with_mode(
        "a.zed",
        s_one,
        CompileConfig::default(),
        SyntaxMode::DotAssign,
    )?;
    let u2 = compile_source_with_mode(
        "b.zed",
        s_two,
        CompileConfig::default(),
        SyntaxMode::DotAssign,
    )?;
    let rcfg = RunConfig {
        port_caps: PortCaps::stdio(),
        ..RunConfig::default()
    };
    let t1 =
        zed_driver::record_trace_unit(&u1, s_one, &rcfg, MockPortHost::new(PortCaps::stdio()))?;
    let j1 = encode_trace_jsonl(&t1);
    let chk = replay_check_trace(&u2, s_two, &j1, &rcfg)?;
    assert!(!chk.matched);
    let _: CanonicalTrace = t1;
    Ok(())
}

#[test]
fn cov_relevant_laws_cursor_black_box_trust_box_and_ffi_refinement() -> TestRes {
    // 1. relevant_laws all branches.
    let law_src = r#"
interface Semi { combine: (int, int) -> int, law assoc(a: int, b: int, c: int) = a + (b + c) == (a + b) + c }
struct Holder { x: int[0..=10] }
Holder.eval(self_s: Semi, a: int[0..=10], xs: [int]) -> int | #divByZero {
  ok = (a == 1) && (a != 2) || false;
  v = xs[0] else #outOfBounds -> 1;
  if ok then (a + v) * 2 / 2 else #divByZero
}
@pure @idempotent @other
idem(x: int) -> int = x;
@foreign("libm.so.6", "abs")
c_abs: (i32) -> int[0..=100] | #ffiRangeError;
@foreign("libm.so.6", "labs")
c_named: (x: i32) -> i32;
io_tainted(m: MainArgs, s: int with secret(), h: int with mustConsume()) -> int {
  m.stdout <- "hi";
  m.fs;
  s + h
}
"#;
    for (tgt, want_kind) in [
        ("Holder.eval", "method"),
        ("eval", "method"),
        ("idem", "fn"),
        ("c_abs", "foreign"),
        ("c_named", "foreign"),
        ("Holder", "struct"),
        ("Semi", "interface"),
        ("io_tainted", "fn"),
        ("1 == 1 && 2 != 3", "expr"),
    ] {
        let rep = query_relevant_laws("l.zed", law_src, tgt, SyntaxMode::DotAssign)?;
        assert_eq!(rep.target_kind, want_kind);
        assert!(!render_relevant_laws(&rep, true).is_empty());
        assert!(!render_relevant_laws(&rep, false).is_empty());
    }
    assert_eq!(LawCategory::Algebraic.as_str(), "algebraic");
    assert!(query_relevant_laws("bad.zed", "f( = ;", "f", SyntaxMode::DotAssign).is_err());
    assert!(query_relevant_laws("l.zed", law_src, "+++invalid+++", SyntaxMode::DotAssign).is_err());

    // 2. AstCursor & ValueCursor all navigation methods.
    let cur_src = r#"
local priv_fn() -> int = 1;
@pure
pub_fn(a: int) -> int = a;
unannot_fn(x) = x;
struct S { pub_f: int, local priv_f: int }
S.m(x: int) -> int = x;
interface I { op: int -> int, law id(x: int) = x == x }
type T = int;
V: int = 1;
V2 = 2;
"#;
    let c_pub = AstCursor::from_source(cur_src, SyntaxMode::DotAssign)?;
    let c_all = AstCursor::from_source_with_visibility(cur_src, SyntaxMode::DotAssign, true)?;
    assert!(c_all.node_count() > c_pub.node_count());
    assert!(c_pub.child_count() >= 5);
    assert!(c_pub.parent().is_none());
    let first = c_pub.enter_child(0).ok_or("first child")?;
    let second = first.next_sibling().ok_or("next sibling")?;
    assert_eq!(
        second.prev_sibling().map(|c| c.current().name.clone()),
        Some(first.current().name.clone())
    );
    assert!(first.prev_sibling().is_none());
    assert_eq!(first.parent().map(|c| c.depth()), Some(0));
    assert!(!c_pub.find_all("law").is_empty());
    assert!(AstCursor::from_source("broken( = ;", SyntaxMode::DotAssign).is_err());

    let mut interner = Interner::new();
    let k_a = interner.intern("a");
    let k_b = interner.intern("b");
    let tup_val = Value::Tuple(vec![Value::Int(Int::from(10)), Value::Int(Int::from(20))]);
    let atom_val = Value::Atom {
        name: k_a,
        payload: vec![Value::Int(Int::from(99))],
    };
    let vc_plain = ValueCursor::new(tup_val.clone());
    assert!(vc_plain.visible_fields(&interner).is_empty());
    assert!(vc_plain.parent().is_none());
    assert!(vc_plain.enter_field(&interner, "a").is_none());
    assert!(
        vc_plain
            .enter_field(&interner, "uninterned_missing")
            .is_none()
    );
    assert!(vc_plain.enter_payload(&interner, "a").is_none());
    let vc_idx = vc_plain.enter_index(&interner, 1).ok_or("idx 1")?;
    assert_eq!(vc_idx.path(), &[ValuePathStep::Index(1)]);
    assert_eq!(vc_idx.current(&interner), Some(&Value::Int(Int::from(20))));
    assert!(vc_plain.enter_index(&interner, 99).is_none());
    let vc_atom = ValueCursor::new(atom_val);
    let vc_pay = vc_atom
        .enter_payload(&interner, "a")
        .ok_or("atom payload")?;
    assert_eq!(vc_pay.current(&interner), Some(&Value::Int(Int::from(99))));
    assert!(vc_atom.enter_payload(&interner, "b").is_none());
    let vc_empty_atom = ValueCursor::new(Value::Atom {
        name: k_a,
        payload: Vec::new(),
    });
    assert!(vc_empty_atom.enter_payload(&interner, "a").is_none());
    let rec_one = Value::Record(BTreeMap::from([(k_a, Value::Int(Int::from(1)))]));
    let vc_rec = ValueCursor::new(rec_one);
    assert!(vc_rec.enter_field(&interner, "b").is_none());
    assert!(vc_rec.enter_index(&interner, 0).is_none());
    let _ = k_b;

    // 3. black_box all branches (local method inline test, local struct field, overloaded local, is_public_top_symbol).
    let bb_src = r#"
struct Boxed { pub_v: int, local secret_v: int }
local Boxed.priv_m() -> int = 1 test { Boxed(pub_v: 1, secret_v: 2) -> 1 }
Boxed.pub_m() -> int = 1 test { Boxed(pub_v: 1, secret_v: 2) -> 1 }
local priv_const = 5;
local ov_priv(x: int) -> int = x;
local ov_priv(x: bool) -> int = 1;
pub_api(x: int) -> int = x test { priv_const -> 5 }
test_field_leak() -> bool {
  inner() -> int = ov_priv(1);
  b = Boxed(pub_v: inner(), secret_v: 2);
  b.secret_v == 2
}
"#;
    let bb_unit = compile_source_with_mode(
        "bb.zed",
        bb_src,
        CompileConfig::default(),
        SyntaxMode::DotAssign,
    )?;
    let bb_rep = check_black_box_unit(&bb_unit, bb_src.len());
    assert!(!bb_rep.passed);
    assert!(bb_rep.violations.len() >= 3);
    assert!(is_public_top_symbol(
        &bb_unit,
        bb_unit.interner.get("pub_api").ok_or("sym")?
    ));
    assert!(!is_public_top_symbol(
        &bb_unit,
        bb_unit.interner.get("priv_const").ok_or("sym")?
    ));
    let _ = render_black_box_report(
        &BlackBoxReport {
            passed: true,
            violations: Vec::<BlackBoxViolation>::new(),
        },
        true,
    );

    // 4. doc_site/trust_box all branches.
    let tb_src = r#"//! Doc trust box coverage.
@foreign("libx.so")
struct FStruct { a: i32 }
@requires(Fs, "Net", #Clock)
@foreign("libx.so", "sym_x")
fx: (x: i32) -> i32;
/// Uses everything.
@cryptosafe
@foreign
@requires(Clock, "Net", 1)
fn_all(m: MainArgs) -> int | #boom {
  m.stdout <- "ok";
  m.fs;
  if fx(1) > 0 then 1 else #boom
}
"#;
    let dm = extract_doc_module_source("p", "m", "m.zed", tb_src, DocSiteConfig::default())?;
    assert!(!dm.trust_boundary.is_pure_closed());
    assert!(DocTrustBoundary::default().is_pure_closed());
    let mut html = String::new();
    render_trust_boundary_html(&mut html, "m", &dm.trust_boundary);
    render_trust_boundary_markdown(&mut html, "m", &dm.trust_boundary);
    assert!(render_module_markdown(&dm).contains("Trust-Boundary Summary"));

    // 5. FFI return refinement across ALL integer widths + ZIR hashing + ZFFI codec + wire audit errors!
    let mut b = ModuleBuilder::new();
    let (fid, rid, _) = b.begin_function(
        zed_intern::SymId(0),
        &[],
        false,
        zed_span::Span::synthetic(),
    )?;
    let (_, v) = b.emit_const(
        rid,
        zed_zir::ConstVal::Unit,
        EdgeFact::typed(ZirType::Unit),
        zed_span::Span::synthetic(),
    )?;
    b.set_region_results(rid, &[v])?;
    let imp = ZirForeignImport {
        func: fid,
        library: "m".to_owned(),
        symbol: "s".to_owned(),
        isolated: false,
        commutes_all: false,
        params: vec![],
        param_consumes: vec![],
        ret: ZirFfiPrim::I64,
        ret_must_consume: false,
        release_symbol: None,
        lost_atom: 1,
        signal_atom: u32::MAX,
        exit_atom: u32::MAX,
        none_atom: u32::MAX,
        ret_refinement: Some(ZirFfiRetRefinement {
            min: Some(0),
            max: Some(100),
            non_empty: true,
            fail_atom: 7,
        }),
    };
    b.record_foreign_import(imp.clone());
    let zmod = b.finish();
    let mut zint = Interner::new();
    let _ = alpha_hash_module(&zmod, &zint)?;
    let _ = zint.intern("a");

    for prim in [
        ZirFfiPrim::I8,
        ZirFfiPrim::U8,
        ZirFfiPrim::I16,
        ZirFfiPrim::U16,
        ZirFfiPrim::I32,
        ZirFfiPrim::U32,
        ZirFfiPrim::I64,
        ZirFfiPrim::U64,
        ZirFfiPrim::ISize,
        ZirFfiPrim::USize,
        ZirFfiPrim::Ptr,
        ZirFfiPrim::Void,
    ] {
        let mut i2 = imp.clone();
        i2.ret = prim;
        let bytes = encode_ffi_desc(&i2)?;
        let dec = decode_ffi_desc(&bytes).ok_or("decode")?;
        if prim == ZirFfiPrim::Ptr {
            assert_eq!(check_ffi_ret_refinement(&dec, 0), Some(7));
            assert_eq!(check_ffi_ret_refinement(&dec, 16), None);
        } else if prim == ZirFfiPrim::Void {
            assert_eq!(check_ffi_ret_refinement(&dec, 0), None);
        } else {
            assert_eq!(check_ffi_ret_refinement(&dec, 0), Some(7)); // non_empty catches 0
            assert_eq!(check_ffi_ret_refinement(&dec, 50), None);
            assert_eq!(check_ffi_ret_refinement(&dec, 200), Some(7));
        }
        // Truncated trailer fails closed!
        assert!(decode_ffi_desc(&bytes[..bytes.len() - 5]).is_none());
    }
    // Fail atom fallback (`u32::MAX` -> `lost_atom` -> `TYPE_MISMATCH`).
    let mut i_fb = imp.clone();
    i_fb.ret_refinement = Some(ZirFfiRetRefinement {
        min: Some(1),
        max: None,
        non_empty: false,
        fail_atom: u32::MAX,
    });
    let d_fb1 = decode_ffi_desc(&encode_ffi_desc(&i_fb)?).ok_or("fb1")?;
    assert_eq!(check_ffi_ret_refinement(&d_fb1, 0), Some(1));
    i_fb.lost_atom = u32::MAX;
    let d_fb2 = decode_ffi_desc(&encode_ffi_desc(&i_fb)?).ok_or("fb2")?;
    assert!(check_ffi_ret_refinement(&d_fb2, 0).is_some());

    // Negative & edge compile controls in zed-check/src/ffi/wire.rs (negative bounds, exclusive, open lo/hi, #lost fallback, Ptr|#empty live call, non-int range, multi-payload).
    for (tag, bad_ffi) in [
        (
            "neg_ok",
            "@foreign(\"libm.so.6\", \"a\")\na: (x: i32) -> int[-10..<10] | #err;\nmain() -> int = match a(1) { #err -> 0, v -> v };\n",
        ),
        (
            "open_bounds",
            "@foreign(\"libm.so.6\", \"lo\")\nlo: (x: i32) -> int[1..] | #lost;\nmain() -> int = match lo(1) { #lost -> 0, v -> v };\n",
        ),
        (
            "ptr_empty",
            "@foreign(\"libm.so.6\", \"b\")\nb: (x: i32) -> Ptr(u8) | #empty | #lost;\nmain() -> int = match b(1) { #empty -> 0, #lost -> 1, _ -> 2 };\n",
        ),
        (
            "bad_base",
            "@foreign(\"libm.so.6\", \"c\")\nc: (x: i32) -> f64[0.0..=1.0] | #err;\nmain() -> int = 0;\n",
        ),
        (
            "multi_pay",
            "@foreign(\"libm.so.6\", \"d\")\nd: (x: i32) -> int[0..=10] | i32 | #err;\nmain() -> int = 0;\n",
        ),
        (
            "non_const",
            "K = 10;\n@foreign(\"libm.so.6\", \"e\")\ne: (x: i32) -> int[0..=K] | #err;\nmain() -> int = 0;\n",
        ),
    ] {
        let u = compile_source_with_mode(
            tag,
            bad_ffi,
            CompileConfig::default(),
            SyntaxMode::DotAssign,
        )?;
        if matches!(tag, "neg_ok" | "open_bounds" | "ptr_empty") {
            assert!(
                !u.has_errors(),
                "{tag} unexpected errors: {:?}",
                u.diagnostics
            );
        } else {
            assert!(u.has_errors(), "{tag} expected compile error");
        }
    }
    Ok(())
}
