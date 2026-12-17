//! Unit tests and live x86_64/aarch64 instruction verification for [`super`].

#![forbid(unsafe_code)]

use std::process::Command;

use zed_intern::SymId;
use zed_num::Int;
use zed_rt::{MainLimits, PortCaps};
use zed_span::Span;
use zed_zir::ffi_meta::ZirFfiPrim;
use zed_zir::{
    ConstVal, EdgeFact, ModuleBuilder, ParamSpec, PortOp, PrimOp, RegionKind, ZirCExport,
    ZirForeignImport, ZirModule, ZirType,
};

use super::{
    MAX_STATIC_PAYLOAD_BYTES, MinimalStaticPlan, STATIC_ELF_BASE_VA, StaticElfArch, StaticWrite,
    detect_minimal_static_plan, emit_minimal_static_elf,
};
use crate::abi_map::AtomTable;
use crate::obj_emit::{AotOutputMode, COMPILER_SYMBOL_DENYLIST, check_standalone_elf};

fn test_atoms() -> AtomTable {
    AtomTable {
        stdout_port: 10,
        stderr_port: 11,
        stdio_port: 12,
        log_port: 13,
        ..AtomTable::default()
    }
}

fn test_caps() -> PortCaps {
    PortCaps {
        stdout: true,
        stderr: true,
        ..PortCaps::default()
    }
}

fn build_push_module(arity: usize, pushes: &[(u32, ConstVal)], ret: ConstVal) -> ZirModule {
    let mut b = ModuleBuilder::new();
    let param_facts: Vec<ParamSpec> = (0..arity)
        .map(|_| ParamSpec::new(EdgeFact::typed(ZirType::Atom(None))))
        .collect();
    let (body, params) = b
        .create_region(RegionKind::Function, &param_facts)
        .expect("region");
    let mut cur_state = params.first().copied().unwrap_or_else(|| {
        b.emit_const(
            body,
            ConstVal::Unit,
            EdgeFact::typed(ZirType::Unit),
            Span::synthetic(),
        )
        .expect("unit")
        .1
    });
    for (port, payload) in pushes {
        let ty = match payload {
            ConstVal::Bytes(_) => ZirType::Bytes,
            ConstVal::Str(_) => ZirType::Str,
            _ => ZirType::Int,
        };
        let (_, pv) = b
            .emit_const(
                body,
                payload.clone(),
                EdgeFact::typed(ty),
                Span::synthetic(),
            )
            .expect("payload");
        let (_, outs) = b
            .emit_port_call(
                body,
                SymId(*port),
                PortOp::Push,
                &[cur_state, pv],
                &[EdgeFact::typed(ZirType::State(SymId(*port)))],
                Span::synthetic(),
            )
            .expect("port");
        cur_state = outs[0];
    }
    let rty = match ret {
        ConstVal::Unit => ZirType::Unit,
        ConstVal::Bool(_) => ZirType::Bool,
        ConstVal::Int(_) => ZirType::Int,
        ConstVal::F64(_) => ZirType::F64,
        ConstVal::Str(_) => ZirType::Str,
        ConstVal::Atom(_) => ZirType::Atom(None),
        _ => ZirType::Str,
    };
    let (_, rv) = b
        .emit_const(body, ret, EdgeFact::typed(rty), Span::synthetic())
        .expect("ret");
    if pushes.is_empty() {
        b.set_region_results(body, &[rv]).expect("res");
    } else {
        b.set_region_results(body, &[rv, cur_state]).expect("res");
    }
    let fid = b
        .add_function(SymId(1), body, true, Span::synthetic())
        .expect("fn");
    b.set_entry(fid);
    b.finish()
}

#[test]
fn detects_and_coalesces_cli_writes_and_exit_codes() {
    let atoms = test_atoms();
    let caps = test_caps();
    let limits = MainLimits::unbounded();

    let m = build_push_module(
        1,
        &[
            (10, ConstVal::Str("Hello, ".to_owned())),
            (12, ConstVal::Bytes(b"World!\n".to_vec())),
            (10, ConstVal::Str(String::new())),
            (11, ConstVal::Str("warn\n".to_owned())),
        ],
        ConstVal::Int(Int::from(42)),
    );
    let plan = detect_minimal_static_plan(&m, &atoms, &caps, &limits, AotOutputMode::PrintResult)
        .expect("certified minimal static plan");
    assert_eq!(plan.exit_code, 42);
    assert_eq!(
        plan.writes,
        vec![
            StaticWrite {
                fd: 1,
                bytes: b"Hello, World!\n".to_vec(),
            },
            StaticWrite {
                fd: 2,
                bytes: b"warn\n".to_vec(),
            },
        ]
    );

    let m_atom = build_push_module(1, &[], ConstVal::Atom(SymId(99)));
    let p_atom =
        detect_minimal_static_plan(&m_atom, &atoms, &caps, &limits, AotOutputMode::PrintResult)
            .expect("atom exit 1");
    assert_eq!(p_atom.exit_code, 1);

    let m_unit = build_push_module(1, &[], ConstVal::Unit);
    let p_unit =
        detect_minimal_static_plan(&m_unit, &atoms, &caps, &limits, AotOutputMode::PrintResult)
            .expect("unit exit 0");
    assert_eq!(p_unit.exit_code, 0);
}

#[test]
fn zero_arg_output_modes_match_aot_protocol() {
    let atoms = test_atoms();
    let caps = test_caps();
    let limits = MainLimits::unbounded();

    for (ret, expected_line) in [
        (ConstVal::Unit, "unit\n"),
        (ConstVal::Bool(true), "bool:true\n"),
        (ConstVal::Bool(false), "bool:false\n"),
        (ConstVal::Int(Int::from(-7)), "int:-7\n"),
    ] {
        let m = build_push_module(0, &[], ret);
        let p_print =
            detect_minimal_static_plan(&m, &atoms, &caps, &limits, AotOutputMode::PrintResult)
                .expect("print mode");
        assert_eq!(p_print.exit_code, 0);
        assert_eq!(
            p_print.writes,
            vec![StaticWrite {
                fd: 1,
                bytes: expected_line.as_bytes().to_vec(),
            }]
        );
        let p_silent =
            detect_minimal_static_plan(&m, &atoms, &caps, &limits, AotOutputMode::Silent)
                .expect("silent mode");
        assert!(p_silent.writes.is_empty());
        assert_eq!(p_silent.exit_code, 0);
    }

    let m_exit = build_push_module(0, &[], ConstVal::Int(Int::from(7)));
    let p_exit =
        detect_minimal_static_plan(&m_exit, &atoms, &caps, &limits, AotOutputMode::ExitCode)
            .expect("exit code mode");
    assert_eq!(p_exit.exit_code, 7);
    assert!(p_exit.writes.is_empty());

    let m_exit_unit = build_push_module(0, &[], ConstVal::Unit);
    assert_eq!(
        detect_minimal_static_plan(
            &m_exit_unit,
            &atoms,
            &caps,
            &limits,
            AotOutputMode::ExitCode
        )
        .expect("unit exit 0")
        .exit_code,
        0
    );
    let m_exit_atom = build_push_module(0, &[], ConstVal::Atom(SymId(5)));
    assert_eq!(
        detect_minimal_static_plan(
            &m_exit_atom,
            &atoms,
            &caps,
            &limits,
            AotOutputMode::ExitCode
        )
        .expect("atom exit 1")
        .exit_code,
        1
    );
}

fn assert_rejected(m: &ZirModule, atoms: &AtomTable, caps: &PortCaps, limits: &MainLimits) {
    assert!(
        detect_minimal_static_plan(m, atoms, caps, limits, AotOutputMode::PrintResult).is_none()
    );
}

#[test]
fn fail_closed_negative_controls() {
    let atoms = test_atoms();
    let caps = test_caps();
    let limits = MainLimits::unbounded();

    let no_out = PortCaps {
        stdout: false,
        stderr: true,
        ..PortCaps::default()
    };
    let m_out = build_push_module(1, &[(10, ConstVal::Str("x".to_owned()))], ConstVal::Unit);
    assert_rejected(&m_out, &atoms, &no_out, &limits);
    let no_err = PortCaps {
        stdout: true,
        stderr: false,
        ..PortCaps::default()
    };
    let m_err = build_push_module(1, &[(11, ConstVal::Str("e".to_owned()))], ConstVal::Unit);
    assert_rejected(&m_err, &atoms, &no_err, &limits);

    for bad_port in [13u32, 99u32] {
        let m_bad = build_push_module(
            1,
            &[(bad_port, ConstVal::Str("l".to_owned()))],
            ConstVal::Unit,
        );
        assert_rejected(&m_bad, &atoms, &caps, &limits);
    }

    let m_bad_payload = build_push_module(1, &[(10, ConstVal::Int(Int::from(1)))], ConstVal::Unit);
    assert_rejected(&m_bad_payload, &atoms, &caps, &limits);
    let m_arity2 = build_push_module(2, &[], ConstVal::Unit);
    assert_rejected(&m_arity2, &atoms, &caps, &limits);
    let tight = MainLimits {
        max_heap_bytes: Some(64),
        ..MainLimits::unbounded()
    };
    assert_rejected(&m_out, &atoms, &caps, &tight);

    let mut m_ffi = build_push_module(1, &[], ConstVal::Unit);
    m_ffi.foreign_imports.push(ZirForeignImport {
        func: m_ffi.entry.expect("entry"),
        library: "m".to_owned(),
        symbol: "sin".to_owned(),
        isolated: false,
        commutes_all: false,
        params: vec![ZirFfiPrim::F64],
        param_consumes: vec![false],
        ret: ZirFfiPrim::F64,
        ret_must_consume: false,
        release_symbol: None,
        lost_atom: u32::MAX,
        signal_atom: u32::MAX,
        exit_atom: u32::MAX,
        none_atom: u32::MAX,
        ret_refinement: None,
    });
    assert_rejected(&m_ffi, &atoms, &caps, &limits);

    let mut m_exp = build_push_module(1, &[], ConstVal::Unit);
    m_exp.c_exports.push(ZirCExport {
        func: m_exp.entry.expect("entry"),
        c_symbol: "zed_exp".to_owned(),
        zed_name: "exp".to_owned(),
        arena_mode: false,
    });
    assert_rejected(&m_exp, &atoms, &caps, &limits);

    let mut b = ModuleBuilder::new();
    let (body, params) = b
        .create_region(
            RegionKind::Function,
            &[ParamSpec::new(EdgeFact::typed(ZirType::Int))],
        )
        .expect("reg");
    let (_, c) = b
        .emit_const(
            body,
            ConstVal::Int(Int::from(1)),
            EdgeFact::typed(ZirType::Int),
            Span::synthetic(),
        )
        .expect("c");
    let (_, sum) = b
        .emit_prim(
            body,
            PrimOp::Add,
            &[params[0], c],
            EdgeFact::typed(ZirType::Int),
            Span::synthetic(),
        )
        .expect("add");
    b.set_region_results(body, &[sum]).expect("res");
    let fid = b
        .add_function(SymId(1), body, true, Span::synthetic())
        .expect("fn");
    b.set_entry(fid);
    let m_prim = b.finish();
    assert_rejected(&m_prim, &atoms, &caps, &limits);

    let m_str_ret = build_push_module(0, &[], ConstVal::Bytes(vec![1, 2]));
    assert_rejected(&m_str_ret, &atoms, &caps, &limits);
    let m_bool_cli = build_push_module(1, &[], ConstVal::Bool(true));
    assert_rejected(&m_bool_cli, &atoms, &caps, &limits);
    let m_oversize = build_push_module(
        1,
        &[(
            10,
            ConstVal::Bytes(vec![b'a'; MAX_STATIC_PAYLOAD_BYTES + 1]),
        )],
        ConstVal::Unit,
    );
    assert_rejected(&m_oversize, &atoms, &caps, &limits);

    let mut b2 = ModuleBuilder::new();
    let (body2, _) = b2.create_region(RegionKind::Function, &[]).expect("reg");
    let (_, v1) = b2
        .emit_const(
            body2,
            ConstVal::Unit,
            EdgeFact::typed(ZirType::Unit),
            Span::synthetic(),
        )
        .expect("v1");
    let (_, v2) = b2
        .emit_const(
            body2,
            ConstVal::Unit,
            EdgeFact::typed(ZirType::Unit),
            Span::synthetic(),
        )
        .expect("v2");
    b2.set_region_results(body2, &[v1, v2]).expect("res");
    let fid2 = b2
        .add_function(SymId(1), body2, true, Span::synthetic())
        .expect("fn");
    b2.set_entry(fid2);
    let m_multi = b2.finish();
    assert!(
        detect_minimal_static_plan(&m_multi, &atoms, &caps, &limits, AotOutputMode::Silent)
            .is_none()
    );

    let empty_mod = ZirModule::new();
    assert!(
        detect_minimal_static_plan(&empty_mod, &atoms, &caps, &limits, AotOutputMode::Silent)
            .is_none()
    );
}

#[test]
fn emits_valid_static_elf_for_x86_64_and_aarch64_and_executes_on_host() {
    let plan = MinimalStaticPlan {
        writes: vec![
            StaticWrite {
                fd: 1,
                bytes: b"Hello, World!\n".to_vec(),
            },
            StaticWrite {
                fd: 2,
                bytes: b"err-line\n".to_vec(),
            },
        ],
        exit_code: 7,
    };

    for arch in [StaticElfArch::X86_64, StaticElfArch::Aarch64] {
        let elf = emit_minimal_static_elf(&plan, arch);
        assert!(
            elf.len() < 1024,
            "expected < 1 KB static ELF, got {}",
            elf.len()
        );
        let sum = check_standalone_elf(&elf, COMPILER_SYMBOL_DENYLIST, Some(4096))
            .expect("valid standalone ELF");
        assert_eq!(sum.debug_bytes, 0);
        assert_eq!(sum.symbol_count, 0);
        assert_eq!(
            u64::from_le_bytes(elf[24..32].try_into().expect("entry")),
            STATIC_ELF_BASE_VA + 176
        );
        let empty = emit_minimal_static_elf(
            &MinimalStaticPlan {
                writes: Vec::new(),
                exit_code: 0,
            },
            arch,
        );
        assert!(empty.len() < 600);
        check_standalone_elf(&empty, COMPILER_SYMBOL_DENYLIST, Some(4096))
            .expect("valid empty static ELF");
    }
    assert!(StaticElfArch::host_linux().is_some());

    let a64 = emit_minimal_static_elf(&plan, StaticElfArch::Aarch64);
    let w_sys_write = u32::from_le_bytes(a64[176 + 16..176 + 20].try_into().expect("w"));
    assert_eq!(w_sys_write, 0xd280_0808);
    let w_svc = u32::from_le_bytes(a64[176 + 32..176 + 36].try_into().expect("w"));
    assert_eq!(w_svc, 0xd400_0001);
    let epilogue_off = 176 + 2 * 64;
    let w_exit_nr = u32::from_le_bytes(a64[epilogue_off..epilogue_off + 4].try_into().expect("w"));
    assert_eq!(w_exit_nr, 0xd280_0bc8);
    let w_exit_code = u32::from_le_bytes(
        a64[epilogue_off + 4..epilogue_off + 8]
            .try_into()
            .expect("w"),
    );
    assert_eq!(w_exit_code, 0xd280_0000 | (7 << 5));

    #[cfg(all(target_os = "linux", target_arch = "x86_64"))]
    {
        use std::os::unix::fs::PermissionsExt as _;
        let x64 = emit_minimal_static_elf(&plan, StaticElfArch::X86_64);
        let dir = std::env::temp_dir().join(format!("zed_static_elf_{}", std::process::id()));
        std::fs::create_dir_all(&dir).expect("mkdir");
        let exe = dir.join("hello_static");
        std::fs::write(&exe, &x64).expect("write exe");
        std::fs::set_permissions(&exe, std::fs::Permissions::from_mode(0o755)).expect("chmod");
        let out = Command::new(&exe).output().expect("exec static elf");
        assert_eq!(out.status.code(), Some(7));
        assert_eq!(out.stdout, b"Hello, World!\n");
        assert_eq!(out.stderr, b"err-line\n");
        let _ = std::fs::remove_dir_all(&dir);
    }
}

#[test]
fn formats_pure_ascii_str_f64_and_bigint_in_tier0_print_mode() {
    let atoms = test_atoms();
    let caps = PortCaps::default();
    let limits = MainLimits::default();
    let big =
        zed_num::Int::from(1_000_000_000_000_000_000i128).mul(&zed_num::Int::from(1_000_000i64));
    let m_big = build_push_module(0, &[], ConstVal::Int(big.clone()));
    let p_big =
        detect_minimal_static_plan(&m_big, &atoms, &caps, &limits, AotOutputMode::PrintResult)
            .expect("bigint print plan");
    assert_eq!(p_big.writes[0].bytes, format!("int:{big}\n").into_bytes());

    let f = zed_num::CanonF64::new(1.5);
    let m_f64 = build_push_module(0, &[], ConstVal::F64(f));
    let p_f64 =
        detect_minimal_static_plan(&m_f64, &atoms, &caps, &limits, AotOutputMode::PrintResult)
            .expect("f64 print plan");
    assert_eq!(
        p_f64.writes[0].bytes,
        format!("f64:0x{:016x}\n", f.to_bits()).into_bytes()
    );

    let esc = "a\\\"\t\r\n\0\x01\x1f\x7fZ".to_owned();
    let m_str = build_push_module(0, &[], ConstVal::Str(esc));
    let p_str =
        detect_minimal_static_plan(&m_str, &atoms, &caps, &limits, AotOutputMode::PrintResult)
            .expect("ascii str print plan");
    assert_eq!(
        p_str.writes[0].bytes,
        b"str:\"a\\\\\\\"\\t\\r\\n\\0\\u{1}\\u{1f}\\u{7f}Z\"\n"
    );

    let m_utf8 = build_push_module(0, &[], ConstVal::Str("caf\u{00e9}".to_owned()));
    assert!(
        detect_minimal_static_plan(&m_utf8, &atoms, &caps, &limits, AotOutputMode::PrintResult)
            .is_none()
    );
}
