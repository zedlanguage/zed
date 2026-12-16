//! Unit tests for Wave S2 slim binary primitive shims, runner selection, and
//! `run_aot_stdout_imm` (`rt_arith_slim.rs`, `rt_symbols_slim.rs`, `rt_cli_pure.rs`,
//! `obj_emit_main.rs`).

use std::ptr;

use cranelift_module::Module;
use cranelift_object::{ObjectBuilder, ObjectModule};
use zed_intern::Interner;
use zed_rt::{ExitReclaimPolicy, RtContext, Word, builtin_atom};
use zed_zir::{
    EdgeFact, IdSpan, Node, NodeKind, PortOp, PrimOp, RegionId, ValueDef, ValueId, ValueOrigin,
    ZirModule, ZirType,
};

use crate::abi_map::{AtomTable, F32_OP_FLAG};
use crate::obj_emit_main::{module_ports_stdout_stderr_only, module_uses_ports};
use crate::rt_arith_slim::{
    zed_jit_prim_eq, zed_jit_prim_f64_bin, zed_jit_prim_f64_ord, zed_jit_prim_int_addsub,
    zed_jit_prim_int_divmod, zed_jit_prim_int_mul, zed_jit_prim_int_ord, zed_jit_prim_ord,
    zed_jit_prim_str_concat,
};
use crate::rt_cli::{AotCliSpec, encode_output_mode_and_reclaim};
use crate::rt_cli_pure::run_aot_stdout_imm;
use crate::rt_symbols::declare_rt_symbols;
use crate::rt_symbols_slim::{
    declare_slim_prim_rt_symbols, is_known_float_binop, is_known_int_binop, is_known_str_concat,
    select_binary_prim_callee,
};

type BinShim =
    unsafe extern "C" fn(*mut RtContext, u32, *const AtomTable, u64, u64, u64, u64) -> Word;

fn test_atoms() -> AtomTable {
    AtomTable {
        type_mismatch: 101,
        div_by_zero: 102,
        alloc_failed: 103,
        errs: 104,
        ..AtomTable::default()
    }
}

#[expect(
    unsafe_code,
    reason = "helper for calling C-ABI slim binary shims in tests"
)]
unsafe fn call_bin(
    f: BinShim,
    c: &mut RtContext,
    op: u32,
    at: &AtomTable,
    a: Word,
    b: Word,
) -> Word {
    // SAFETY: Caller supplies valid `c`, `at`, and live words `a`, `b`.
    unsafe {
        f(
            c,
            op,
            at,
            a.tag(),
            a.payload_bits(),
            b.tag(),
            b.payload_bits(),
        )
    }
}

#[test]
#[expect(unsafe_code, reason = "unit-testing C-ABI slim arithmetic shims")]
fn slim_prim_shims_cover_happy_failure_and_error_paths() {
    let mut ctx = RtContext::new(64);
    let at = test_atoms();
    let (fail_a, fail_b) = (Word::atom(500), Word::atom(501));
    let (i7, i3, i0) = (Word::int(7), Word::int(3), Word::int(0));
    let (f2, f4, fnan) = (Word::f64(2.5), Word::f64(4.0), Word::f64(f64::NAN));
    let s1 = ctx.heap.alloc_rope_str("ab").unwrap();
    let s2 = ctx.heap.alloc_rope_str("cd").unwrap();
    let tm = Word::atom(at.type_mismatch);

    // SAFETY: `ctx`, `at`, and all words are valid and live in `ctx.heap`.
    unsafe {
        let all_shims: [BinShim; 9] = [
            zed_jit_prim_str_concat,
            zed_jit_prim_int_addsub,
            zed_jit_prim_int_mul,
            zed_jit_prim_int_divmod,
            zed_jit_prim_f64_bin,
            zed_jit_prim_eq,
            zed_jit_prim_ord,
            zed_jit_prim_int_ord,
            zed_jit_prim_f64_ord,
        ];
        for f in all_shims {
            assert_eq!(
                f(ptr::null_mut(), 1, &raw const at, 0, 0, 0, 0),
                Word::atom(builtin_atom::TYPE_MISMATCH)
            );
        }
        let cat = call_bin(zed_jit_prim_str_concat, &mut ctx, 1, &at, s1, s2);
        assert_eq!(ctx.heap.rope_to_string(cat).unwrap(), "abcd");
        ctx.heap.dec_rc(cat).unwrap();
        let merged = call_bin(zed_jit_prim_str_concat, &mut ctx, 1, &at, fail_a, fail_b);
        assert!(merged.is_heap_ptr());
        ctx.heap.dec_rc(merged).unwrap();

        let cases: &[(BinShim, u32, Word, Word, Word)] = &[
            (zed_jit_prim_str_concat, 1, fail_a, s2, fail_a),
            (zed_jit_prim_str_concat, 1, i7, s2, tm),
            (zed_jit_prim_int_addsub, 1, i7, i3, Word::int(10)),
            (zed_jit_prim_int_addsub, 2, i7, i3, Word::int(4)),
            (zed_jit_prim_int_addsub, 1, i7, fail_b, fail_b),
            (zed_jit_prim_int_addsub, 1, f2, i3, tm),
            (zed_jit_prim_int_mul, 3, i7, i3, Word::int(21)),
            (zed_jit_prim_int_mul, 3, fail_a, i3, fail_a),
            (zed_jit_prim_int_mul, 3, f2, i3, tm),
            (zed_jit_prim_int_divmod, 4, i7, i3, Word::int(2)),
            (zed_jit_prim_int_divmod, 5, i7, i3, Word::int(1)),
            (
                zed_jit_prim_int_divmod,
                4,
                i7,
                i0,
                Word::atom(at.div_by_zero),
            ),
            (zed_jit_prim_int_divmod, 4, fail_a, i3, fail_a),
            (zed_jit_prim_int_divmod, 4, f2, i3, tm),
            (zed_jit_prim_f64_bin, 99, f2, f4, tm),
            (zed_jit_prim_f64_bin, 99 | F32_OP_FLAG, f2, f4, tm),
            (zed_jit_prim_f64_bin, 1, fail_a, f4, fail_a),
            (zed_jit_prim_f64_bin, 1, i7, f4, tm),
            (zed_jit_prim_eq, 9, i7, i7, Word::bool(true)),
            (zed_jit_prim_eq, 10, i7, i7, Word::bool(false)),
            (zed_jit_prim_ord, 11, i3, i7, Word::bool(true)),
            (zed_jit_prim_ord, 11, fail_a, i7, fail_a),
            (zed_jit_prim_int_ord, 99, i3, i7, tm),
            (zed_jit_prim_int_ord, 11, fail_a, i7, fail_a),
            (zed_jit_prim_int_ord, 11, f2, i7, tm),
            (zed_jit_prim_f64_ord, 99, f2, f4, tm),
            (zed_jit_prim_f64_ord, 11, fail_a, f4, fail_a),
            (zed_jit_prim_f64_ord, 11, i7, f4, tm),
        ];
        for &(f, op, a, b, exp) in cases {
            assert_eq!(call_bin(f, &mut ctx, op, &at, a, b), exp);
        }
        for (op, exp) in [(1, 6.5), (2, -1.5), (3, 10.0), (4, 0.625), (5, 2.5)] {
            assert_eq!(
                call_bin(zed_jit_prim_f64_bin, &mut ctx, op, &at, f2, f4).as_f64(),
                Some(exp)
            );
            assert_eq!(
                call_bin(
                    zed_jit_prim_f64_bin,
                    &mut ctx,
                    op | F32_OP_FLAG,
                    &at,
                    f2,
                    f4
                )
                .as_f64(),
                Some(exp)
            );
        }
        for (op, exp) in [(11, true), (12, true), (13, false), (14, false)] {
            assert_eq!(
                call_bin(zed_jit_prim_int_ord, &mut ctx, op, &at, i3, i7),
                Word::bool(exp)
            );
            assert_eq!(
                call_bin(zed_jit_prim_f64_ord, &mut ctx, op, &at, f2, f4),
                Word::bool(exp)
            );
            assert_eq!(
                call_bin(zed_jit_prim_f64_ord, &mut ctx, op, &at, fnan, f4),
                Word::bool(false)
            );
        }
        ctx.heap.dec_rc(s1).unwrap();
        ctx.heap.dec_rc(s2).unwrap();
    }
    assert_eq!(ctx.heap.live_objects(), 0);
}

fn push_typed_val(zir: &mut ZirModule, idx: u32, ty: ZirType) -> ValueId {
    let vid = zir.values.push(ValueDef {
        region: RegionId(0),
        name: None,
        origin: ValueOrigin::RegionParam {
            region: RegionId(0),
            index: idx,
        },
    });
    zir.edge_facts.push(EdgeFact::typed(ty));
    vid
}

#[test]
fn select_binary_prim_callee_and_port_analysis() {
    let mut zir = ZirModule::new();
    let v_str = push_typed_val(&mut zir, 0, ZirType::Str);
    let v_int = push_typed_val(&mut zir, 1, ZirType::Int);
    let v_f64 = push_typed_val(&mut zir, 2, ZirType::F64);
    let v_u = push_typed_val(
        &mut zir,
        3,
        ZirType::Union(vec![
            ZirType::Int,
            ZirType::Atom(Some(zed_intern::SymId(1))),
        ]),
    );
    let v_unk = push_typed_val(&mut zir, 4, ZirType::Unknown);

    assert!(is_known_str_concat(&zir, PrimOp::Add, &[v_str, v_str]));
    assert!(!is_known_str_concat(&zir, PrimOp::Sub, &[v_str, v_str]));
    assert!(is_known_int_binop(&zir, &[v_int, v_u]));
    assert!(!is_known_int_binop(&zir, &[v_int, v_unk]));
    assert!(is_known_float_binop(&zir, &[v_f64, v_f64]));

    let isa = crate::host_isa(crate::OptLevel::Fast).unwrap();
    let ob = ObjectBuilder::new(
        isa,
        "slim_sel_test",
        cranelift_module::default_libcall_names(),
    )
    .unwrap();
    let mut om = ObjectModule::new(ob);
    let rt = declare_rt_symbols(&mut om).unwrap();
    for (op, a, b, exp) in [
        (PrimOp::Eq, v_unk, v_unk, rt.slim_prim.eq),
        (PrimOp::Lt, v_int, v_int, rt.slim_prim.int_ord),
        (PrimOp::Ge, v_f64, v_f64, rt.slim_prim.f64_ord),
        (PrimOp::Gt, v_unk, v_unk, rt.slim_prim.ord),
        (PrimOp::Add, v_str, v_str, rt.slim_prim.str_concat),
        (PrimOp::Sub, v_int, v_int, rt.slim_prim.int_addsub),
        (PrimOp::Mul, v_int, v_int, rt.slim_prim.int_mul),
        (PrimOp::Div, v_int, v_int, rt.slim_prim.int_divmod),
        (PrimOp::Mul, v_f64, v_f64, rt.slim_prim.f64_bin),
        (PrimOp::Add, v_unk, v_unk, rt.prim_binary),
    ] {
        assert_eq!(select_binary_prim_callee(&rt, &zir, op, &[a, b]), exp);
    }
    let _ = om.isa();

    let mut intr = Interner::new();
    let (p_out, p_err, p_log) = (
        intr.intern("stdout"),
        intr.intern("stderr"),
        intr.intern("log"),
    );
    assert!(!module_uses_ports(&zir));
    assert!(module_ports_stdout_stderr_only(&zir, Some(&intr)));
    for port in [p_out, p_err] {
        zir.nodes.push(Node {
            region: RegionId(0),
            kind: NodeKind::PortCall {
                port,
                op: PortOp::Push,
            },
            inputs: IdSpan::EMPTY,
            outputs: IdSpan::EMPTY,
        });
    }
    assert!(module_uses_ports(&zir));
    assert!(module_ports_stdout_stderr_only(&zir, Some(&intr)));
    zir.nodes.push(Node {
        region: RegionId(0),
        kind: NodeKind::PortCall {
            port: p_log,
            op: PortOp::Push,
        },
        inputs: IdSpan::EMPTY,
        outputs: IdSpan::EMPTY,
    });
    assert!(!module_ports_stdout_stderr_only(&zir, Some(&intr)));
}

#[test]
fn declare_slim_prim_rt_symbols_propagates_signature_conflicts() {
    let bad_sig = {
        let isa = crate::host_isa(crate::OptLevel::Fast).unwrap();
        let ob = ObjectBuilder::new(isa, "sig", cranelift_module::default_libcall_names()).unwrap();
        let om = ObjectModule::new(ob);
        crate::abi_map::make_sig(&om, &[], &[])
    };
    for name in [
        "zed_jit_prim_str_concat",
        "zed_jit_prim_int_addsub",
        "zed_jit_prim_int_mul",
        "zed_jit_prim_int_divmod",
        "zed_jit_prim_f64_bin",
        "zed_jit_prim_eq",
        "zed_jit_prim_ord",
        "zed_jit_prim_int_ord",
        "zed_jit_prim_f64_ord",
    ] {
        let isa = crate::host_isa(crate::OptLevel::Fast).unwrap();
        let ob = ObjectBuilder::new(isa, "c", cranelift_module::default_libcall_names()).unwrap();
        let mut om = ObjectModule::new(ob);
        om.declare_function(name, cranelift_module::Linkage::Import, &bad_sig)
            .unwrap();
        assert!(declare_slim_prim_rt_symbols(&mut om).is_err());
    }
}

#[expect(
    unsafe_code,
    reason = "C-ABI entry stubs for run_aot_stdout_imm unit tests"
)]
unsafe extern "C" fn stub_unit(_ctx: *mut RtContext, _a: *const Word, _n: usize) -> Word {
    Word::unit()
}

#[expect(unsafe_code, reason = "C-ABI entry stub returning heap string")]
unsafe extern "C" fn stub_str(ctx: *mut RtContext, _a: *const Word, _n: usize) -> Word {
    // SAFETY: `ctx` is a valid live `RtContext`.
    unsafe { (*ctx).heap.alloc_rope_str("ok").unwrap() }
}

#[expect(unsafe_code, reason = "C-ABI entry stub returning int(0)")]
unsafe extern "C" fn stub_zero(_ctx: *mut RtContext, _a: *const Word, _n: usize) -> Word {
    Word::int(0)
}

#[expect(unsafe_code, reason = "C-ABI entry stub returning int(42)")]
unsafe extern "C" fn stub_42(_ctx: *mut RtContext, _a: *const Word, _n: usize) -> Word {
    Word::int(42)
}

#[expect(unsafe_code, reason = "C-ABI entry stub returning error atom")]
unsafe extern "C" fn stub_atom(_ctx: *mut RtContext, _a: *const Word, _n: usize) -> Word {
    Word::atom(99)
}

#[expect(unsafe_code, reason = "C-ABI entry stub consuming owned arg0")]
unsafe extern "C" fn stub_consume_arg0(ctx: *mut RtContext, args: *const Word, n: usize) -> Word {
    // SAFETY: Caller passes valid `ctx` and `n >= 1` live owned word in `args`.
    unsafe {
        if n > 0 {
            let _ = (*ctx).heap.dec_rc(*args);
        }
    }
    Word::unit()
}

#[test]
#[expect(
    unsafe_code,
    reason = "testing run_aot_stdout_imm modes, specs, and reclaim policies"
)]
fn run_aot_stdout_imm_covers_all_modes_and_specs() {
    let base = AotCliSpec {
        entry_arity: 1,
        param0_owned: 0,
        args_sym: 1,
        env_sym: 2,
        stderr_sym: 3,
        stdin_sym: 4,
        stdout_sym: 5,
        reserved: 0,
    };
    let bad = AotCliSpec {
        reserved: 1,
        ..base
    };
    let owned = AotCliSpec {
        param0_owned: 1,
        ..base
    };
    let m_s_full = encode_output_mode_and_reclaim(1, ExitReclaimPolicy::FullTeardownVerify);
    let m_s_nf = encode_output_mode_and_reclaim(1, ExitReclaimPolicy::ExitNoFreePure);
    let m_e_full = encode_output_mode_and_reclaim(2, ExitReclaimPolicy::FullTeardownVerify);
    let m_p_full = encode_output_mode_and_reclaim(0, ExitReclaimPolicy::FullTeardownVerify);
    let m_p_nf = encode_output_mode_and_reclaim(0, ExitReclaimPolicy::ExitNoFreePure);
    // SAFETY: Stub entries and specs are valid.
    unsafe {
        assert_eq!(
            run_aot_stdout_imm(stub_unit, 64, 6, m_s_full, &raw const bad, 0, ptr::null()),
            2
        );
        assert_eq!(
            run_aot_stdout_imm(stub_unit, 64, 6, m_s_full, ptr::null(), 0, ptr::null()),
            0
        );
        assert_eq!(
            run_aot_stdout_imm(stub_str, 64, 6, m_s_full, &raw const base, 0, ptr::null()),
            0
        );
        assert_eq!(
            run_aot_stdout_imm(stub_str, 64, 6, m_s_nf, &raw const base, 0, ptr::null()),
            0
        );
        assert_eq!(
            run_aot_stdout_imm(stub_unit, 64, 6, m_e_full, ptr::null(), 0, ptr::null()),
            0
        );
        assert_eq!(
            run_aot_stdout_imm(stub_42, 64, 6, m_e_full, ptr::null(), 0, ptr::null()),
            42
        );
        assert_eq!(
            run_aot_stdout_imm(stub_atom, 64, 6, m_e_full, ptr::null(), 0, ptr::null()),
            1
        );
        assert_eq!(
            run_aot_stdout_imm(stub_zero, 64, 6, m_p_full, ptr::null(), 0, ptr::null()),
            0
        );
        assert_eq!(
            run_aot_stdout_imm(stub_zero, 64, 6, m_p_nf, ptr::null(), 0, ptr::null()),
            0
        );
        assert_eq!(
            run_aot_stdout_imm(
                stub_consume_arg0,
                64,
                6,
                m_e_full,
                &raw const owned,
                0,
                ptr::null()
            ),
            0
        );
    }
}

#[path = "wave_s2_cov_tests.rs"]
mod cov_ext;
