//! Wave S2 v2 targeted coverage tests closing remaining branches in
//! `rt_symbols.rs`, `ssa_prim_f64.rs`, `ssa_prim_small_int.rs`,
//! `obj_emit_main.rs`, and `rt_cli.rs` to >= 95.00% unrounded R/F/L.

use cranelift_codegen::ir::{Function, InstBuilder, types};
use cranelift_frontend::{FunctionBuilder, FunctionBuilderContext};
use cranelift_module::{Linkage, Module, default_libcall_names};
use cranelift_object::{ObjectBuilder, ObjectModule};
use zed_ds::DenseMap;
use zed_hash::FastHashMap;
use zed_intern::Interner;
use zed_num::Int;
use zed_rt::port_net::{HostPattern, NetGrant, PortRange};
use zed_rt::{PortCaps, RtContext, Word};
use zed_span::Span;
use zed_zir::{
    ConstVal, DomainSummary, EdgeFact, IntInterval, ModuleBuilder, ParamSpec, PortOp, PrimOp,
    ValueId, ZirModule, ZirType, plan_module_rc,
};

use crate::OptLevel;
use crate::abi_map::{
    AtomTable, ConstBlobPool, SsaVal,
    ValRepr::{BoxedWord as BW, UnboxedBool as UB, UnboxedF64 as UF},
    make_sig,
};
use crate::obj_emit::{AotConfig, AotOutputMode, emit_module_object};
use crate::proof_opts::analyze_module_opts;
use crate::rt_cli::{AotCliSpec, build_argv_array, build_main_args_record, run_aot_entry};
use crate::rt_symbols::declare_rt_symbols;
use crate::ssa_ctrl::ssa_lower_par_bool::ParBoolLowerState;
use crate::ssa_ctrl_branch::FuncValMap;
use crate::ssa_lower::{FuncLowerCtx, LowerModuleCtx};
use crate::ssa_lower_ext::LowerExtState;
use crate::ssa_lower_fuel::ledger::FuelRcLedger;
use crate::ssa_prim_f64::{
    emit_word_cast_to_f64 as cast_f64, try_emit_boxed_f64_fast as f64_fast,
    try_emit_boxed_f64_unary_fast as f64_un, try_emit_boxed_word_pair as word_pair,
};
use crate::ssa_prim_small_int::try_emit_word_small_int_binop_with_inputs as small_bin;
use crate::ssa_share::ShareLowerIndex;
use crate::ssa_slp::ModuleSlpState;

fn with_obj_fl<F>(zir: &ZirModule, rc: &zed_zir::ModuleRcPlan, f: F)
where
    F: FnOnce(&mut FuncLowerCtx<'_, '_, ObjectModule>),
{
    let isa = crate::host_isa(OptLevel::Speed).expect("isa");
    let ob = ObjectBuilder::new(isa, "wave_s2_cov", default_libcall_names()).expect("ob");
    let mut obj = ObjectModule::new(ob);
    let opt = analyze_module_opts(zir, rc, true);
    let rt = declare_rt_symbols(&mut obj).expect("rt");
    let share = ShareLowerIndex::build(zir, None, false).expect("share");
    let mut mctx = LowerModuleCtx {
        zir,
        rc,
        opt: &opt,
        share,
        clif: &mut obj,
        rt,
        atoms: AtomTable::default(),
        atoms_ptr: 0,
        atoms_data: None,
        funcs: DenseMap::new(),
        rest_funcs: FastHashMap::default(),
        lambdas: FastHashMap::default(),
        blobs: ConstBlobPool::default(),
        names: None,
        record_debug: false,
        span_table: Vec::new(),
        debug_funcs: Vec::new(),
        val_uses: crate::proof_opts::count_value_uses(zir),
        clif_dump: None,
        inspect_capture: None,
        tail_calls_lowered: 0,
        loop_gen_thetas_lowered: 0,
        linalg_kernels_lowered: 0,
        val_map_scratch: FuncValMap::with_len(zir.values.len()),
        ext: LowerExtState::default(),
        par_bool: ParBoolLowerState::default(),
        slp: ModuleSlpState::new(zir, true, None),
        wavefront_2d_families: FastHashMap::default(),
        ct_rc_scopes: crate::ssa_flat_mut::CtRcScopeIndex::default(),
    };
    let mut func = Function::new();
    let mut fb_ctx = FunctionBuilderContext::new();
    let mut builder = FunctionBuilder::new(&mut func, &mut fb_ctx);
    let entry = builder.create_block();
    builder.switch_to_block(entry);
    builder.seal_block(entry);
    let ctx_val = builder.ins().iconst(types::I64, 0);
    let mut fl = FuncLowerCtx {
        mctx: &mut mctx,
        builder,
        ctx_val,
        val_map: FuncValMap::with_len(zir.values.len()),
        tail_loop: None,
        restitute_mask: None,
        rc_ledger: FuelRcLedger::default(),
    };
    f(&mut fl);
}

#[test]
fn declare_rt_symbols_propagates_all_submodule_signature_conflicts() {
    let submod_syms = [
        "zed_rt_inc_rc",
        "zed_rt_port_stdout_write",
        "zed_jit_pvec_push_owned",
        "zed_jit_seq_make_owned",
        "zed_rt_keypath_show",
        "zed_jit_str_from_codepoint_owned",
        "zed_rt_par_fold_seq_canonical",
        "zed_rt_pmu_open",
        "zed_rt_reactive_lut_index",
        "zed_rt_dbsp_apply",
        "zed_rt_memo_scope_enter",
        "zed_rt_rpc_frame_encode",
        "zed_rt_resource_acquire",
        "zed_rt_frame_ring_new",
        "zed_rt_compile_bind",
        "zed_jit_linalg_dyn_f64",
        "zed_rt_math_exp_f64",
        "zed_jit_tuple_pair_new_owned",
        "zed_jit_prim_str_concat",
    ];
    for sym in submod_syms {
        let isa = crate::host_isa(OptLevel::Fast).expect("isa");
        let ob = ObjectBuilder::new(isa, "rt_sym_err", default_libcall_names()).expect("ob");
        let mut obj = ObjectModule::new(ob);
        let bad_sig = make_sig(&obj, &[], &[]);
        obj.declare_function(sym, Linkage::Import, &bad_sig)
            .expect("predeclare conflict");
        assert!(
            declare_rt_symbols(&mut obj).is_err(),
            "expected signature conflict for {sym}"
        );
    }
}

#[test]
fn ssa_prim_f64_and_small_int_direct_paths_cover_all_branches() {
    let mut intr = Interner::new();
    let mut b = ModuleBuilder::new();
    let sp = Span::synthetic();
    let f64_fact = EdgeFact::typed(ZirType::F64);
    let int_fact = EdgeFact::typed(ZirType::Int).with_domain(DomainSummary::from_interval(
        IntInterval::closed(Int::from(0), Int::from(100)),
    ));
    let (fid, rid, ps) = b
        .begin_function(
            intr.intern("f64_small_cov"),
            &[ParamSpec::new(f64_fact), ParamSpec::new(int_fact)],
            true,
            sp,
        )
        .expect("fn");
    b.set_entry(fid);
    b.set_region_results(rid, &[ps[0]]).expect("res");
    let zir = b.finish();
    let rc = plan_module_rc(&zir).expect("rc");
    let (f64_vid, int_vid): (ValueId, ValueId) = (ps[0], ps[1]);

    with_obj_fl(&zir, &rc, |fl| {
        use PrimOp as P;
        let ta = fl.builder.ins().iconst(types::I64, 0);
        let pa = fl.builder.ins().iconst(types::I64, 7);
        let tb = fl.builder.ins().iconst(types::I64, 0);
        let pb = fl.builder.ins().iconst(types::I64, 3);
        let fa = fl.builder.ins().f64const(1.5);
        let fb = fl.builder.ins().f64const(2.5);
        let (wa, wb) = (SsaVal::Word(ta, pa), SsaVal::Word(tb, pb));
        let (va_f, vb_f) = (SsaVal::F64(fa), SsaVal::F64(fb));
        let (va_i, vb_i) = (SsaVal::I64(pa), SsaVal::I64(pb));
        let f_in = [f64_vid, f64_vid];
        let i_in = [int_vid, int_vid];

        assert!(word_pair(fl, P::Add, &f_in, wa, wb, BW, 1).is_none());
        assert!(word_pair(fl, P::Add, &f_in, wa, wb, UF, 0).is_some());
        assert!(word_pair(fl, P::Add, &i_in, wa, wb, BW, 0).is_some());

        for &(lhs, rhs) in &[(wa, vb_f), (va_f, wb), (wa, wb)] {
            for op in [P::Add, P::Sub, P::Mul, P::Div] {
                for out_r in [UF, BW] {
                    assert!(f64_fast(fl, op, &f_in, lhs, rhs, out_r).is_some());
                }
            }
            for op in [P::Eq, P::Ne, P::Lt, P::Le, P::Gt, P::Ge] {
                for out_r in [UB, BW] {
                    assert!(f64_fast(fl, op, &f_in, lhs, rhs, out_r).is_some());
                }
            }
        }
        assert!(f64_fast(fl, P::Pow, &f_in, wa, vb_f, BW).is_none());
        assert!(f64_fast(fl, P::Add, &i_in, va_i, vb_i, BW).is_none());

        for op in [P::Neg, P::Abs] {
            for out_r in [UF, BW] {
                assert!(f64_un(fl, op, &[f64_vid], wa, out_r).is_some());
            }
        }
        assert!(f64_un(fl, P::Neg, &[f64_vid], va_f, UF).is_none());
        assert!(f64_un(fl, P::Not, &[int_vid], wa, BW).is_none());
        let cast_sym = fl.mctx.rt.str_ops.cast_to_f64;
        let _ = cast_f64(fl, cast_sym, ta, pa, UF);
        let _ = cast_f64(fl, cast_sym, ta, pa, BW);

        for op in [P::BitAnd, P::BitOr, P::BitXor, P::Shl, P::Shr] {
            assert!(small_bin(fl, op, &i_in, &[wa, wb], BW, 0).is_some());
        }
        assert!(small_bin(fl, P::Add, &i_in, &[va_i, vb_i], BW, 0).is_some());
        assert!(small_bin(fl, P::Add, &f_in, &[va_f, vb_f], BW, 0).is_none());
    });
}

#[test]
fn obj_emit_main_covers_stdout_imm_dwarf_bytes_const_and_unencodable_caps() {
    let sp = Span::synthetic();
    let mut intr = Interner::new();
    let stdout_sym = intr.intern("stdout");
    let mut b = ModuleBuilder::new();
    let st_fact = EdgeFact::typed(ZirType::State(stdout_sym));
    let (fid, rid, ps) = b
        .begin_function(
            intr.intern("main"),
            &[ParamSpec::new(st_fact.clone())],
            true,
            sp,
        )
        .expect("fn");
    b.set_entry(fid);
    let (_, msg) = b
        .emit_const(
            rid,
            ConstVal::Str("hi".into()),
            EdgeFact::typed(ZirType::Str),
            sp,
        )
        .expect("str");
    let (_, st_outs) = b
        .emit_port_call(rid, stdout_sym, PortOp::Push, &[ps[0], msg], &[st_fact], sp)
        .expect("port");
    let (_, ret) = b
        .emit_const(
            rid,
            ConstVal::Int(Int::from(0)),
            EdgeFact::typed(ZirType::Int),
            sp,
        )
        .expect("ret");
    b.set_region_results(rid, &[ret, st_outs[0]]).expect("res");
    let zir = b.finish();
    let rc = plan_module_rc(&zir).expect("rc");

    let cfg_stdout = AotConfig {
        opt_level: OptLevel::Fast,
        emit_dwarf: true,
        output_mode: AotOutputMode::Silent,
        port_caps: PortCaps {
            stdout: true,
            ..PortCaps::deny_all()
        },
        ..AotConfig::default()
    };
    let obj = emit_module_object(&zir, &rc, None, Some(&intr), &cfg_stdout).expect("stdout_imm");
    assert!(!obj.bytes.is_empty());

    let emit_caps = |caps: PortCaps, intr: &Interner| {
        let cfg = AotConfig {
            port_caps: caps,
            ..AotConfig::default()
        };
        emit_module_object(&zir, &rc, None, Some(intr), &cfg)
    };
    let mut bad_net = PortCaps::deny_all();
    bad_net.net_connect.insert(NetGrant {
        host: HostPattern::exact_host("example.com").expect("host"),
        ports: PortRange { start: 90, end: 80 },
    });
    assert!(matches!(
        emit_module_object(
            &zir,
            &rc,
            None,
            Some(&intr),
            &AotConfig {
                port_caps: bad_net,
                ..AotConfig::default()
            }
        ),
        Err(crate::CodegenError::UnencodableCaps)
    ));

    let mut bad_str = PortCaps::deny_all();
    bad_str.read_paths.insert(String::new());
    assert!(matches!(
        emit_module_object(
            &zir,
            &rc,
            None,
            Some(&intr),
            &AotConfig {
                port_caps: bad_str,
                ..AotConfig::default()
            }
        ),
        Err(crate::CodegenError::UnencodableCaps)
    ));

    let mut b2 = ModuleBuilder::new();
    let (fid2, rid2, _) = b2
        .begin_function(intr.intern("bytes_main"), &[], true, sp)
        .expect("fn2");
    b2.set_entry(fid2);
    let (_, bv) = b2
        .emit_const(
            rid2,
            ConstVal::Bytes(vec![1, 2, 3]),
            EdgeFact::typed(ZirType::Bytes),
            sp,
        )
        .expect("bytes");
    b2.set_region_results(rid2, &[bv]).expect("res2");
    let zir2 = b2.finish();
    let rc2 = plan_module_rc(&zir2).expect("rc2");
    let obj2 =
        emit_module_object(&zir2, &rc2, None, Some(&intr), &AotConfig::default()).expect("bytes");
    assert!(!obj2.bytes.is_empty());

    // 4. Non-stdout PortCall (stdin) exercises uses_ports && !ports_stdout_stderr_only paths.
    let stdin_sym = intr.intern("stdin");
    let mut b3 = ModuleBuilder::new();
    let st_in_f = EdgeFact::typed(ZirType::State(stdin_sym));
    let (fid3, rid3, ps3) = b3
        .begin_function(
            intr.intern("stdin_main"),
            &[ParamSpec::new(st_in_f.clone())],
            true,
            sp,
        )
        .expect("fn3");
    b3.set_entry(fid3);
    let (_, m3) = b3
        .emit_const(
            rid3,
            ConstVal::Str("x".into()),
            EdgeFact::typed(ZirType::Str),
            sp,
        )
        .expect("m3");
    let (_, outs3) = b3
        .emit_port_call(rid3, stdin_sym, PortOp::Push, &[ps3[0], m3], &[st_in_f], sp)
        .expect("pull");
    let (_, ret3) = b3
        .emit_const(
            rid3,
            ConstVal::Int(Int::from(0)),
            EdgeFact::typed(ZirType::Int),
            sp,
        )
        .expect("r3");
    b3.set_region_results(rid3, &[ret3, outs3[0]])
        .expect("res3");
    let zir3 = b3.finish();
    let rc3 = plan_module_rc(&zir3).expect("rc3");
    for caps in [
        PortCaps {
            stdin: true,
            log: true,
            ..PortCaps::deny_all()
        },
        PortCaps {
            stdin: true,
            ..PortCaps::deny_all()
        },
        PortCaps {
            stdout: true,
            ..PortCaps::deny_all()
        },
    ] {
        let cfg = AotConfig {
            port_caps: caps,
            ..AotConfig::default()
        };
        assert!(
            !emit_module_object(&zir3, &rc3, None, Some(&intr), &cfg)
                .expect("stdin")
                .bytes
                .is_empty()
        );
    }

    // 5. proc_spawn empty executable & empty allowed_env hit UnencodableCaps branches.
    for (exe, env) in [("", None), ("/bin/echo", Some(""))] {
        let mut c = PortCaps::deny_all();
        c.proc_spawn.insert(zed_rt::port_proc::ProcGrant {
            executable: exe.into(),
            allowed_env: env.into_iter().map(str::to_owned).collect(),
        });
        assert!(matches!(
            emit_caps(c, &intr),
            Err(crate::CodegenError::UnencodableCaps)
        ));
    }
}

#[expect(
    unsafe_code,
    reason = "testing rt_cli C-ABI entrypoints and OOM cleanup"
)]
#[test]
fn rt_cli_covers_unsorted_fields_oom_and_grant_table_entry() {
    let mut ctx = RtContext::with_limits(64, u64::MAX);
    let spec_unsorted = AotCliSpec {
        entry_arity: 1,
        param0_owned: 1,
        args_sym: 50,
        env_sym: 40,
        stdin_sym: 30,
        stdout_sym: 20,
        stderr_sym: 10,
        reserved: 0,
    };
    // SAFETY: `ctx` holds a valid live heap for allocating the MainArgs record.
    let rec = unsafe { build_main_args_record(&mut ctx, &spec_unsorted, &[b"a"]) }.expect("rec");
    // SAFETY: `rec` is an owned live Word allocated on `ctx.heap` above.
    let _ = unsafe { ctx.heap.dec_rc(rec) };
    assert_eq!(ctx.heap.live_objects(), 0);

    let mut tight = RtContext::with_limits(64, 80);
    let long = vec![b'x'; 256];
    // SAFETY: `tight` holds a valid live heap with a tight memory budget.
    let oom = unsafe { build_argv_array(&mut tight, &[b"ok", long.as_slice()]) };
    assert_eq!(oom, Err(2));
    assert_eq!(tight.heap.live_objects(), 0);

    #[repr(C)]
    struct SpecWithGrants<const N: usize> {
        spec: AotCliSpec,
        grants: [u8; N],
    }
    unsafe extern "C" fn ret_unit(_ctx: *mut RtContext, _args: *const Word, _len: usize) -> Word {
        Word::unit()
    }

    let mut valid_grants = [0u8; 25];
    valid_grants[0] = b'M';
    valid_grants[1..9].copy_from_slice(&1000u64.to_le_bytes());
    valid_grants[9..17].copy_from_slice(&u64::MAX.to_le_bytes());
    valid_grants[17..25].copy_from_slice(&u64::MAX.to_le_bytes());
    let valid_bundle = SpecWithGrants {
        spec: AotCliSpec {
            entry_arity: 0,
            param0_owned: 0,
            args_sym: u32::MAX,
            env_sym: u32::MAX,
            stdin_sym: u32::MAX,
            stdout_sym: u32::MAX,
            stderr_sym: u32::MAX,
            reserved: 25,
        },
        grants: valid_grants,
    };
    // SAFETY: `valid_bundle` is a repr(C) AotCliSpec followed by `reserved` valid grant bytes.
    let code_ok = unsafe {
        run_aot_entry(
            ret_unit,
            64,
            0,
            AotOutputMode::Silent as i32,
            &raw const valid_bundle.spec,
            0,
            std::ptr::null(),
        )
    };
    assert_eq!(code_ok, 0);

    let bad_bundle = SpecWithGrants {
        spec: AotCliSpec {
            reserved: 1,
            ..valid_bundle.spec
        },
        grants: [0xFF],
    };
    // SAFETY: `bad_bundle` is a repr(C) AotCliSpec followed by 1 grant byte.
    let code_err = unsafe {
        run_aot_entry(
            ret_unit,
            64,
            0,
            AotOutputMode::Silent as i32,
            &raw const bad_bundle.spec,
            0,
            std::ptr::null(),
        )
    };
    assert_eq!(code_err, 2);
}
