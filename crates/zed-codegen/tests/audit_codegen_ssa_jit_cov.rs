//! Slice C2 (`crates/zed-codegen/src/{ssa_*,jit_*}.rs`) coverage closure suite A:
//! exercises `jit_config`, `ssa_dbsp`, `ssa_persist_store`, `ssa_rt_compile`,
//! `ssa_user_grammar`, `ssa_par_fold`, `ssa_memo`, `ssa_lower_par_bool_inline`,
//! `ssa_ports`, `ssa_ports_ext`, and `ssa_type_test`.

use std::error::Error;

use zed_codegen::strategy::TargetSpec;
use zed_codegen::{AtomTable, JitConfig, JitModule, OptLevel};
use zed_intern::{Interner, SymId};
use zed_num::Int;
use zed_rt::{RtContext, Word};
use zed_span::Span;
use zed_zir::par_fold_flags::{self, ParFoldFlags};
use zed_zir::port_ops::{
    OP_CLOCK_MONOTONIC_NS, OP_CLOCK_NOW, OP_CLOCK_WALL_NS, OP_FS_EXISTS, OP_FS_LIST, OP_FS_READ,
    OP_FS_READ_BYTES, OP_FS_WRITE, OP_FS_WRITE_BYTES, OP_LOG_WRITE, OP_NET_CLOSE,
    OP_NET_LOCAL_ADDR, OP_NET_TCP_ACCEPT, OP_NET_TCP_CONNECT, OP_NET_TCP_LISTEN, OP_NET_TCP_RECV,
    OP_NET_TCP_RECV_BYTES, OP_NET_TCP_SEND, OP_NET_TCP_SEND_BYTES, OP_NET_UDP_BIND,
    OP_NET_UDP_RECV_FROM, OP_NET_UDP_SEND_TO, OP_POLICY_BOUND_NEW, OP_POLICY_BOUND_POP,
    OP_POLICY_BOUND_PUSH, OP_POLICY_BREAKER_CALL, OP_POLICY_BREAKER_NEW, OP_POLICY_HEDGE,
    OP_POLICY_RATE_ALLOW, OP_POLICY_RATE_NEW, OP_POLICY_RETRY, OP_POLICY_TIMEOUT, OP_PROC_RUN,
    OP_STDIN_READ_BYTES, OP_STDIN_READ_LINE, OP_STORE_BEGIN, OP_STORE_COMMIT, OP_STORE_DELETE,
    OP_STORE_GEN, OP_STORE_GET, OP_STORE_NEW, OP_STORE_PUT, OP_STORE_ROLLBACK,
};
use zed_zir::{
    ConstVal, EdgeFact, FuncId, ModuleBuilder, ParBoolOp, ParamSpec, PortOp, PrimOp, RegionId,
    RegionKind, ValueId, ZirType, plan_module_rc,
};

type TestRes = Result<(), Box<dyn Error>>;

fn unk() -> EdgeFact {
    EdgeFact::unknown()
}

fn int_f() -> EdgeFact {
    EdgeFact::typed(ZirType::Int)
}

fn bool_f() -> EdgeFact {
    EdgeFact::typed(ZirType::Bool)
}

fn cfg_for(interner: &mut Interner) -> JitConfig {
    JitConfig {
        opt_level: OptLevel::Fast,
        enable_proof_opts: true,
        atoms: AtomTable::from_interner(interner),
    }
}

fn add_fn(
    b: &mut ModuleBuilder,
    sym: SymId,
    params: &[ParamSpec],
    sp: Span,
) -> Result<(FuncId, RegionId, Vec<ValueId>), Box<dyn Error>> {
    let (reg, p) = b.create_region(RegionKind::Function, params)?;
    let fid = b.add_function(sym, reg, true, sp)?;
    Ok((fid, reg, p))
}

#[test]
fn jit_config_rejects_foreign_heap_ptr_and_covers_dbsp_store_grammar() -> TestRes {
    let mut interner = Interner::new();
    let cfg = cfg_for(&mut interner);
    let sp = Span::synthetic();
    let mut b = ModuleBuilder::new();

    // 1. Identity function taking boxed word to test jit_config foreign HEAP_PTR error.
    let id_sym = interner.intern("id_word");
    let (_, id_reg, id_p) = add_fn(&mut b, id_sym, &[ParamSpec::new(unk())], sp)?;
    b.set_region_results(id_reg, &[id_p[0]])?;

    // 2. PrimOp::DbspApply (4 inputs).
    let dbsp_sym = interner.intern("dbsp_fn");
    let (_, dbsp_reg, dp) = add_fn(
        &mut b,
        dbsp_sym,
        &[
            ParamSpec::new(unk()),
            ParamSpec::new(unk()),
            ParamSpec::new(unk()),
            ParamSpec::new(unk()),
        ],
        sp,
    )?;
    let (_, dr) = b.emit_prim(dbsp_reg, PrimOp::DbspApply, &dp, unk(), sp)?;
    b.set_region_results(dbsp_reg, &[dr])?;

    // 3. PrimOp::StoreOp (2 inputs).
    let st_sym = interner.intern("store_fn");
    let (_, st_reg, stp) = add_fn(
        &mut b,
        st_sym,
        &[ParamSpec::new(unk()), ParamSpec::new(unk())],
        sp,
    )?;
    let (_, str_v) = b.emit_prim(st_reg, PrimOp::StoreOp, &stp, unk(), sp)?;
    b.set_region_results(st_reg, &[str_v])?;

    // 4. PrimOp::RtCompile (4 inputs: target, flags, opts, src).
    let rtc_sym = interner.intern("rtc_fn");
    let (_, rtc_reg, rp) = add_fn(
        &mut b,
        rtc_sym,
        &[
            ParamSpec::new(unk()),
            ParamSpec::new(unk()),
            ParamSpec::new(unk()),
            ParamSpec::new(unk()),
        ],
        sp,
    )?;
    let (_, r4) = b.emit_prim(rtc_reg, PrimOp::RtCompile, &rp, unk(), sp)?;
    b.set_region_results(rtc_reg, &[r4])?;

    // 5. PrimOp::GrammarParse (3), GrammarSerialize (3), GrammarParseRecover (4).
    for (name, op, arity) in [
        ("g_parse", PrimOp::GrammarParse, 3usize),
        ("g_ser", PrimOp::GrammarSerialize, 3usize),
        ("g_rec", PrimOp::GrammarParseRecover, 4usize),
    ] {
        let sym = interner.intern(name);
        let params: Vec<ParamSpec> = (0..arity).map(|_| ParamSpec::new(unk())).collect();
        let (_, reg, gp) = add_fn(&mut b, sym, &params, sp)?;
        let (_, gv) = b.emit_prim(reg, op, &gp, unk(), sp)?;
        b.set_region_results(reg, &[gv])?;
    }

    let m = b.finish();
    let rc = plan_module_rc(&m)?;
    let jit = JitModule::compile(&m, &rc, cfg)?;

    let mut ctx = RtContext::new(64);
    #[expect(
        unsafe_code,
        reason = "testing jit_config::validate_arg_word rejects null HEAP_PTR cleanly"
    )]
    // SAFETY: JIT code and heap words are valid in this test context.
    let null_heap = unsafe { Word::from_raw_parts(zed_rt::tag::HEAP_PTR, 0) };
    #[expect(
        unsafe_code,
        reason = "testing jit_config::validate_arg_word rejects null HEAP_PTR cleanly"
    )]
    // SAFETY: JIT code and heap words are valid in this test context.
    let err = unsafe { jit.call_by_name(id_sym, &mut ctx, &[null_heap]) };
    assert!(err.is_err(), "null HEAP_PTR must be rejected by jit_config");

    #[expect(unsafe_code, reason = "calling compiled JIT dbsp_fn with scalar words")]
    // SAFETY: JIT code and heap words are valid in this test context.
    let r = unsafe {
        jit.call_by_name(
            dbsp_sym,
            &mut ctx,
            &[Word::int(0), Word::unit(), Word::unit(), Word::unit()],
        )
    }?;
    #[expect(unsafe_code, reason = "releasing JIT return word")]
    // SAFETY: JIT code and heap words are valid in this test context.
    let _ = unsafe { ctx.heap.dec_rc(r) };
    assert_eq!(ctx.heap.live_objects(), 0);
    Ok(())
}

#[test]
fn par_fold_covers_all_carriers_policies_and_serial_mode() -> TestRes {
    let mut interner = Interner::new();
    let cfg = cfg_for(&mut interner);
    let sp = Span::synthetic();
    let mut b = ModuleBuilder::new();

    let cases: [(&str, ParFoldFlags); 6] = [
        (
            "pf_f64_comp",
            ParFoldFlags {
                op: par_fold_flags::op::ADD,
                policy: par_fold_flags::policy::COMPENSATED_F64,
                carrier: par_fold_flags::carrier::F64,
                empty_returns_atom: true,
            },
        ),
        (
            "pf_f64_exact",
            ParFoldFlags {
                op: par_fold_flags::op::ADD,
                policy: par_fold_flags::policy::EXACT_F64,
                carrier: par_fold_flags::carrier::F64,
                empty_returns_atom: true,
            },
        ),
        (
            "pf_f64_canon",
            ParFoldFlags {
                op: par_fold_flags::op::MUL,
                policy: par_fold_flags::policy::CANONICAL_TREE,
                carrier: par_fold_flags::carrier::F64,
                empty_returns_atom: false,
            },
        ),
        (
            "pf_auto_canon",
            ParFoldFlags {
                op: par_fold_flags::op::ADD,
                policy: par_fold_flags::policy::CANONICAL_TREE,
                carrier: par_fold_flags::carrier::AUTO,
                empty_returns_atom: true,
            },
        ),
        (
            "pf_int_min",
            ParFoldFlags {
                op: par_fold_flags::op::MIN,
                policy: par_fold_flags::policy::CANONICAL_TREE,
                carrier: par_fold_flags::carrier::INT,
                empty_returns_atom: true,
            },
        ),
        (
            "pf_bool_and",
            ParFoldFlags {
                op: par_fold_flags::op::AND,
                policy: par_fold_flags::policy::CANONICAL_TREE,
                carrier: par_fold_flags::carrier::BOOL,
                empty_returns_atom: true,
            },
        ),
    ];

    let mut auto_sym = interner.intern("pf_auto_canon");
    for (name, flags) in cases {
        let sym = interner.intern(name);
        if name == "pf_auto_canon" {
            auto_sym = sym;
        }
        let (_, reg, p) = add_fn(&mut b, sym, &[ParamSpec::new(unk())], sp)?;
        let (_, fv) = b.emit_const(reg, ConstVal::Int(Int::from(flags.encode())), int_f(), sp)?;
        let (_, res) = b.emit_prim(reg, PrimOp::ParFold, &[p[0], fv], unk(), sp)?;
        b.set_region_results(reg, &[res])?;
    }

    let m = b.finish();
    let rc = plan_module_rc(&m)?;

    // Multi-core compilation & execution.
    let jit_par = JitModule::compile(&m, &rc, cfg)?;
    let mut ctx = RtContext::new(64);
    #[expect(unsafe_code, reason = "allocating test array for par_fold")]
    // SAFETY: JIT code and heap words are valid in this test context.
    let arr = unsafe { ctx.heap.alloc_array(&[Word::int(3), Word::int(4)]) }?;
    #[expect(unsafe_code, reason = "calling compiled JIT pf_auto_canon")]
    // SAFETY: JIT code and heap words are valid in this test context.
    let r = unsafe { jit_par.call_by_name(auto_sym, &mut ctx, &[arr]) }?;
    assert_eq!(r, Word::int(7));
    #[expect(unsafe_code, reason = "releasing test array")]
    // SAFETY: JIT code and heap words are valid in this test context.
    let _ = unsafe { ctx.heap.dec_rc(arr) };
    assert_eq!(ctx.heap.live_objects(), 0);

    // Serial-cooperative compilation & execution.
    let serial_spec = TargetSpec::default().single_core();
    let jit_ser = JitModule::compile_for_target(&m, &rc, cfg, None, &serial_spec)?;
    #[expect(unsafe_code, reason = "allocating test array for serial par_fold")]
    // SAFETY: JIT code and heap words are valid in this test context.
    let arr2 = unsafe { ctx.heap.alloc_array(&[Word::int(10), Word::int(5)]) }?;
    #[expect(unsafe_code, reason = "calling compiled serial JIT pf_auto_canon")]
    // SAFETY: JIT code and heap words are valid in this test context.
    let r2 = unsafe { jit_ser.call_by_name(auto_sym, &mut ctx, &[arr2]) }?;
    assert_eq!(r2, Word::int(15));
    #[expect(unsafe_code, reason = "releasing serial test array")]
    // SAFETY: JIT code and heap words are valid in this test context.
    let _ = unsafe { ctx.heap.dec_rc(arr2) };
    assert_eq!(ctx.heap.live_objects(), 0);
    Ok(())
}

#[test]
fn memoized_func_covers_scope_prologue_miss_epilogue_and_hit() -> TestRes {
    let mut interner = Interner::new();
    let cfg = cfg_for(&mut interner);
    let sp = Span::synthetic();
    let mut b = ModuleBuilder::new();

    let sym = interner.intern("memo_inc");
    let (fid, reg, p) = add_fn(&mut b, sym, &[ParamSpec::new(int_f())], sp)?;
    let (_, one) = b.emit_const(reg, ConstVal::Int(Int::from(1_i64)), int_f(), sp)?;
    let (_, sum) = b.emit_prim(reg, PrimOp::Add, &[p[0], one], int_f(), sp)?;
    b.set_region_results(reg, &[sum])?;

    let mut m = b.finish();
    m.memoized_funcs.push(fid);
    let rc = plan_module_rc(&m)?;
    let jit = JitModule::compile(&m, &rc, cfg)?;

    let mut ctx = RtContext::new(64);
    #[expect(unsafe_code, reason = "calling compiled memoized JIT function")]
    // SAFETY: JIT code and heap words are valid in this test context.
    let r1 = unsafe { jit.call_by_name(sym, &mut ctx, &[Word::int(41)]) }?;
    assert_eq!(r1, Word::int(42));
    #[expect(unsafe_code, reason = "calling compiled memoized JIT function for hit")]
    // SAFETY: JIT code and heap words are valid in this test context.
    let r2 = unsafe { jit.call_by_name(sym, &mut ctx, &[Word::int(41)]) }?;
    assert_eq!(r2, Word::int(42));
    assert_eq!(ctx.heap.live_objects(), 0);
    Ok(())
}

#[test]
fn par_bool_full_scan_covers_and_or_boxed_and_unboxed() -> TestRes {
    let mut interner = Interner::new();
    let cfg = cfg_for(&mut interner);
    let sp = Span::synthetic();
    let mut b = ModuleBuilder::new();

    let mut syms = Vec::new();
    for (name, op, out_f) in [
        ("pb_and_unboxed", ParBoolOp::And, bool_f()),
        ("pb_or_unboxed", ParBoolOp::Or, bool_f()),
        ("pb_and_boxed", ParBoolOp::And, unk()),
        ("pb_or_boxed", ParBoolOp::Or, unk()),
    ] {
        let sym = interner.intern(name);
        syms.push(sym);
        let (_, root, p) = add_fn(&mut b, sym, &[ParamSpec::new(int_f())], sp)?;
        let (br0, bp0) = b.create_region(RegionKind::ParBoolBranch, &[ParamSpec::new(int_f())])?;
        let (_, z0) = b.emit_const(br0, ConstVal::Int(Int::from(0_i64)), int_f(), sp)?;
        let (_, c0) = b.emit_prim(br0, PrimOp::Gt, &[bp0[0], z0], bool_f(), sp)?;
        b.set_region_results(br0, &[c0])?;

        let (br1, bp1) = b.create_region(RegionKind::ParBoolBranch, &[ParamSpec::new(int_f())])?;
        let (_, ten) = b.emit_const(br1, ConstVal::Int(Int::from(10_i64)), int_f(), sp)?;
        let (_, c1) = b.emit_prim(br1, PrimOp::Lt, &[bp1[0], ten], bool_f(), sp)?;
        b.set_region_results(br1, &[c1])?;

        let (_, res) = b.emit_par_bool(root, op, true, &[p[0]], &[br0, br1], out_f, sp)?;
        b.set_region_results(root, &[res])?;
    }

    let m = b.finish();
    let rc = plan_module_rc(&m)?;
    let jit = JitModule::compile(&m, &rc, cfg)?;

    let mut ctx = RtContext::new(64);
    #[expect(
        unsafe_code,
        reason = "calling compiled full-scan ParBool JIT functions"
    )]
    {
        assert_eq!(
            // SAFETY: JIT code and heap words are valid in this test context.
            unsafe { jit.call_by_name(syms[0], &mut ctx, &[Word::int(5)]) }?,
            Word::bool(true)
        );
        assert_eq!(
            // SAFETY: JIT code and heap words are valid in this test context.
            unsafe { jit.call_by_name(syms[0], &mut ctx, &[Word::int(20)]) }?,
            Word::bool(false)
        );
        assert_eq!(
            // SAFETY: JIT code and heap words are valid in this test context.
            unsafe { jit.call_by_name(syms[3], &mut ctx, &[Word::int(20)]) }?,
            Word::bool(true)
        );
    }
    assert_eq!(ctx.heap.live_objects(), 0);
    Ok(())
}

#[test]
fn ports_ext_all_opcodes_and_error_paths() -> TestRes {
    let mut interner = Interner::new();
    let cfg = cfg_for(&mut interner);
    let sp = Span::synthetic();
    let clock_port = SymId(cfg.atoms.clock_port);

    let ops: &[(u32, usize)] = &[
        (0, 0),
        (OP_FS_READ, 1),
        (OP_FS_WRITE, 2),
        (OP_FS_READ_BYTES, 1),
        (OP_FS_WRITE_BYTES, 2),
        (OP_FS_EXISTS, 1),
        (OP_FS_LIST, 1),
        (OP_CLOCK_NOW, 0),
        (OP_CLOCK_WALL_NS, 0),
        (OP_CLOCK_MONOTONIC_NS, 0),
        (OP_STDIN_READ_LINE, 0),
        (OP_STDIN_READ_BYTES, 1),
        (OP_NET_TCP_LISTEN, 1),
        (OP_NET_TCP_CONNECT, 1),
        (OP_NET_TCP_ACCEPT, 1),
        (OP_NET_TCP_SEND, 2),
        (OP_NET_TCP_RECV, 2),
        (OP_NET_TCP_SEND_BYTES, 2),
        (OP_NET_TCP_RECV_BYTES, 2),
        (OP_NET_LOCAL_ADDR, 1),
        (OP_NET_UDP_BIND, 1),
        (OP_NET_UDP_SEND_TO, 3),
        (OP_NET_UDP_RECV_FROM, 2),
        (OP_NET_CLOSE, 1),
        (OP_PROC_RUN, 2),
        (OP_LOG_WRITE, 1),
        (OP_STORE_NEW, 1),
        (OP_STORE_BEGIN, 1),
        (OP_STORE_GET, 3),
        (OP_STORE_PUT, 4),
        (OP_STORE_DELETE, 3),
        (OP_STORE_COMMIT, 2),
        (OP_STORE_ROLLBACK, 2),
        (OP_STORE_GEN, 1),
        (OP_POLICY_TIMEOUT, 2),
        (OP_POLICY_RETRY, 4),
        (OP_POLICY_HEDGE, 4),
        (OP_POLICY_BREAKER_NEW, 2),
        (OP_POLICY_BREAKER_CALL, 3),
        (OP_POLICY_RATE_NEW, 3),
        (OP_POLICY_RATE_ALLOW, 2),
        (OP_POLICY_BOUND_NEW, 2),
        (OP_POLICY_BOUND_PUSH, 2),
        (OP_POLICY_BOUND_POP, 1),
    ];

    let mut b = ModuleBuilder::new();
    for (idx, &(op, arity)) in ops.iter().enumerate() {
        let sym = interner.intern(&format!("port_op_{idx}"));
        let st_f = EdgeFact::typed(ZirType::State(clock_port));
        let mut params = vec![ParamSpec::new(st_f.clone())];
        for _ in 0..arity {
            params.push(ParamSpec::new(unk()));
        }
        let (_, reg, pv) = add_fn(&mut b, sym, &params, sp)?;
        let (_, op_c) = b.emit_const(reg, ConstVal::Int(Int::from(i64::from(op))), int_f(), sp)?;
        let mut ins = Vec::with_capacity(2 + arity);
        ins.push(pv[0]);
        ins.push(op_c);
        ins.extend_from_slice(&pv[1..]);
        let (_, outs) =
            b.emit_port_call(reg, clock_port, PortOp::Sync, &ins, &[st_f, unk()], sp)?;
        b.set_region_results(reg, &[outs[0]])?;
    }
    let m = b.finish();
    let rc = plan_module_rc(&m)?;
    let _jit = JitModule::compile(&m, &rc, cfg)?;

    // Negative controls: unknown sub-op, wrong arity, unsupported Phase-1 port id.
    for (port, op_opt) in [
        (clock_port, Some(9999_u32)),
        (clock_port, Some(OP_FS_WRITE)),
        (SymId(999), None),
    ] {
        let mut b2 = ModuleBuilder::new();
        let sym = interner.intern("bad_port");
        let st_f = EdgeFact::typed(ZirType::State(port));
        let (_, reg, pv) = add_fn(&mut b2, sym, &[ParamSpec::new(st_f.clone())], sp)?;
        let ins = if let Some(op) = op_opt {
            let (_, op_c) =
                b2.emit_const(reg, ConstVal::Int(Int::from(i64::from(op))), int_f(), sp)?;
            vec![pv[0], op_c]
        } else {
            vec![pv[0]]
        };
        let (_, outs) = b2.emit_port_call(reg, port, PortOp::Sync, &ins, &[st_f, unk()], sp)?;
        b2.set_region_results(reg, &[outs[0]])?;
        let m2 = b2.finish();
        let rc2 = plan_module_rc(&m2)?;
        assert!(JitModule::compile(&m2, &rc2, cfg).is_err());
    }
    Ok(())
}
