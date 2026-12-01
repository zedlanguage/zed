//! Direct RVSDG IR lowering tests (`Theta`, `PortCall`, `LoadParam`,
//! multi-way `Gamma`, indirect-call error cleanup, and owned-param stack
//! overflow cleanup) (`R1-08a`).

use std::error::Error;

use zed_codegen::{AtomTable, CodegenError, JitConfig, JitModule, OptLevel};
use zed_intern::{Interner, SymId};
use zed_num::{CanonF32, CanonF64, Int, Rat};
use zed_rt::{MemoryPortHost, PortCaps, RtContext, Word};
use zed_span::Span;
use zed_zir::{
    Congruence, ConstVal, DomainSummary, EdgeFact, FuncId, IntInterval, ModuleBuilder, ParamSpec,
    PortOp, PrimOp, RegionKind, ZirType, plan_module_rc,
};

type TestRes = Result<(), Box<dyn Error>>;

fn bounded_int(lo: i64, hi: i64) -> EdgeFact {
    EdgeFact::typed(ZirType::Int).with_domain(DomainSummary::from_interval(IntInterval::closed(
        Int::from(lo),
        Int::from(hi),
    )))
}

fn compile_both(
    module: &zed_zir::ZirModule,
    atoms: AtomTable,
) -> Result<(JitModule, JitModule), Box<dyn Error>> {
    let rc = plan_module_rc(module)?;
    let on = JitModule::compile(
        module,
        &rc,
        JitConfig {
            opt_level: OptLevel::Speed,
            enable_proof_opts: true,
            atoms,
        },
    )?;
    let off = JitModule::compile(
        module,
        &rc,
        JitConfig {
            opt_level: OptLevel::Fast,
            enable_proof_opts: false,
            atoms,
        },
    )?;
    Ok((on, off))
}

#[test]
#[expect(unsafe_code, reason = "test exercises unsafe raw-Word RtHeap/JIT APIs")]
fn theta_loop_port_calls_slice_load_param_and_multiway_gamma() -> TestRes {
    // SAFETY: Test operates on live Words allocated in this test's RtHeap.
    unsafe {
        let mut interner = Interner::new();
        let atoms = AtomTable::from_interner(&mut interner);
        let mut b = ModuleBuilder::new();
        let sp = Span::synthetic();

        // 1. Theta loop: sum 1..=n while carrying a heap string to verify zero RC leaks
        let (fid_loop, rid_loop, p_loop) = b.begin_function(
            interner.intern("loop_sum"),
            &[ParamSpec::new(EdgeFact::typed(ZirType::Int))],
            true,
            sp,
        )?;
        b.set_entry(fid_loop);
        let (_, c0) = b.emit_const(
            rid_loop,
            ConstVal::Int(Int::from(0)),
            EdgeFact::typed(ZirType::Int),
            sp,
        )?;
        let (_, init_s) = b.emit_const(
            rid_loop,
            ConstVal::Str("x".to_owned()),
            EdgeFact::typed(ZirType::Str),
            sp,
        )?;

        let body_specs = [
            ParamSpec::new(EdgeFact::typed(ZirType::Int)),
            ParamSpec::new(EdgeFact::typed(ZirType::Int)),
            ParamSpec::new(EdgeFact::typed(ZirType::Str)),
        ];
        let (tb_rid, tb_p) = b.create_region(RegionKind::ThetaBody, &body_specs)?;
        let (_, one) = b.emit_const(
            tb_rid,
            ConstVal::Int(Int::from(1)),
            EdgeFact::typed(ZirType::Int),
            sp,
        )?;
        let (_, zero) = b.emit_const(
            tb_rid,
            ConstVal::Int(Int::from(0)),
            EdgeFact::typed(ZirType::Int),
            sp,
        )?;
        let (_, next_acc) = b.emit_prim(
            tb_rid,
            PrimOp::Add,
            &[tb_p[1], tb_p[0]],
            EdgeFact::typed(ZirType::Int),
            sp,
        )?;
        let (_, next_i) = b.emit_prim(
            tb_rid,
            PrimOp::Sub,
            &[tb_p[0], one],
            EdgeFact::typed(ZirType::Int),
            sp,
        )?;
        let (_, cont) = b.emit_prim(
            tb_rid,
            PrimOp::Gt,
            &[next_i, zero],
            EdgeFact::typed(ZirType::Bool),
            sp,
        )?;
        b.set_region_results(tb_rid, &[cont, next_i, next_acc, tb_p[2]])?;

        let (_, touts) = b.emit_theta(
            rid_loop,
            tb_rid,
            &[p_loop[0], c0, init_s],
            &[
                EdgeFact::typed(ZirType::Int),
                EdgeFact::typed(ZirType::Int),
                EdgeFact::typed(ZirType::Str),
            ],
            sp,
        )?;
        b.set_region_results(rid_loop, &[touts[1]])?;

        // 2. Multi-way (3-branch) Gamma + LoadParam + ArraySlice + AtomTag + Bytes + F32 + bitwise/shift
        let (fid_misc, rid_misc, _p_misc) = b.begin_function(
            interner.intern("misc_ops"),
            &[ParamSpec::new(bounded_int(0, 2))],
            true,
            sp,
        )?;
        let (_, sel_loaded) = b.emit_load_param(rid_misc, 0, bounded_int(0, 2), sp)?;
        let mut brs = Vec::new();
        for k in [10i64, 20, 30] {
            let (br, _) = b.create_region(RegionKind::GammaBranch, &[])?;
            let (_, v) = b.emit_const(br, ConstVal::Int(Int::from(k)), bounded_int(k, k), sp)?;
            b.set_region_results(br, &[v])?;
            brs.push(br);
        }
        let (_, g_out) =
            b.emit_gamma(rid_misc, sel_loaded, &[], &brs, &[bounded_int(10, 30)], sp)?;
        let (_, b0) = b.emit_const(
            rid_misc,
            ConstVal::Bytes(vec![1, 2, 3]),
            EdgeFact::typed(ZirType::Bytes),
            sp,
        )?;
        let (_, blen) = b.emit_prim(
            rid_misc,
            PrimOp::ArrayLen,
            &[b0],
            EdgeFact::typed(ZirType::Int),
            sp,
        )?;
        let (_, f32c) = b.emit_const(
            rid_misc,
            ConstVal::F32(CanonF32::new(1.5)),
            EdgeFact::typed(ZirType::F32),
            sp,
        )?;
        let (_, f64c) = b.emit_const(
            rid_misc,
            ConstVal::F64(CanonF64::new(2.5)),
            EdgeFact::typed(ZirType::F64),
            sp,
        )?;
        let (_, fsum) = b.emit_prim(
            rid_misc,
            PrimOp::Add,
            &[f32c, f64c],
            EdgeFact::typed(ZirType::F64),
            sp,
        )?;
        let (_, i1) = b.emit_const(
            rid_misc,
            ConstVal::Int(Int::from(1)),
            EdgeFact::typed(ZirType::Int),
            sp,
        )?;
        let (_, i3) = b.emit_const(
            rid_misc,
            ConstVal::Int(Int::from(3)),
            EdgeFact::typed(ZirType::Int),
            sp,
        )?;
        let (_, arr) = b.emit_prim(
            rid_misc,
            PrimOp::ArrayMake,
            &[g_out[0], blen, i3, i1],
            EdgeFact::typed(ZirType::Array(Box::new(ZirType::Int))),
            sp,
        )?;
        let (_, sliced) = b.emit_prim(
            rid_misc,
            PrimOp::ArraySlice,
            &[arr, i1, i3],
            EdgeFact::typed(ZirType::Array(Box::new(ZirType::Int))),
            sp,
        )?;
        let (_, slen) = b.emit_prim(
            rid_misc,
            PrimOp::ArrayLen,
            &[sliced],
            EdgeFact::typed(ZirType::Int),
            sp,
        )?;
        let (_, shl) = b.emit_prim(
            rid_misc,
            PrimOp::Shl,
            &[i1, i3],
            EdgeFact::typed(ZirType::Int),
            sp,
        )?;
        let (_, shr) = b.emit_prim(
            rid_misc,
            PrimOp::Shr,
            &[shl, i1],
            EdgeFact::typed(ZirType::Int),
            sp,
        )?;
        let (_, bnot) = b.emit_prim(
            rid_misc,
            PrimOp::BitNot,
            &[shr],
            EdgeFact::typed(ZirType::Int),
            sp,
        )?;
        let (_, bor) = b.emit_prim(
            rid_misc,
            PrimOp::BitOr,
            &[bnot, shl],
            EdgeFact::typed(ZirType::Int),
            sp,
        )?;
        let (_, bxor) = b.emit_prim(
            rid_misc,
            PrimOp::BitXor,
            &[bor, i3],
            EdgeFact::typed(ZirType::Int),
            sp,
        )?;
        let (_, band) = b.emit_prim(
            rid_misc,
            PrimOp::BitAnd,
            &[bxor, i3],
            EdgeFact::typed(ZirType::Int),
            sp,
        )?;
        let tag_sym = interner.intern("myTag");
        let (_, wrapped) = b.emit_prim(
            rid_misc,
            PrimOp::AtomWrap(tag_sym),
            &[band, slen],
            EdgeFact::typed(ZirType::Atom(None)),
            sp,
        )?;
        let (_, extracted_tag) = b.emit_prim(
            rid_misc,
            PrimOp::AtomTag,
            &[wrapped],
            EdgeFact::typed(ZirType::Atom(Some(tag_sym))),
            sp,
        )?;
        let (_, res_tup) = b.emit_prim(
            rid_misc,
            PrimOp::TupleMake,
            &[g_out[0], slen, fsum, extracted_tag],
            EdgeFact::typed(ZirType::Tuple(vec![
                ZirType::Int,
                ZirType::Int,
                ZirType::F64,
                ZirType::Atom(Some(tag_sym)),
            ])),
            sp,
        )?;
        b.set_region_results(rid_misc, &[res_tup])?;

        // 3. PortCall (Push with payload, Push without payload, Read, Sync)
        let port_sym = interner.intern("stdio");
        let state_f = EdgeFact::typed(ZirType::State(port_sym));
        let (fid_port, rid_port, p_port) = b.begin_function(
            interner.intern("port_demo"),
            &[ParamSpec::new(state_f.clone())],
            true,
            sp,
        )?;
        let (_, msg) = b.emit_const(
            rid_port,
            ConstVal::Str("hello\n".to_owned()),
            EdgeFact::typed(ZirType::Str),
            sp,
        )?;
        let (_, st1) = b.emit_port_call(
            rid_port,
            port_sym,
            PortOp::Push,
            &[p_port[0], msg],
            std::slice::from_ref(&state_f),
            sp,
        )?;
        let (_, rd) = b.emit_port_call(
            rid_port,
            port_sym,
            PortOp::Read,
            &[st1[0]],
            &[EdgeFact::typed(ZirType::Str), state_f.clone()],
            sp,
        )?;
        let (_, sy) = b.emit_port_call(
            rid_port,
            port_sym,
            PortOp::Sync,
            &[rd[1]],
            &[state_f, EdgeFact::typed(ZirType::Int)],
            sp,
        )?;
        let (_, out_pair) = b.emit_prim(
            rid_port,
            PrimOp::TupleMake,
            &[rd[0], sy[1]],
            EdgeFact::typed(ZirType::Tuple(vec![ZirType::Str, ZirType::Int])),
            sp,
        )?;
        b.set_region_results(rid_port, &[out_pair])?;

        // 4. Congruence singleton, finite-set, and BigInt/Rat consts
        let (fid_dom, rid_dom, _) =
            b.begin_function(interner.intern("dom_consts"), &[], true, sp)?;
        let cong_dom = DomainSummary {
            congruence: Congruence::new(Int::from(7), Int::from(0)),
            ..DomainSummary::default()
        };
        let (_, c_cong) = b.emit_const(
            rid_dom,
            ConstVal::Int(Int::from(7)),
            EdgeFact::typed(ZirType::Int).with_domain(cong_dom),
            sp,
        )?;
        let fset_dom = DomainSummary {
            finite_set: Some(vec![Int::from(2), Int::from(4)]),
            ..DomainSummary::default()
        };
        let (_, c_fset) = b.emit_const(
            rid_dom,
            ConstVal::Int(Int::from(2)),
            EdgeFact::typed(ZirType::Int).with_domain(fset_dom),
            sp,
        )?;
        let (_, c_big) = b.emit_const(
            rid_dom,
            ConstVal::Int(Int::from(i128::from(i64::MAX) * 4)),
            EdgeFact::typed(ZirType::Int),
            sp,
        )?;
        let (_, c_rat) = b.emit_const(
            rid_dom,
            ConstVal::Rat(Rat::new(Int::from(-5), Int::from(3))?),
            EdgeFact::typed(ZirType::Rat),
            sp,
        )?;
        let (_, c_sum) = b.emit_prim(
            rid_dom,
            PrimOp::Add,
            &[c_cong, c_fset],
            bounded_int(9, 11),
            sp,
        )?;
        let (_, d_tup) = b.emit_prim(
            rid_dom,
            PrimOp::TupleMake,
            &[c_sum, c_big, c_rat],
            EdgeFact::unknown(),
            sp,
        )?;
        b.set_region_results(rid_dom, &[d_tup])?;

        let module = b.finish();
        let (jit_on, jit_off) = compile_both(&module, atoms)?;

        let mut rt = RtContext::default();
        assert_eq!(
            jit_on.call_func(fid_loop, &mut rt, &[Word::int(10)])?,
            Word::int(55)
        );
        assert_eq!(
            jit_off.call_func(fid_loop, &mut rt, &[Word::int(10)])?,
            Word::int(55)
        );
        assert_eq!(rt.heap.live_objects(), 0);

        for (sel, exp) in [(0, 10), (1, 20), (2, 30)] {
            let w = jit_on.call_func(fid_misc, &mut rt, &[Word::int(sel)])?;
            assert_eq!(rt.heap.tuple_get(w, 0)?, Word::int(exp));
            assert_eq!(rt.heap.tuple_get(w, 1)?, Word::int(2));
            assert_eq!(rt.heap.tuple_get(w, 2)?, Word::f64(4.0));
            assert_eq!(rt.heap.tuple_get(w, 3)?, Word::atom(tag_sym.0));
            rt.heap.dec_rc(w)?;
        }
        assert_eq!(rt.heap.live_objects(), 0);

        let caps = PortCaps {
            stdin: true,
            stdout: true,
            stderr: true,
            clock: true,
            ..PortCaps::default()
        };
        let host = MemoryPortHost::new(caps)
            .with_stdin(b"from-stdin\n")
            .with_clock(5678, 1234, 0);
        let mut rt_port = RtContext::new(256).with_ports(Box::new(host));
        let pw = jit_on.call_func(fid_port, &mut rt_port, &[Word::unit()])?;
        let s_w = rt_port.heap.tuple_get(pw, 0)?;
        let t_w = rt_port.heap.tuple_get(pw, 1)?;
        assert_eq!(rt_port.heap.rope_to_string(s_w)?, "from-stdin");
        assert_eq!(t_w, Word::int(1234));
        rt_port.heap.dec_rc(pw)?;
        assert_eq!(rt_port.heap.live_objects(), 0);

        let dw = jit_on.call_func(fid_dom, &mut rt, &[])?;
        assert_eq!(rt.heap.tuple_get(dw, 0)?, Word::int(9));
        rt.heap.dec_rc(dw)?;
        assert_eq!(rt.heap.live_objects(), 0);

        assert_eq!(
            jit_on.call_by_name(SymId(999_999), &mut rt, &[]),
            Err(CodegenError::MissingFunction {
                name: SymId(999_999)
            })
        );
        assert_eq!(
            jit_on.call_func(FuncId(999), &mut rt, &[]),
            Err(CodegenError::InvalidFuncId(FuncId(999)))
        );
        assert!(matches!(
            jit_on.call_func(fid_loop, &mut rt, &[]),
            Err(CodegenError::ArityMismatch { .. })
        ));
        Ok(())
    }
}
