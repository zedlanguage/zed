//! Targeted optimization and runtime regression tests (`R1-08a` audit fixes):
//! 4. `i128` interval overflow non-saturation + real unchecked `ArrayGet` fast path,
//! 5. `stderr` port routing, `PortOp::Sync` RC ownership, `Bytes` ordering, and `rat_to_word` OOM.

use std::error::Error;
use std::sync::mpsc;

use zed_codegen::rt_arith::rat_to_word;
use zed_codegen::{AtomTable, JitConfig, JitModule, OptLevel};
use zed_intern::Interner;
use zed_num::{Int, Rat};
use zed_rt::{
    ClockReading, MemoryPortHost, PortCaps, PortError, RtContext, RtPortHost, Word, builtin_atom,
};
use zed_span::Span;
use zed_zir::{
    ConstVal, DomainSummary, EdgeFact, IntInterval, ModuleBuilder, ParamSpec, PortOp, PrimOp,
    ZirType, plan_module_rc,
};

type TestRes = Result<(), Box<dyn Error>>;

fn bounded_i64(lo: i64, hi: i64) -> EdgeFact {
    EdgeFact::typed(ZirType::Int).with_domain(DomainSummary::from_interval(IntInterval::closed(
        Int::from(lo),
        Int::from(hi),
    )))
}

fn bounded_i128(lo: i128, hi: i128) -> EdgeFact {
    EdgeFact::typed(ZirType::Int).with_domain(DomainSummary::from_interval(IntInterval::closed(
        Int::from(lo),
        Int::from(hi),
    )))
}

fn compile_pair(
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
fn i128_interval_overflow_does_not_saturate_and_array_get_elides_bounds() -> TestRes {
    // SAFETY: Test operates on live Words allocated in this test's RtHeap.
    unsafe {
        let mut interner = Interner::new();
        let atoms = AtomTable::from_interner(&mut interner);
        let mut b = ModuleBuilder::new();
        let sp = Span::synthetic();

        // 1. [i128::MAX..=i128::MAX] + 10 -> checked_add returns None (never saturates!)
        let (fid_sat, rid_sat, ps) = b.begin_function(
            interner.intern("no_sat"),
            &[
                ParamSpec::new(bounded_i128(i128::MAX, i128::MAX)),
                ParamSpec::new(bounded_i128(i128::MIN, i128::MIN)),
            ],
            true,
            sp,
        )?;
        let (_, c10) = b.emit_const(
            rid_sat,
            ConstVal::Int(Int::from(10)),
            bounded_i64(10, 10),
            sp,
        )?;
        let (_, c1) = b.emit_const(rid_sat, ConstVal::Int(Int::from(1)), bounded_i64(1, 1), sp)?;
        let (_, c2) = b.emit_const(rid_sat, ConstVal::Int(Int::from(2)), bounded_i64(2, 2), sp)?;
        let (_, y) = b.emit_prim(
            rid_sat,
            PrimOp::Add,
            &[ps[0], c10],
            EdgeFact::typed(ZirType::Int),
            sp,
        )?;
        let (_, z) = b.emit_prim(
            rid_sat,
            PrimOp::Sub,
            &[y, ps[0]],
            EdgeFact::typed(ZirType::Int),
            sp,
        )?;
        let (_, sub_ovf) = b.emit_prim(
            rid_sat,
            PrimOp::Sub,
            &[ps[1], c1],
            EdgeFact::typed(ZirType::Int),
            sp,
        )?;
        let (_, mul_ovf) = b.emit_prim(
            rid_sat,
            PrimOp::Mul,
            &[ps[0], c2],
            EdgeFact::typed(ZirType::Int),
            sp,
        )?;
        let (_, sat_tup) = b.emit_prim(
            rid_sat,
            PrimOp::TupleMake,
            &[z, sub_ovf, mul_ovf],
            EdgeFact::unknown(),
            sp,
        )?;
        b.set_region_results(rid_sat, &[sat_tup])?;

        // 2. Real unchecked ArrayGet fast path vs TupleMake (TupleMake must NOT elide bounds!)
        let (fid_arr, rid_arr, pa) = b.begin_function(
            interner.intern("arr_fast"),
            &[ParamSpec::new(bounded_i64(0, 2))],
            true,
            sp,
        )?;
        let (_, a0) = b.emit_const(
            rid_arr,
            ConstVal::Int(Int::from(100)),
            bounded_i64(100, 100),
            sp,
        )?;
        let (_, a1) = b.emit_const(
            rid_arr,
            ConstVal::Int(Int::from(200)),
            bounded_i64(200, 200),
            sp,
        )?;
        let (_, a2) = b.emit_const(
            rid_arr,
            ConstVal::Int(Int::from(300)),
            bounded_i64(300, 300),
            sp,
        )?;
        let (_, arr) = b.emit_prim(
            rid_arr,
            PrimOp::ArrayMake,
            &[a0, a1, a2],
            EdgeFact::typed(ZirType::Array(Box::new(ZirType::Int))),
            sp,
        )?;
        let (_, tup) = b.emit_prim(
            rid_arr,
            PrimOp::TupleMake,
            &[a0, a1, a2],
            EdgeFact::typed(ZirType::Tuple(vec![ZirType::Int; 3])),
            sp,
        )?;
        let (_, from_arr) = b.emit_prim(
            rid_arr,
            PrimOp::ArrayGet,
            &[arr, pa[0]],
            bounded_i64(100, 300),
            sp,
        )?;
        let (_, from_tup) = b.emit_prim(
            rid_arr,
            PrimOp::ArrayGet,
            &[tup, pa[0]],
            bounded_i64(100, 300),
            sp,
        )?;
        let (_, sum) = b.emit_prim(
            rid_arr,
            PrimOp::Add,
            &[from_arr, from_tup],
            bounded_i64(200, 600),
            sp,
        )?;
        b.set_region_results(rid_arr, &[sum])?;

        let module = b.finish();
        let (jit_on, jit_off) = compile_pair(&module, atoms)?;
        // Exactly 1 bounds elision (ArrayMake only, NOT TupleMake) and 1 overflow elision (`from_arr + from_tup`, NOT i128 ops!)
        assert_eq!(jit_on.opt_stats().elided_bounds_checks, 1);
        assert_eq!(jit_on.opt_stats().elided_overflow_checks, 1);

        let mut rt = RtContext::default();
        let max128 = zed_codegen::rt_arith::int_to_word(&mut rt, &Int::from(i128::MAX));
        let min128 = zed_codegen::rt_arith::int_to_word(&mut rt, &Int::from(i128::MIN));
        for jit in [&jit_on, &jit_off] {
            let sw = jit.call_func(fid_sat, &mut rt, &[max128, min128])?;
            assert_eq!(rt.heap.tuple_get(sw, 0)?, Word::int(10));
            rt.heap.dec_rc(sw)?;
            for (i, want) in [(0, 200), (1, 400), (2, 600)] {
                assert_eq!(
                    jit.call_func(fid_arr, &mut rt, &[Word::int(i)])?,
                    Word::int(want)
                );
            }
        }
        rt.heap.dec_rc(max128)?;
        rt.heap.dec_rc(min128)?;
        assert_eq!(rt.heap.live_objects(), 0);
        Ok(())
    }
}

struct CapturingHost {
    inner: MemoryPortHost,
    stderr_tx: mpsc::Sender<Vec<u8>>,
}

impl RtPortHost for CapturingHost {
    fn caps(&self) -> &PortCaps {
        self.inner.caps()
    }
    fn stdin_read_line(&mut self) -> Result<Option<String>, PortError> {
        self.inner.stdin_read_line()
    }
    fn stdout_write(&mut self, bytes: &[u8]) -> Result<(), PortError> {
        self.inner.stdout_write(bytes)
    }
    fn stderr_write(&mut self, bytes: &[u8]) -> Result<(), PortError> {
        let _ = self.stderr_tx.send(bytes.to_vec());
        self.inner.stderr_write(bytes)
    }
    fn file_read(&mut self, path: &str) -> Result<Vec<u8>, PortError> {
        self.inner.file_read(path)
    }
    fn file_write(&mut self, path: &str, bytes: &[u8]) -> Result<(), PortError> {
        self.inner.file_write(path, bytes)
    }
    fn clock_now(&mut self) -> Result<ClockReading, PortError> {
        self.inner.clock_now()
    }
    fn monotonic_ns_unchecked(&self) -> u64 {
        self.inner.monotonic_ns_unchecked()
    }
}

#[test]
#[expect(unsafe_code, reason = "test exercises unsafe raw-Word RtHeap/JIT APIs")]
fn stderr_port_sync_ownership_bytes_order_and_rat_oom() -> TestRes {
    // SAFETY: Test operates on live Words allocated in this test's RtHeap.
    unsafe {
        let mut interner = Interner::new();
        let atoms = AtomTable::from_interner(&mut interner);
        let stderr_sym = interner.intern("stderr");
        let state_f = EdgeFact::typed(ZirType::State(stderr_sym));
        let mut b = ModuleBuilder::new();
        let sp = Span::synthetic();

        // 1. stderr Push + Sync with owned input & 0 clock outputs + Sync with 2 clock outputs
        let (fid_p, rid_p, pp) = b.begin_function(
            interner.intern("stderr_and_sync"),
            &[ParamSpec::new(state_f.clone())],
            true,
            sp,
        )?;
        let (_, emsg) = b.emit_const(
            rid_p,
            ConstVal::Str("err-line\n".to_owned()),
            EdgeFact::typed(ZirType::Str),
            sp,
        )?;
        let (_, s1) = b.emit_port_call(
            rid_p,
            stderr_sym,
            PortOp::Push,
            &[pp[0], emsg],
            std::slice::from_ref(&state_f),
            sp,
        )?;
        let (_, sync_arg) = b.emit_const(
            rid_p,
            ConstVal::Str("drop-sync".to_owned()),
            EdgeFact::typed(ZirType::Str),
            sp,
        )?;
        let (_, s2) = b.emit_port_call(
            rid_p,
            stderr_sym,
            PortOp::Sync,
            &[s1[0], sync_arg],
            std::slice::from_ref(&state_f),
            sp,
        )?;
        let (_, s3) = b.emit_port_call(
            rid_p,
            stderr_sym,
            PortOp::Sync,
            &[s2[0]],
            &[
                state_f,
                EdgeFact::typed(ZirType::Int),
                EdgeFact::typed(ZirType::Int),
            ],
            sp,
        )?;
        let (_, pair) = b.emit_prim(
            rid_p,
            PrimOp::TupleMake,
            &[s3[1], s3[2]],
            EdgeFact::unknown(),
            sp,
        )?;
        b.set_region_results(rid_p, &[pair])?;

        // 2. Bytes lexicographical ordering in JIT
        let (fid_b, rid_b, _) = b.begin_function(interner.intern("bytes_cmp"), &[], true, sp)?;
        let (_, b1) = b.emit_const(
            rid_b,
            ConstVal::Bytes(vec![1, 2]),
            EdgeFact::typed(ZirType::Bytes),
            sp,
        )?;
        let (_, b2) = b.emit_const(
            rid_b,
            ConstVal::Bytes(vec![1, 3]),
            EdgeFact::typed(ZirType::Bytes),
            sp,
        )?;
        let (_, b3) = b.emit_const(
            rid_b,
            ConstVal::Bytes(vec![1, 2, 0]),
            EdgeFact::typed(ZirType::Bytes),
            sp,
        )?;
        let (_, lt1) = b.emit_prim(
            rid_b,
            PrimOp::Lt,
            &[b1, b2],
            EdgeFact::typed(ZirType::Bool),
            sp,
        )?;
        let (_, lt2) = b.emit_prim(
            rid_b,
            PrimOp::Lt,
            &[b1, b3],
            EdgeFact::typed(ZirType::Bool),
            sp,
        )?;
        let (_, le3) = b.emit_prim(
            rid_b,
            PrimOp::Le,
            &[b1, b1],
            EdgeFact::typed(ZirType::Bool),
            sp,
        )?;
        let (_, gt4) = b.emit_prim(
            rid_b,
            PrimOp::Gt,
            &[b2, b3],
            EdgeFact::typed(ZirType::Bool),
            sp,
        )?;
        let (_, btup) = b.emit_prim(
            rid_b,
            PrimOp::TupleMake,
            &[lt1, lt2, le3, gt4],
            EdgeFact::unknown(),
            sp,
        )?;
        b.set_region_results(rid_b, &[btup])?;

        let module = b.finish();
        let rc = plan_module_rc(&module)?;
        let jit = JitModule::compile(
            &module,
            &rc,
            JitConfig {
                atoms,
                ..JitConfig::default()
            },
        )?;

        let (stderr_tx, stderr_rx) = mpsc::channel();
        let caps = PortCaps {
            stderr: true,
            clock: true,
            ..PortCaps::default()
        };
        let host = CapturingHost {
            inner: MemoryPortHost::new(caps).with_clock(10, 4242, 0),
            stderr_tx,
        };
        let mut rt = RtContext::new(64).with_ports(Box::new(host));
        let pw = jit.call_func(fid_p, &mut rt, &[Word::unit()])?;
        assert_eq!(rt.heap.tuple_get(pw, 0)?, Word::int(4242));
        assert_eq!(rt.heap.tuple_get(pw, 1)?, Word::int(4242));
        rt.heap.dec_rc(pw)?;
        assert_eq!(stderr_rx.try_recv()?, b"err-line\n");

        let bw = jit.call_func(fid_b, &mut rt, &[])?;
        for i in 0..4 {
            assert_eq!(rt.heap.tuple_get(bw, i)?, Word::bool(true));
        }
        rt.heap.dec_rc(bw)?;
        assert_eq!(rt.heap.live_objects(), 0);

        // 3. rat_to_word OOM short-circuit on big numerator (0 budget) and big denominator (tight budget)
        let big_r = Rat::new(
            Int::from(i128::MAX).mul(&Int::from(3)),
            Int::from(i128::MAX).mul(&Int::from(5)).add(&Int::from(1)),
        )?;
        let mut rt_probe = RtContext::default();
        let probe_num = zed_codegen::rt_arith::int_to_word(&mut rt_probe, &big_r.num());
        let num_bytes = rt_probe.heap.stats().live_bytes;
        rt_probe.heap.dec_rc(probe_num)?;

        let mut rt_oom_num = RtContext::with_limits(64, 0);
        assert_eq!(
            rat_to_word(&mut rt_oom_num, &big_r),
            Word::atom(builtin_atom::ALLOC_FAILED)
        );
        assert_eq!(rt_oom_num.heap.live_objects(), 0);

        let mut rt_oom_den = RtContext::with_limits(64, num_bytes);
        assert_eq!(
            rat_to_word(&mut rt_oom_den, &big_r),
            Word::atom(builtin_atom::ALLOC_FAILED)
        );
        assert_eq!(rt_oom_den.heap.live_objects(), 0);
        Ok(())
    }
}
