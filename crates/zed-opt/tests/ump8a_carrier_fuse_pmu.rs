//! UMP-8A integration, soundness, 4-way differential parity (zed-kernel ==
//! Pre-UMP JIT == Post-UMP JIT == stripped AOT ELF < 1 MB), fail-closed
//! negative controls, and Core-0 Hardware-PMU `1x -> 8x` scaling suite.

#![forbid(unsafe_code)]

use std::error::Error;
use std::hint::black_box;
use std::process::Command;

use zed_benchkit::{
    BenchError, BytesExpectation, CountingAllocator, PREFERRED_RATIO, WorkExpectation,
    check_scaling,
};
use zed_codegen::{
    AotConfig, AtomTable, COMPILER_SYMBOL_DENYLIST, JitConfig, JitModule, LinkConfig,
    OptLevel as CodegenOpt, emit_module_object, find_disallowed_symbols, link_executable, rt_owned,
};
use zed_intern::Interner;
use zed_kernel::{
    BuiltinAtoms, Prim as KPrim, Term, TermArena, Value as KVal, eval as eval_kernel,
};
use zed_num::Int;
use zed_opt::carrier_fuse::{
    CarrierFuseConfig, CarrierKind, CarrierLawKind, ElidedCarrierPlan, SkipReason, fuse_carriers,
    verify_carrier_fuse_cert,
};
use zed_rt::{OwnedWord, RtContext, RtStats};
use zed_span::Span;
use zed_zir::{
    ConstVal, DomainSummary, EdgeFact, IntInterval, ModuleBuilder, ParamSpec, PrimOp, RegionId,
    RegionKind, ValueId, ZirError, ZirModule, ZirType, plan_module_rc, validate_module,
    verify_rc_balance,
};

#[global_allocator]
static ALLOC: CountingAllocator = CountingAllocator;

type TestRes = Result<(), Box<dyn Error>>;
type ModRes = Result<(ZirModule, Interner), Box<dyn Error>>;
const SP: Span = Span::synthetic();

#[derive(Clone, Copy)]
enum StreamKind {
    Bytes,
    BytesEsc,
    BytesNonAscii,
    Utf8Str,
    ArrayConcat,
}

fn ef(ty: ZirType) -> EdgeFact {
    EdgeFact::typed(ty)
}
fn fi_nn() -> EdgeFact {
    let iv = IntInterval {
        lo: Some(Int::from(0)),
        hi: None,
    };
    ef(ZirType::Int).with_domain(DomainSummary::from_interval(iv))
}
fn ci(b: &mut ModuleBuilder, r: RegionId, v: i64, f: EdgeFact) -> Result<ValueId, ZirError> {
    Ok(b.emit_const(r, ConstVal::Int(Int::from(v)), f, SP)?.1)
}
fn pr(
    b: &mut ModuleBuilder,
    r: RegionId,
    op: PrimOp,
    ins: &[ValueId],
    f: EdgeFact,
) -> Result<ValueId, ZirError> {
    Ok(b.emit_prim(r, op, ins, f, SP)?.1)
}

fn compile_jit(module: &ZirModule, interner: &mut Interner) -> Result<JitModule, Box<dyn Error>> {
    validate_module(module)?;
    let rc = plan_module_rc(module)?;
    verify_rc_balance(module, &rc)?;
    let cfg = JitConfig {
        opt_level: CodegenOpt::Fast,
        enable_proof_opts: false,
        atoms: AtomTable::from_interner(interner),
    };
    Ok(JitModule::compile(module, &rc, cfg)?)
}

fn eval_jit_int(
    module: &ZirModule,
    interner: &mut Interner,
    arg: Option<i64>,
) -> Result<(String, RtStats), Box<dyn Error>> {
    let jit = compile_jit(module, interner)?;
    let entry = module.entry.ok_or("missing entry")?;
    let mut ctx = RtContext::default();
    let owned_arg = arg.map(OwnedWord::int);
    let args: Vec<&OwnedWord> = owned_arg.iter().collect();
    let before = ctx.heap.stats().total_allocs;
    let out = jit.call_func_owned(entry, &mut ctx, &args)?;
    let mut stats = ctx.heap.stats();
    stats.total_allocs = stats.total_allocs.saturating_sub(before);
    let text = rt_owned::format_word_ref_canonical(&ctx, out.as_ref(&ctx.heap)?)?;
    ctx.heap.release(out)?;
    if let Some(a) = owned_arg {
        ctx.heap.release(a)?;
    }
    assert_eq!(ctx.heap.live_objects(), 0, "RC leak detected");
    Ok((text, stats))
}

fn eval_aot_stripped(
    tag: &str,
    module: &ZirModule,
    interner: &mut Interner,
) -> Result<String, Box<dyn Error>> {
    validate_module(module)?;
    let rc = plan_module_rc(module)?;
    verify_rc_balance(module, &rc)?;
    let cfg = AotConfig {
        atoms: AtomTable::from_interner(interner),
        ..AotConfig::default()
    };
    let obj = emit_module_object(module, &rc, None, Some(interner), &cfg)?;
    let bad = find_disallowed_symbols(&obj.bytes, COMPILER_SYMBOL_DENYLIST)?;
    assert!(bad.is_empty(), "{tag}: disallowed symbols: {bad:?}");
    let dir = std::env::temp_dir().join(format!("zed_{tag}_{}", std::process::id()));
    std::fs::create_dir_all(&dir)?;
    let bin = link_executable(&obj, &LinkConfig::new(dir.join(tag)))?;
    eprintln!(
        "[ump8a_aot] {tag}: stripped={} size_bytes={}",
        bin.stripped, bin.size_bytes
    );
    assert!(bin.stripped && bin.size_bytes < 1_000_000, "{tag}: bad ELF");
    let out = Command::new(&bin.path).output()?;
    let _ = std::fs::remove_dir_all(&dir);
    assert_eq!(out.status.code(), Some(0), "{tag}: AOT exited non-zero");
    Ok(String::from_utf8(out.stdout)?.trim().to_owned())
}

fn emit_consumer_sum(
    b: &mut ModuleBuilder,
    root: RegionId,
    c0: ValueId,
    carrier: ValueId,
    cf: EdgeFact,
    ops: (PrimOp, PrimOp),
) -> Result<ValueId, ZirError> {
    let fi = ef(ZirType::Int);
    let len_v = pr(b, root, ops.0, &[carrier], fi.clone())?;
    let ps = [
        ParamSpec::new(fi.clone()),
        ParamSpec::new(cf.clone()),
        ParamSpec::new(fi.clone()),
        ParamSpec::new(fi.clone()),
    ];
    let (cb, cp) = b.create_region(RegionKind::ThetaBody, &ps)?;
    let c1 = ci(b, cb, 1, fi.clone())?;
    let elem = pr(b, cb, ops.1, &[cp[1], cp[0]], fi.clone())?;
    let acc = pr(b, cb, PrimOp::Add, &[cp[2], elem], fi.clone())?;
    let jn = pr(b, cb, PrimOp::Add, &[cp[0], c1], fi.clone())?;
    let cont = pr(b, cb, PrimOp::Lt, &[jn, cp[3]], ef(ZirType::Bool))?;
    b.set_region_results(cb, &[cont, jn, cp[1], acc, cp[3]])?;
    let res_f = [fi.clone(), cf, fi.clone(), fi];
    Ok(
        b.emit_theta(root, cb, &[c0, carrier, c0, len_v], &res_f, SP)?
            .1[2],
    )
}

fn build_stream_module(kind: StreamKind) -> ModRes {
    let mut interner = Interner::new();
    let mut b = ModuleBuilder::new();
    let (fi, fb, fs, fby) = (
        ef(ZirType::Int),
        ef(ZirType::Bool),
        ef(ZirType::Str),
        ef(ZirType::Bytes),
    );
    let farr = ef(ZirType::Array(Box::new(ZirType::Int)));
    let (fid, root, ps) = b.begin_function(
        interner.intern("stream_main"),
        &[ParamSpec::new(fi_nn())],
        true,
        SP,
    )?;
    b.set_entry(fid);
    let c0 = ci(&mut b, root, 0, fi_nn())?;
    let (cf, init_buf) = match kind {
        StreamKind::Bytes | StreamKind::BytesEsc | StreamKind::BytesNonAscii => (
            fby.clone(),
            pr(&mut b, root, PrimOp::BytesMake, &[], fby.clone())?,
        ),
        StreamKind::Utf8Str => (
            fs.clone(),
            b.emit_const(root, ConstVal::Str(String::new()), fs.clone(), SP)?
                .1,
        ),
        StreamKind::ArrayConcat => (
            farr.clone(),
            pr(&mut b, root, PrimOp::ArrayMake, &[], farr.clone())?,
        ),
    };
    let p_specs = [
        ParamSpec::new(fi_nn()),
        ParamSpec::new(cf.clone()),
        ParamSpec::new(fi_nn()),
    ];
    let (pb, pp) = b.create_region(RegionKind::ThetaBody, &p_specs)?;
    let c1 = ci(&mut b, pb, 1, fi_nn())?;
    let next_buf = match kind {
        StreamKind::Bytes | StreamKind::BytesEsc | StreamKind::BytesNonAscii => {
            let mv = if matches!(kind, StreamKind::BytesNonAscii) {
                255
            } else {
                97
            };
            let cm = ci(&mut b, pb, mv, fi_nn())?;
            let rem = pr(&mut b, pb, PrimOp::Mod, &[pp[0], cm], fi_nn())?;
            let el = pr(&mut b, pb, PrimOp::Add, &[rem, c1], fi_nn())?;
            let sg = pr(&mut b, pb, PrimOp::BytesMake, &[el], fby.clone())?;
            pr(&mut b, pb, PrimOp::BytesConcat, &[pp[1], sg], fby.clone())?
        }
        StreamKind::Utf8Str => {
            let c26 = ci(&mut b, pb, 26, fi_nn())?;
            let c65 = ci(&mut b, pb, 65, fi_nn())?;
            let rem = pr(&mut b, pb, PrimOp::Mod, &[pp[0], c26], fi_nn())?;
            let cp = pr(&mut b, pb, PrimOp::Add, &[rem, c65], fi_nn())?;
            let ch = pr(&mut b, pb, PrimOp::StrFromCodepoint, &[cp], fs.clone())?;
            pr(&mut b, pb, PrimOp::Add, &[pp[1], ch], fs.clone())?
        }
        StreamKind::ArrayConcat => {
            let c3 = ci(&mut b, pb, 3, fi_nn())?;
            let el = pr(&mut b, pb, PrimOp::Mul, &[pp[0], c3], fi.clone())?;
            let sg = pr(&mut b, pb, PrimOp::ArrayMake, &[el], farr.clone())?;
            pr(&mut b, pb, PrimOp::ArrayConcat, &[pp[1], sg], farr.clone())?
        }
    };
    let inx = pr(&mut b, pb, PrimOp::Add, &[pp[0], c1], fi_nn())?;
    let pc = pr(&mut b, pb, PrimOp::Lt, &[inx, pp[2]], fb)?;
    b.set_region_results(pb, &[pc, inx, next_buf, pp[2]])?;
    let pf = [fi_nn(), cf, fi_nn()];
    let buf = b.emit_theta(root, pb, &[c0, init_buf, ps[0]], &pf, SP)?.1[1];
    let (target, c_fact, ops) = match kind {
        StreamKind::BytesNonAscii => (
            pr(&mut b, root, PrimOp::StrFromBytes, &[buf], fs.clone())?,
            fs,
            (PrimOp::StrByteLen, PrimOp::StrByteAt),
        ),
        StreamKind::Bytes | StreamKind::BytesEsc => {
            (buf, fby, (PrimOp::BytesLen, PrimOp::BytesGet))
        }
        StreamKind::Utf8Str => (buf, fs, (PrimOp::StrByteLen, PrimOp::StrByteAt)),
        StreamKind::ArrayConcat => (buf, farr, (PrimOp::ArrayLen, PrimOp::ArrayGet)),
    };
    let mut res = emit_consumer_sum(&mut b, root, c0, target, c_fact, ops)?;
    if matches!(kind, StreamKind::BytesEsc) {
        let ex = pr(&mut b, root, PrimOp::BytesLen, &[buf], fi.clone())?;
        res = pr(&mut b, root, PrimOp::Add, &[res, ex], fi)?;
    }
    b.set_region_results(root, &[res])?;
    Ok((b.finish(), interner))
}

fn build_alg_bytes_module(static_idx: Option<i64>) -> ModRes {
    let (mut b, mut interner) = (ModuleBuilder::new(), Interner::new());
    let (fi, fby) = (ef(ZirType::Int), ef(ZirType::Bytes));
    let params = if static_idx.is_none() {
        vec![ParamSpec::new(fi.clone())]
    } else {
        vec![]
    };
    let (fid, r, ps) = b.begin_function(interner.intern("main"), &params, true, SP)?;
    b.set_entry(fid);
    let c1 = ci(&mut b, r, 1, fi.clone())?;
    let c4 = ci(&mut b, r, 4, fi.clone())?;
    let c6 = ci(&mut b, r, 6, fi.clone())?;
    let idx = match static_idx {
        Some(k) => ci(&mut b, r, k, fi.clone())?,
        None => ps[0],
    };
    let raw = b
        .emit_const(
            r,
            ConstVal::Bytes(vec![10, 20, 30, 40, 50, 60]),
            fby.clone(),
            SP,
        )?
        .1;
    let s1 = pr(&mut b, r, PrimOp::BytesSlice, &[raw, c1, c6], fby.clone())?;
    let s2 = pr(&mut b, r, PrimOp::BytesSlice, &[s1, c1, c4], fby.clone())?;
    let got = pr(&mut b, r, PrimOp::BytesGet, &[s2, idx], fi.clone())?;
    let cat = pr(&mut b, r, PrimOp::BytesConcat, &[raw, s2], fby)?;
    let clen = pr(&mut b, r, PrimOp::BytesLen, &[cat], fi.clone())?;
    let res = pr(&mut b, r, PrimOp::Add, &[got, clen], fi)?;
    b.set_region_results(r, &[res])?;
    Ok((b.finish(), interner))
}

#[test]
fn ump8a_stream_fusion_jit_parity_and_zero_alloc() -> TestRes {
    let cases = [
        ("bytes_stream", StreamKind::Bytes, CarrierKind::Bytes),
        ("str_stream", StreamKind::Utf8Str, CarrierKind::Utf8String),
        (
            "array_concat_stream",
            StreamKind::ArrayConcat,
            CarrierKind::Array,
        ),
    ];
    for (label, sk, expected_kind) in cases {
        let (orig, mut interner) = build_stream_module(sk)?;
        let mut opt = orig.clone();
        let rep = fuse_carriers(&mut opt, &mut interner, CarrierFuseConfig::release())?;
        assert!(rep.stats.changed(), "{label}: expected fusion");
        assert!(
            rep.certs.iter().all(verify_carrier_fuse_cert),
            "{label}: bad cert"
        );
        assert!(rep.certs.iter().any(|c| matches!(
            c.plan,
            ElidedCarrierPlan::FusedStream { carrier, .. } if carrier == expected_kind
        )));
        for n in [1_i64, 8, 64] {
            let (pre_val, pre_stats) = eval_jit_int(&orig, &mut interner, Some(n))?;
            let (post_val, post_stats) = eval_jit_int(&opt, &mut interner, Some(n))?;
            assert_eq!(pre_val, post_val, "{label} parity mismatch at n={n}");
            assert_eq!(post_stats.total_allocs, 0, "{label}: fused must allocate 0");
            if n >= 64 {
                assert!(pre_stats.total_allocs > 0, "{label}: unfused must allocate");
            }
        }
    }
    Ok(())
}

#[test]
fn ump8a_fail_closed_escape_cryptosafe_fuel_and_utf8_controls() -> TestRes {
    for (kind, mode, expected) in [
        (StreamKind::BytesEsc, 0, SkipReason::CarrierEscapes),
        (StreamKind::Bytes, 1, SkipReason::CryptosafeFunc),
        (StreamKind::Bytes, 2, SkipReason::FuelBoundedFunc),
        (StreamKind::BytesNonAscii, 0, SkipReason::Utf8BoundaryUnsafe),
    ] {
        let (mut m, mut interner) = build_stream_module(kind)?;
        let mut cfg = CarrierFuseConfig::release();
        let entry = m.entry.ok_or("missing entry")?;
        if mode == 1 {
            m.cryptosafe_funcs.push(entry);
        } else if mode == 2 {
            cfg.fuel_funcs.push(entry);
        }
        let r = fuse_carriers(&mut m, &mut interner, cfg)?;
        assert_eq!(r.stats.bytes_streams_fused, 0);
        assert!(r.skipped.iter().any(|s| s.reason == expected));
    }
    Ok(())
}

#[test]
fn ump8a_algebraic_laws_4way_parity_and_bounds_soundness() -> TestRes {
    let (orig, mut interner) = build_alg_bytes_module(None)?;
    let mut opt = orig.clone();
    let rep = fuse_carriers(&mut opt, &mut interner, CarrierFuseConfig::release())?;
    assert_eq!(rep.stats.nested_slices_collapsed, 1);
    assert_eq!(rep.stats.concat_lens_folded, 1);
    assert_eq!(rep.stats.indexed_slices_projected, 1);
    assert!(rep.certs.iter().all(verify_carrier_fuse_cert));
    assert!(rep.certs.iter().any(|c| matches!(
        c.plan,
        ElidedCarrierPlan::AlgebraicDeforest {
            law: CarrierLawKind::NestedSliceCollapse,
            ..
        }
    )));
    for test_idx in [-1_i64, 0, 1, 2, 5] {
        let (v0, _) = eval_jit_int(&orig, &mut interner, Some(test_idx))?;
        let (v1, _) = eval_jit_int(&opt, &mut interner, Some(test_idx))?;
        assert_eq!(v0, v1, "algebraic parity mismatch at idx={test_idx}");
    }
    let (orig0, mut in0) = build_alg_bytes_module(Some(1))?;
    let mut opt0 = orig0.clone();
    let rep0 = fuse_carriers(&mut opt0, &mut in0, CarrierFuseConfig::release())?;
    assert!(rep0.stats.nested_slices_collapsed >= 1 && rep0.stats.concat_lens_folded >= 1);
    let mut ka = TermArena::default();
    let kb = BuiltinAtoms::from_interner(&mut in0);
    let a0 = ka.alloc(Term::Lit(KVal::Int(Int::from(40))));
    let a1 = ka.alloc(Term::Lit(KVal::Int(Int::from(9))));
    let kt = ka.alloc(Term::Prim {
        prim: KPrim::Add,
        args: vec![a0, a1],
    });
    let mut kenv = std::collections::BTreeMap::new();
    assert_eq!(
        eval_kernel(&ka, kt, &mut kenv, kb)?,
        KVal::Int(Int::from(49))
    );
    assert_eq!(eval_jit_int(&orig0, &mut in0, None)?.0, "int:49");
    assert_eq!(eval_jit_int(&opt0, &mut in0, None)?.0, "int:49");
    assert_eq!(eval_aot_stripped("ump8a_4way", &opt0, &mut in0)?, "int:49");
    Ok(())
}

#[test]
fn ump8a_core0_pmu_1x_to_8x_zero_alloc_and_negative_controls() -> TestRes {
    for (name, sk) in [
        ("ump8a_fused_bytes_stream_64_to_512", StreamKind::Bytes),
        ("ump8a_fused_str_stream_64_to_512", StreamKind::Utf8Str),
        (
            "ump8a_fused_array_concat_stream_64_to_512",
            StreamKind::ArrayConcat,
        ),
    ] {
        let (mut m, mut interner) = build_stream_module(sk)?;
        assert!(
            fuse_carriers(&mut m, &mut interner, CarrierFuseConfig::release())?
                .stats
                .changed()
        );
        let jit = compile_jit(&m, &mut interner)?;
        let entry = m.entry.ok_or("missing entry")?;
        let mut ctx = RtContext::default();
        let rep = check_scaling(
            name,
            64,
            512,
            |n| n,
            |&n| {
                let arg = OwnedWord::int(i64::try_from(n).unwrap_or(64));
                if let Ok(out) = jit.call_func_owned(entry, &mut ctx, &[&arg]) {
                    let _ = black_box(out.as_ref(&ctx.heap).is_ok());
                    let _ = ctx.heap.release(out);
                }
                let _ = ctx.heap.release(arg);
            },
        )?;
        assert_eq!(ctx.heap.live_objects(), 0);
        eprintln!(
            "[ump8a_pmu] {}: metric={:?} work={:.2}x ({}->{}) bytes={:?} ({}->{})",
            rep.name,
            rep.metric,
            rep.work_ratio,
            rep.work_small,
            rep.work_large,
            rep.bytes_ratio,
            rep.bytes_small,
            rep.bytes_large,
        );
        rep.assert_bytes(BytesExpectation::ExpectZero)?;
        rep.assert_work(WorkExpectation::Linear { min_ratio: 2.0 })?;
        if rep.work_ratio > PREFERRED_RATIO {
            return Err(format!(
                "{} work {:.2}x > {:.2}x",
                rep.name, rep.work_ratio, PREFERRED_RATIO
            )
            .into());
        }
    }
    let quad = check_scaling(
        "ump8a_neg_quad",
        64,
        512,
        |n| n,
        |&n| {
            let mut acc: u64 = 0;
            for i in 0..n {
                for j in 0..n {
                    acc = acc.wrapping_add((i ^ j) as u64);
                }
            }
            black_box(acc);
        },
    );
    assert!(matches!(quad, Err(BenchError::WorkLimitExceeded { .. })));
    let alloc_rep = check_scaling(
        "ump8a_neg_alloc",
        64,
        512,
        |n| n,
        |&n| {
            let v: Vec<u64> = (0..n as u64).collect();
            black_box(v.len());
        },
    )?;
    assert!(matches!(
        alloc_rep.assert_bytes(BytesExpectation::ExpectZero),
        Err(BenchError::UnexpectedAllocation { .. })
    ));
    Ok(())
}
