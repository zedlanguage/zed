//! End-to-end UMP-8 (`stream_bridge` + `carrier_fuse` Law M5 + `codec_fuse` Law M6
//! and `verify_carrier_codec_cert`) driver release middle-end tests: `Release` vs `Off`,
//! 4-way differential parity, fail-closed tamper controls, and Core-0 PMU `1x -> 8x`.

#![forbid(unsafe_code)]

use std::error::Error;
use std::fs;

use zed_benchkit::{
    BenchError, BytesExpectation, CountingAllocator, PREFERRED_RATIO, WorkExpectation, black_box,
    check_scaling,
};
use zed_codegen::ffi_call::extract_elf_rpaths;
use zed_codegen::{COMPILER_SYMBOL_DENYLIST, JitConfig, JitModule, OptLevel, check_standalone_elf};
use zed_driver::SyntaxMode::DotAssign;
use zed_driver::middle_end::ump8_carrier_codec_pass::{
    Ump8Hooks, Ump8PassStats, run_ump8_carrier_codec_pass_with,
};
use zed_driver::middle_end::{MiddleEndReport, run_middle_end_with_certs};
use zed_driver::{
    BuildConfig, CompileConfig, MAX_STANDALONE_AOT_BYTES, MiddleEndLevel, OracleConfig, RunConfig,
    build_aot, compile_source, compile_source_with_mode, run_jit, verify_differential_with_mode,
};
use zed_intern::Interner;
use zed_num::Int;
use zed_opt::carrier_fuse::{CarrierFuseError, fuse_carriers};
use zed_opt::codec_fuse::{CodecFuseError, fuse_codec_pipelines};
use zed_opt::stream_bridge::{
    StreamBridgeCert, StreamBridgeError, StreamBridgeSite, StreamSourceKind, StreamTerminalKind,
    fuse_stream_pipelines,
};
use zed_rt::{OwnedWord, RtContext};
use zed_span::Span;
use zed_verify::CarrierCodecCertError;
use zed_zir::{
    ConstVal, EdgeFact, FuncId, ModuleBuilder, NodeId, NodeKind, ParamSpec, PrimOp, RegionId,
    RegionKind, ValueId, ZirError, ZirModule, ZirType, plan_module_rc,
};

#[global_allocator]
static ALLOC: CountingAllocator = CountingAllocator;

type TestRes = Result<(), Box<dyn Error>>;
const SP: Span = Span::synthetic();

const UMP8_E2E_SOURCE: &str = r#"
hex_nib(b: int) -> int = if b >= 48 && b <= 57 { b - 48 } else if b >= 97 && b <= 102 { b - 87 } else { 0 };
hex_ch(nib: int) -> int = if nib < 10 { 48 + nib } else { 87 + nib };
codec_hex_tlv(n: int) -> int {
  raw = loop i { initial out: [int] = []; while i < n; tag = i mod 7 + 1; val = i * 13 mod 127;
    a = out.push(hex_ch(tag div 16)).push(hex_ch(tag mod 16));
    out' = a.push(hex_ch(val div 16)).push(hex_ch(val mod 16)); out' };
  pairs = raw.len div 2;
  dec = loop j { initial buf: [int] = []; while j < pairs;
    hi = hex_nib(raw[j * 2] else #outOfBounds -> 0); lo = hex_nib(raw[j * 2 + 1] else #outOfBounds -> 0);
    buf' = buf.push(hi * 16 + lo); buf' };
  loop pos { initial idx = 0; initial acc = 0; while idx + 1 < dec.len;
    t = dec[idx] else #outOfBounds -> 0; v = dec[idx + 1] else #outOfBounds -> 0;
    acc' = acc + t * 3 + v; idx' = idx + 2; acc' }
}
fused_stream_sum(n: int) -> int {
  xs = loop i { initial out: [int] = []; while i < n; out' = out.push(i * 3 + 1); out' };
  loop j { initial acc = 0; while j < xs.len; v = xs[j] else #outOfBounds -> 0;
    acc' = if v mod 2 == 1 { acc + v } else { acc }; acc' }
}
main() -> int = codec_hex_tlv(16) + fused_stream_sum(24);
"#;

const UMP8_PMU_SOURCE: &str = r#"
bench_carrier_stream(n: int) -> int {
  xs = loop i { initial out: [int] = []; while i < n; out' = out.push((i * 5 + 3) mod 97); out' };
  loop j { initial acc = 0; while j < xs.len; v = xs[j] else #outOfBounds -> 0; acc' = acc + v; acc' }
}
bench_range_stream(n: int) -> int = loop i {
  initial acc = 0; while i < n; v = i * 3 + 1; acc' = if v mod 2 == 1 { acc + v } else { acc }; acc'
};
main() -> int = bench_carrier_stream(32) + bench_range_stream(32);
"#;

fn ef(ty: ZirType) -> EdgeFact {
    EdgeFact::typed(ty)
}
fn ci(b: &mut ModuleBuilder, r: RegionId, v: i64, f: &EdgeFact) -> Result<ValueId, ZirError> {
    Ok(b.emit_const(r, ConstVal::Int(Int::from(v)), f.clone(), SP)?
        .1)
}
fn pr(
    b: &mut ModuleBuilder,
    r: RegionId,
    op: PrimOp,
    ins: &[ValueId],
    f: &EdgeFact,
) -> Result<ValueId, ZirError> {
    Ok(b.emit_prim(r, op, ins, f.clone(), SP)?.1)
}
fn guarded_theta(
    b: &mut ModuleBuilder,
    mr: RegionId,
    cond: ValueId,
    body: RegionId,
    init: &[ValueId],
    empty: ValueId,
    types: &[EdgeFact],
) -> Result<ValueId, ZirError> {
    let (fb, _) = b.create_region(RegionKind::GammaBranch, &[])?;
    b.set_region_results(fb, &[empty])?;
    let (tb, _) = b.create_region(RegionKind::GammaBranch, &[])?;
    let outs = b
        .emit_node(tb, NodeKind::Theta { body }, init, types, SP)?
        .1;
    b.set_region_results(tb, &[outs[1]])?;
    Ok(
        b.emit_gamma(mr, cond, &[], &[fb, tb], &[types[1].clone()], SP)?
            .1[0],
    )
}

#[test]
fn ump8_driver_e2e_release_vs_off_and_4way_parity() -> TestRes {
    let rel = compile_source("ump8_rel", UMP8_E2E_SOURCE, CompileConfig::default())?;
    let off = compile_source(
        "ump8_off",
        UMP8_E2E_SOURCE,
        CompileConfig::at(MiddleEndLevel::Off),
    )?;
    assert!(rel.middle_end.as_ref().is_some_and(|m| m.applied));
    assert_eq!(
        off.middle_end.as_ref().and_then(|m| m.skipped),
        Some("disabled")
    );
    let o_rel = run_jit(&rel, &RunConfig::default(), None)?;
    let o_off = run_jit(&off, &RunConfig::default(), None)?;
    assert_eq!(o_rel.canonical, o_off.canonical);
    assert_eq!((o_rel.live_objects, o_off.live_objects), (0, 0));

    let d = verify_differential_with_mode(
        "ump8_4way",
        UMP8_E2E_SOURCE,
        &OracleConfig::default(),
        DotAssign,
    )?;
    assert_eq!(
        [
            &d.kernel_canonical,
            &d.jit_pre_pe_canonical,
            &d.jit_post_pe_canonical,
            &d.aot_canonical
        ],
        [&o_rel.canonical; 4]
    );
    assert!(d.aot_size_bytes < MAX_STANDALONE_AOT_BYTES);

    let elf_u = compile_source_with_mode(
        "ump8_elf",
        UMP8_E2E_SOURCE,
        CompileConfig::default(),
        DotAssign,
    )?;
    let elf_p = std::env::temp_dir().join(format!("zed_ump8_elf_{}.bin", std::process::id()));
    let _ = fs::remove_file(&elf_p);
    let mut bcfg = BuildConfig::new(elf_p.clone());
    bcfg.strip = true;
    let _ = build_aot(&elf_u, &bcfg)?;
    let bytes = fs::read(&elf_p)?;
    let _ = fs::remove_file(&elf_p);
    let audit = check_standalone_elf(
        &bytes,
        COMPILER_SYMBOL_DENYLIST,
        Some(MAX_STANDALONE_AOT_BYTES),
    )?;
    assert!(audit.total_bytes < MAX_STANDALONE_AOT_BYTES && audit.debug_bytes == 0);
    assert!(extract_elf_rpaths(&bytes)?.is_empty());
    eprintln!(
        "[ump8_e2e] canonical={} stripped_elf={} B live_objects=0",
        d.aot_canonical, audit.total_bytes
    );
    Ok(())
}

fn build_carrier_slice_module() -> Result<(ZirModule, Interner), ZirError> {
    let (mut b, mut int) = (ModuleBuilder::new(), Interner::new());
    let _ = int.intern("outOfBounds");
    let (fi, fby) = (ef(ZirType::Int), ef(ZirType::Bytes));
    let (fid, r, _) = b.begin_function(int.intern("main"), &[], true, SP)?;
    b.set_entry(fid);
    let (c1, c4, c6) = (
        ci(&mut b, r, 1, &fi)?,
        ci(&mut b, r, 4, &fi)?,
        ci(&mut b, r, 6, &fi)?,
    );
    let raw = b
        .emit_const(
            r,
            ConstVal::Bytes(vec![10, 20, 30, 40, 50, 60]),
            fby.clone(),
            SP,
        )?
        .1;
    let s1 = pr(&mut b, r, PrimOp::BytesSlice, &[raw, c1, c6], &fby)?;
    let s2 = pr(&mut b, r, PrimOp::BytesSlice, &[s1, c1, c4], &fby)?;
    let got = pr(&mut b, r, PrimOp::BytesGet, &[s2, c1], &fi)?;
    b.set_region_results(r, &[got])?;
    Ok((b.finish(), int))
}

fn build_codec_pair_module() -> Result<(ZirModule, Interner), ZirError> {
    let (mut b, mut int) = (ModuleBuilder::new(), Interner::new());
    let (fi, fb, fby) = (ef(ZirType::Int), ef(ZirType::Bool), ef(ZirType::Bytes));
    let fa = ef(ZirType::Array(Box::new(ZirType::Int)));
    let (fid, mr, mp) =
        b.begin_function(int.intern("codec_main"), &[ParamSpec::new(fby)], true, SP)?;
    b.set_entry(fid);
    let (c0, c1, c10) = (
        ci(&mut b, mr, 0, &fi)?,
        ci(&mut b, mr, 1, &fi)?,
        ci(&mut b, mr, 10, &fi)?,
    );
    let rlen = pr(&mut b, mr, PrimOp::BytesLen, &[mp[0]], &fi)?;
    let earr = pr(&mut b, mr, PrimOp::ArrayMake, &[], &fa)?;
    let (pb, pp) = b.create_region(
        RegionKind::ThetaBody,
        &[ParamSpec::new(fi.clone()), ParamSpec::new(fa.clone())],
    )?;
    let bv = pr(&mut b, pb, PrimOp::BytesGet, &[mp[0], pp[0]], &fi)?;
    let p1 = pr(&mut b, pb, PrimOp::Add, &[bv, c1], &fi)?;
    let na = pr(&mut b, pb, PrimOp::ArrayPush, &[pp[1], p1], &fa)?;
    let ni = pr(&mut b, pb, PrimOp::Add, &[pp[0], c1], &fi)?;
    let pc = pr(&mut b, pb, PrimOp::Lt, &[ni, rlen], &fb)?;
    b.set_region_results(pb, &[pc, ni, na])?;
    let p_cond = pr(&mut b, mr, PrimOp::Gt, &[rlen, c0], &fb)?;
    let buf = guarded_theta(&mut b, mr, p_cond, pb, &[c0, earr], earr, &[fi.clone(), fa])?;
    let blen = pr(&mut b, mr, PrimOp::ArrayLen, &[buf], &fi)?;
    let c_cond = pr(&mut b, mr, PrimOp::Gt, &[blen, c0], &fb)?;
    let (cb, cp) = b.create_region(
        RegionKind::ThetaBody,
        &[ParamSpec::new(fi.clone()), ParamSpec::new(fi.clone())],
    )?;
    let el = pr(&mut b, cb, PrimOp::ArrayGet, &[buf, cp[0]], &fi)?;
    let sum = pr(&mut b, cb, PrimOp::Add, &[cp[1], el], &fi)?;
    let cn = pr(&mut b, cb, PrimOp::Add, &[cp[0], c1], &fi)?;
    let ib = pr(&mut b, cb, PrimOp::Lt, &[cn, blen], &fb)?;
    let uc = pr(&mut b, cb, PrimOp::Lt, &[sum, c10], &fb)?;
    let cc = pr(&mut b, cb, PrimOp::And, &[ib, uc], &fb)?;
    b.set_region_results(cb, &[cc, cn, sum])?;
    let res = guarded_theta(&mut b, mr, c_cond, cb, &[c0, c0], c0, &[fi.clone(), fi])?;
    b.set_region_results(mr, &[res])?;
    Ok((b.finish(), int))
}

type PassRes = Result<Ump8PassStats, Box<dyn Error>>;
fn run_h(m: &mut ZirModule, int: &Interner, allow: bool, hooks: Ump8Hooks) -> PassRes {
    let (mut rc, mut rep) = (plan_module_rc(m)?, MiddleEndReport::default());
    Ok(run_ump8_carrier_codec_pass_with(
        m, &mut rc, int, allow, &mut rep, hooks,
    )?)
}

fn assert_rejects_unchanged(orig: &ZirModule, int: &Interner, hooks: Ump8Hooks) -> TestRes {
    let mut cand = orig.clone();
    assert!(run_h(&mut cand, int, true, hooks).is_err() && &cand == orig);
    Ok(())
}

fn dummy_sb_site() -> StreamBridgeSite {
    StreamBridgeSite {
        original_consumer: NodeId(0),
        fused_node: Some(NodeId(0)),
        source_kind: StreamSourceKind::StreamPlanSource { plan_index: 0 },
        stages: Vec::new(),
        terminal: StreamTerminalKind::StreamPlanFused,
        elided_intermediates: 1,
        elided_meta: Vec::new(),
    }
}

#[test]
fn ump8_fail_closed_stage_tamper_and_guard_controls() -> TestRes {
    let ((orig, int), def) = (build_carrier_slice_module()?, Ump8Hooks::default);
    let mut m = orig.clone();
    assert!(!run_h(&mut m, &int, false, def())?.changed());
    let mut cm = orig.clone();
    cm.cryptosafe_funcs.push(FuncId(0));
    assert!(!run_h(&mut cm, &int, true, def())?.changed());

    let bad = [
        Ump8Hooks {
            stream_bridge: |_, _| Err(StreamBridgeError::InvalidZir(ZirError::EmptyGraph)),
            ..def()
        },
        Ump8Hooks {
            carrier_fuse: |_, _, _| Err(CarrierFuseError::InvalidZir(ZirError::EmptyGraph)),
            ..def()
        },
        Ump8Hooks {
            carrier_fuse: |m_, i_, c_| {
                let mut r = fuse_carriers(m_, i_, c_)?;
                r.certs.clear();
                Ok(r)
            },
            ..def()
        },
        Ump8Hooks {
            codec_fuse: |_, _, _| Err(CodecFuseError::Zir(ZirError::EmptyGraph)),
            ..def()
        },
        Ump8Hooks {
            verify_carrier_codec: |_, _, _, _| Err(CarrierCodecCertError::EmptyStageChain),
            ..def()
        },
        Ump8Hooks {
            stream_bridge: |m_, c_| {
                let mut o = fuse_stream_pipelines(m_, c_)?;
                o.report.total_elided_streams = 1;
                o.report.fused_sites.push(dummy_sb_site());
                Ok(o)
            },
            ..def()
        },
    ];
    for h in bad {
        assert_rejects_unchanged(&orig, &int, h)?;
    }

    let s2 = run_h(&mut m, &int, true, def())?;
    assert!(s2.changed() && s2.carrier_laws_applied >= 1 && s2.certs_verified >= 2);
    let (codec_orig, codec_int) = build_codec_pair_module()?;
    let no_cert = Ump8Hooks {
        codec_fuse: |m_, i_, c_| {
            let mut r = fuse_codec_pipelines(m_, i_, c_)?;
            r.cert = None;
            Ok(r)
        },
        ..def()
    };
    assert_rejects_unchanged(&codec_orig, &codec_int, no_cert)?;
    let s3 = run_h(&mut codec_orig.clone(), &codec_int, true, def())?;
    assert!(s3.changed() && s3.codec_stages_fused >= 1 && s3.certs_verified >= 2);
    let sb_ok = Ump8Hooks {
        stream_bridge: |m_, c_| {
            let mut o = fuse_stream_pipelines(m_, c_)?;
            o.report.total_elided_streams = 1;
            o.report.fused_sites.push(dummy_sb_site());
            o.cert = StreamBridgeCert::build(o.cert.before_digest, o.cert.after_digest, &o.report);
            Ok(o)
        },
        ..def()
    };
    assert_eq!(
        run_h(&mut orig.clone(), &int, true, sb_ok)?.stream_pipelines_fused,
        1
    );
    let bad_c = Ump8Hooks {
        codec_fuse: |m_, i_, c_| {
            let mut r = fuse_codec_pipelines(m_, i_, c_)?;
            if let Some(x) = r.cert.as_mut() {
                x.stages.clear();
            }
            Ok(r)
        },
        ..def()
    };
    assert_rejects_unchanged(&codec_orig, &codec_int, bad_c)?;
    let bad_post = Ump8Hooks {
        codec_fuse: |m_, i_, c_| {
            let r = fuse_codec_pipelines(m_, i_, c_)?;
            m_.nodes = Default::default();
            Ok(r)
        },
        ..def()
    };
    assert_rejects_unchanged(&orig, &int, bad_post)?;
    let mut bu = compile_source(
        "ump8_bad",
        "main(x: int) -> int = x;",
        CompileConfig::default(),
    )?;
    let rm = &mut bu.staged.residual.as_mut().ok_or("res")?.residual_module;
    let mut no_entry = rm.clone();
    if let Some(r) = no_entry
        .funcs
        .get(FuncId(0))
        .and_then(|f| no_entry.regions.get_mut(f.body))
    {
        r.nodes.clear();
    }
    assert_eq!(
        run_h(&mut no_entry, &bu.interner, true, sb_ok)?.stream_pipelines_fused,
        1
    );
    rm.cryptosafe_funcs = rm.funcs.iter_enumerated().map(|(id, _)| id).collect();
    rm.regions = Default::default();
    assert!(
        run_middle_end_with_certs(&mut bu.staged, &bu.interner, MiddleEndLevel::Release).is_err()
    );
    Ok(())
}

#[test]
fn ump8_core0_pmu_1x_to_8x_zero_alloc_and_negative_controls() -> TestRes {
    let unit = compile_source("ump8_pmu", UMP8_PMU_SOURCE, CompileConfig::default())?;
    let res = unit.staged.residual.as_ref().ok_or("missing residual")?;
    let jcfg = JitConfig {
        opt_level: OptLevel::Speed,
        ..JitConfig::default()
    };
    let jit = JitModule::compile(&res.residual_module, &res.residual_rc_plan, jcfg)?;

    for fn_name in ["bench_carrier_stream", "bench_range_stream"] {
        let fid = res
            .residual_module
            .funcs
            .iter_enumerated()
            .find(|(_, f)| unit.interner.resolve(f.name) == Some(fn_name))
            .map(|(id, _)| id)
            .ok_or("missing benchmark fn")?;
        let mut ctx = RtContext::default();
        let rep = check_scaling(
            fn_name,
            64,
            512,
            |n| n,
            |&n| {
                let arg = OwnedWord::int(i64::try_from(n).unwrap_or(64));
                if let Ok(out) = jit.call_func_owned(fid, &mut ctx, &[&arg]) {
                    let _ = (
                        black_box(out.as_ref(&ctx.heap).is_ok()),
                        ctx.heap.release(out),
                    );
                }
                let _ = ctx.heap.release(arg);
            },
        )?;
        assert_eq!(ctx.heap.live_objects(), 0);
        eprintln!(
            "[ump8_drv_pmu] {} {:?} {:.2}x ({}->{}) b={:?}",
            rep.name, rep.metric, rep.work_ratio, rep.work_small, rep.work_large, rep.bytes_ratio
        );
        rep.assert_bytes(BytesExpectation::ExpectZero)?;
        rep.assert_work(WorkExpectation::Linear { min_ratio: 2.0 })?;
        assert!(
            rep.work_ratio <= PREFERRED_RATIO,
            "{} {:.2}x",
            rep.name,
            rep.work_ratio
        );
    }

    let quad = check_scaling(
        "ump8_drv_neg_quad",
        64,
        512,
        |n| n,
        |&n| {
            let mut acc = 0u64;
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
        "ump8_drv_neg_alloc",
        64,
        512,
        |n| n,
        |&n| {
            black_box((0..n as u64).collect::<Vec<u64>>().len());
        },
    )?;
    assert!(matches!(
        alloc_rep.assert_bytes(BytesExpectation::ExpectZero),
        Err(BenchError::UnexpectedAllocation { .. })
    ));
    Ok(())
}
