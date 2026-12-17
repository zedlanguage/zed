//! UMP-8B: Multi-Stage Allocation-Less Push-Automaton Codec Fusion (Law M6).
//! 3-stage (`Bytes -> hex_decode -> parse_tlv_records -> sum_tagged`) & 4-stage
//! (`Bytes -> rle_expand (nested Theta) -> parse_csv_records -> where -> fold`)
//! 4-way parity (`zed-kernel == Pre-UMP JIT == Post-UMP JIT == stripped AOT ELF`),
//! `0 B` heap allocs, Core-0 PMU `1x -> 8x` scaling, and fail-closed negatives.

#![forbid(unsafe_code)]

use std::cell::RefCell;
use std::collections::BTreeMap;
use std::error::Error;
use std::fs;
use std::hint::black_box;
use std::path::PathBuf;
use std::process::Command;
use std::sync::atomic::{AtomicU64, Ordering};

use zed_benchkit::{
    BytesExpectation, CountingAllocator, PREFERRED_RATIO, ScalingReport, WorkExpectation,
    check_scaling,
};
use zed_codegen::{
    AotConfig, AtomTable, COMPILER_SYMBOL_DENYLIST, JitConfig, JitModule, LinkConfig, OptLevel,
    emit_module_object, find_disallowed_symbols, link_executable, rt_owned,
};
use zed_hash::Digest;
use zed_intern::Interner;
use zed_kernel::{BuiltinAtoms, Prim as KPrimOp, Term, TermArena, Value, eval as eval_kernel};
use zed_num::Int;
use zed_opt::codec_fuse::{
    CarrierKind, CodecFuseConfig, CodecStageSummary, RejectReason, StageRole,
    compute_codec_fuse_cert_digest, fuse_codec_pipelines, verify_codec_fuse_cert,
};
use zed_rt::{RtContext, RtStats};
use zed_zir::{FuncId, ZirModule, plan_module_rc, validate_module, verify_rc_balance};

#[global_allocator]
static ALLOC: CountingAllocator = CountingAllocator;

type Res<T> = Result<T, Box<dyn Error>>;
const O1_MAX_WORK: f64 = 1.5;
static AOT_SEQ: AtomicU64 = AtomicU64::new(0);

struct TempDir(PathBuf);
impl TempDir {
    fn new(tag: &str) -> Res<Self> {
        let seq = AOT_SEQ.fetch_add(1, Ordering::Relaxed);
        let dir =
            std::env::temp_dir().join(format!("zed-ump8b-{tag}-{}-{seq}", std::process::id()));
        fs::create_dir_all(&dir)?;
        Ok(Self(dir))
    }
}
impl Drop for TempDir {
    fn drop(&mut self) {
        let _ = fs::remove_dir_all(&self.0);
    }
}

mod ump8b_common;
use ump8b_common::{build_3stage_hex_tlv, build_4stage_rle_csv};

fn compile_jit(module: &ZirModule, opt: OptLevel) -> Res<JitModule> {
    validate_module(module)?;
    let rc = plan_module_rc(module)?;
    verify_rc_balance(module, &rc)?;
    let cfg = JitConfig {
        opt_level: opt,
        enable_proof_opts: opt == OptLevel::Speed,
        atoms: AtomTable::default(),
    };
    Ok(JitModule::compile(module, &rc, cfg)?)
}

fn run_jit(jit: &JitModule, entry: FuncId, payload: Option<&[u8]>) -> Res<(String, RtStats)> {
    let mut ctx = RtContext::default();
    let arg = payload.map(|p| ctx.heap.alloc_bytes_owned(p)).transpose()?;
    let before = ctx.heap.stats().total_allocs;
    let out = match arg.as_ref() {
        Some(a) => jit.call_func_owned(entry, &mut ctx, &[a])?,
        None => jit.call_func_owned(entry, &mut ctx, &[])?,
    };
    let mut stats = ctx.heap.stats();
    stats.total_allocs = stats.total_allocs.saturating_sub(before);
    let text = rt_owned::format_word_ref_canonical(&ctx, out.as_ref(&ctx.heap)?)?;
    ctx.heap.release(out)?;
    if let Some(a) = arg {
        ctx.heap.release(a)?;
    }
    assert_eq!(ctx.heap.live_objects(), 0, "RC leak in JIT execution");
    Ok((text, stats))
}

fn eval_aot_stripped(tag: &str, module: &ZirModule, interner: &Interner) -> Res<String> {
    validate_module(module)?;
    let rc = plan_module_rc(module)?;
    verify_rc_balance(module, &rc)?;
    let obj = emit_module_object(module, &rc, None, Some(interner), &AotConfig::default())?;
    assert!(find_disallowed_symbols(&obj.bytes, COMPILER_SYMBOL_DENYLIST)?.is_empty());
    let tmp = TempDir::new(tag)?;
    let bin = link_executable(&obj, &LinkConfig::new(tmp.0.join(tag)))?;
    assert!(bin.stripped && bin.size_bytes < 1_000_000);
    let out = Command::new(&bin.path).output()?;
    assert_eq!(
        out.status.code(),
        Some(0),
        "{tag}: {}",
        String::from_utf8_lossy(&out.stderr)
    );
    Ok(String::from_utf8(out.stdout)?.trim().to_owned())
}

fn eval_kernel_sum(interner: &mut Interner, vals: &[i64]) -> Res<String> {
    let mut arena = TermArena::new();
    let mut acc = arena.alloc(Term::Lit(Value::Int(Int::from(0_i64))));
    for &v in vals {
        let tv = arena.alloc(Term::Lit(Value::Int(Int::from(v))));
        acc = arena.alloc(Term::Prim {
            prim: KPrimOp::Add,
            args: vec![acc, tv],
        });
    }
    let kval = eval_kernel(
        &arena,
        acc,
        &mut BTreeMap::new(),
        BuiltinAtoms::from_interner(interner),
    )?;
    match kval {
        Value::Int(ref n) => Ok(format!("int:{n}")),
        other => Err(format!("unexpected kernel value: {other:?}").into()),
    }
}

fn assert_scaling(
    rep: &ScalingReport,
    b: BytesExpectation,
    w: WorkExpectation,
    max_w: f64,
) -> Res<()> {
    eprintln!(
        "[ump8b_codec_fuse_pmu] {}: metric={:?} work={:.2}x ({}->{}) bytes={:?} ({}->{})",
        rep.name,
        rep.metric,
        rep.work_ratio,
        rep.work_small,
        rep.work_large,
        rep.bytes_ratio,
        rep.bytes_small,
        rep.bytes_large,
    );
    rep.assert_bytes(b)?;
    rep.assert_work(w)?;
    assert!(
        rep.work_ratio <= max_w,
        "{} work {:.2}x > {:.2}x",
        rep.name,
        rep.work_ratio,
        max_w
    );
    Ok(())
}

#[test]
fn parity_3stage_hex_tlv_4way_and_edge_cases() -> Res<()> {
    let mut interner = Interner::new();
    let mut m = build_3stage_hex_tlv(&mut interner, Some(b"012a0263010f"), false)?;
    let before = m.clone();
    let entry = before.entry.ok_or("missing entry")?;
    let (pre_out, pre_st) = run_jit(&compile_jit(&before, OptLevel::Fast)?, entry, None)?;
    assert!(pre_st.total_allocs > 1);
    let res = fuse_codec_pipelines(&mut m, &interner, &CodecFuseConfig::release())?;
    assert_eq!(
        (res.report.stages_fused, res.report.buffers_eliminated),
        (2, 2)
    );
    verify_codec_fuse_cert(
        &before,
        &m,
        &interner,
        res.cert.as_ref().ok_or("missing cert")?,
    )?;
    let (post_out, _) = run_jit(&compile_jit(&m, OptLevel::Speed)?, entry, None)?;
    let aot_out = eval_aot_stripped("hex_tlv_3stage", &m, &interner)?;
    let kern_out = eval_kernel_sum(&mut interner, &[42, 15])?;
    assert_eq!([&pre_out, &post_out, &aot_out], [&kern_out; 3]);

    let mut mp = build_3stage_hex_tlv(&mut interner, None, false)?;
    let mp_pre = mp.clone();
    assert_eq!(
        fuse_codec_pipelines(&mut mp, &interner, &CodecFuseConfig::release())?
            .report
            .stages_fused,
        2
    );
    let (j_pre, j_post) = (
        compile_jit(&mp_pre, OptLevel::Fast)?,
        compile_jit(&mp, OptLevel::Speed)?,
    );
    let e2 = mp.entry.ok_or("missing entry")?;
    for case in [
        &b""[..],
        b"01",
        b"012",
        b"01zz0105",
        b"020a",
        b"010101020103",
    ] {
        let (a, _) = run_jit(&j_pre, e2, Some(case))?;
        let (b_out, st) = run_jit(&j_post, e2, Some(case))?;
        assert_eq!(a, b_out);
        assert_eq!(st.total_allocs, 0);
    }
    Ok(())
}

#[test]
fn parity_4stage_rle_csv_4way_and_pmu_linear_zero_alloc() -> Res<()> {
    let mut interner = Interner::new();
    let payload = [2_u8, 15, 2, 20, 2, 5, 0, 99];
    let mut m = build_4stage_rle_csv(&mut interner, Some(&payload))?;
    let before = m.clone();
    let entry = before.entry.ok_or("missing entry")?;
    let (pre_out, pre_st) = run_jit(&compile_jit(&before, OptLevel::Fast)?, entry, None)?;
    assert!(pre_st.total_allocs > 1);
    let res = fuse_codec_pipelines(&mut m, &interner, &CodecFuseConfig::release())?;
    assert_eq!(
        (res.report.stages_fused, res.report.buffers_eliminated),
        (3, 3)
    );
    verify_codec_fuse_cert(
        &before,
        &m,
        &interner,
        res.cert.as_ref().ok_or("missing cert")?,
    )?;
    let (post_out, _) = run_jit(&compile_jit(&m, OptLevel::Speed)?, entry, None)?;
    let aot_out = eval_aot_stripped("rle_csv_4stage", &m, &interner)?;
    let kern_out = eval_kernel_sum(&mut interner, &[15, 20])?;
    assert_eq!([&pre_out, &post_out, &aot_out], [&kern_out; 3]);

    let mut mp = build_4stage_rle_csv(&mut interner, None)?;
    let mp_pre = mp.clone();
    assert_eq!(
        fuse_codec_pipelines(&mut mp, &interner, &CodecFuseConfig::release())?
            .report
            .stages_fused,
        3
    );
    let (j_pre, j_post) = (
        compile_jit(&mp_pre, OptLevel::Fast)?,
        compile_jit(&mp, OptLevel::Speed)?,
    );
    let e2 = mp.entry.ok_or("missing entry")?;
    let mk_rle = |n: usize| -> Vec<u8> {
        (0..n)
            .flat_map(|i| [2_u8, if i % 2 == 0 { 15 } else { 5 }])
            .collect()
    };
    let p1 = mk_rle(64);
    let (u1, u_st) = run_jit(&j_pre, e2, Some(&p1))?;
    let (f1, f_st) = run_jit(&j_post, e2, Some(&p1))?;
    assert_eq!(u1, f1);
    assert!(u_st.total_allocs > 0 && f_st.total_allocs == 0);

    let ctx = RefCell::new(RtContext::default());
    let rep = check_scaling(
        "ump8b_4stage_fused_jit_zero_alloc_1x_to_8x",
        512,
        5,
        |n| {
            ctx.borrow_mut()
                .heap
                .alloc_bytes_owned(&mk_rle(n))
                .unwrap_or_else(|_| unreachable!())
        },
        |arg| {
            let mut c = ctx.borrow_mut();
            let out = j_post
                .call_func_owned(e2, &mut c, &[arg])
                .unwrap_or_else(|_| unreachable!());
            let v = out.as_int();
            let _ = c.heap.release(out);
            black_box(v)
        },
    )?;
    assert_scaling(
        &rep,
        BytesExpectation::ExpectZero,
        WorkExpectation::Linear { min_ratio: 5.0 },
        PREFERRED_RATIO,
    )
}

#[test]
fn pmu_o1_cert_digest_and_fail_closed_negatives() -> Res<()> {
    let stages = vec![CodecStageSummary {
        func: FuncId(0),
        producer_role: StageRole::Producer1ToN,
        consumer_role: StageRole::ConsumerNTo1,
        carrier: CarrierKind::Bytes,
        emit_sites_rewritten: 1,
        carried_state_slots: 3,
        has_early_stop: false,
    }];
    let (d1, d2) = (
        Digest::from_bytes([0x11; 32]),
        Digest::from_bytes([0x22; 32]),
    );
    let rep = check_scaling(
        "ump8b_cert_digest_o1_zero_alloc",
        8,
        5,
        |_n| (),
        |()| black_box(compute_codec_fuse_cert_digest(d1, d2, &stages, 1)),
    )?;
    assert_scaling(
        &rep,
        BytesExpectation::ExpectZero,
        WorkExpectation::Sublinear {
            max_ratio: O1_MAX_WORK,
        },
        O1_MAX_WORK,
    )?;

    let mut interner = Interner::new();
    let mut m_esc = build_3stage_hex_tlv(&mut interner, Some(b"012a"), true)?;
    let r_esc = fuse_codec_pipelines(&mut m_esc, &interner, &CodecFuseConfig::release())?;
    assert!(
        r_esc
            .report
            .rejections
            .contains(&RejectReason::EscapingIntermediate)
    );

    let quad = check_scaling(
        "ump8b_neg_quadratic",
        64,
        3,
        |n| n,
        |&n| {
            let mut acc = 0_u64;
            for i in 0..n as u64 {
                for j in 0..n as u64 {
                    acc = acc.wrapping_add(i ^ j);
                }
            }
            black_box(acc)
        },
    );
    assert!(quad.is_err());
    let alloc_rep = check_scaling(
        "ump8b_neg_unexpected_alloc",
        64,
        3,
        |n| n,
        |&n| black_box(vec![0_u8; n * 8]),
    )?;
    assert!(
        alloc_rep
            .assert_bytes(BytesExpectation::ExpectZero)
            .is_err()
    );
    Ok(())
}
