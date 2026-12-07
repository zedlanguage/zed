//! Hardware-PMU `1x -> 8x` scaling benchmarks for `R9-02c/data-formats`
//! (`zed/lib/formats*.zed`):
//! 1. Pure-Zed BSON 1.1, MessagePack + RFC 8949 CBOR, and Protobuf v2/v3 batch
//!    encode/validate round-trips (`<= 9.0x` preferred, `MustAllocate`, `live_objects() == 0`).
//! 2. Pure-Zed Safe Data-Only Python Pickle v4 decode + NumPy `.npy` & Arrow/Parquet
//!    columnar wire batch round-trip (`<= 9.0x` preferred, `MustAllocate`).
//! 3. `O(1)` zero-allocation format magic/header sniffer (`formats.zed::fmt_bench_sniff_o1`)
//!    over pre-built `N = 256 -> 2,048` byte buffers (`<= 1.5x`, `0 -> 0 B` `ExpectZero`).
//! 4. Negative controls proving quadratic `WorkLimitExceeded`, `ExpectZero`
//!    `UnexpectedAllocation`, and `SublinearLimitExceeded` fail deterministically.

#![forbid(unsafe_code)]

use std::error::Error;
use std::fs;
use std::path::PathBuf;

use zed_benchkit::{
    BenchError, BytesExpectation, CountingAllocator, HARD_LIMIT_RATIO, PREFERRED_RATIO,
    ScalingReport, WorkExpectation, black_box, check_scaling,
};
use zed_codegen::{AtomTable, JitConfig, JitModule, OptLevel};
use zed_intern::{Interner, SymId};
use zed_rt::{DEFAULT_STACK_LIMIT, OwnedWord, RtContext, Word};
use zed_span::FileId;
use zed_stage::{StageLimits, compile_unit_interleaved};

#[global_allocator]
static ALLOC: CountingAllocator = CountingAllocator;

type BenchRes = Result<(), Box<dyn Error>>;

const LINEAR_WORK_CAP: f64 = if cfg!(debug_assertions) {
    HARD_LIMIT_RATIO
} else {
    PREFERRED_RATIO
};

struct PrecompiledLib {
    jit: JitModule,
    interner: Interner,
}

impl PrecompiledLib {
    fn compile(rel_path: &str) -> Result<Self, Box<dyn Error>> {
        let path = PathBuf::from(env!("CARGO_MANIFEST_DIR"))
            .join("../../zed/lib")
            .join(rel_path);
        let src = fs::read_to_string(path)?;
        let mut interner = Interner::new();
        let staged =
            compile_unit_interleaved(FileId(0), &src, &mut interner, StageLimits::default())?;
        assert!(staged.parsed.errors.is_empty(), "{rel_path} parse errors");
        assert!(
            staged.resolved.errors.is_empty(),
            "{rel_path} resolve errors"
        );
        assert!(!staged.typed.has_errors(), "{rel_path} type errors");
        let elab = staged.elaborated.as_ref().ok_or("missing elaborated")?;
        let atoms = AtomTable::from_interner(&mut interner);
        let jit = JitModule::compile(
            &elab.module,
            &elab.rc_plan,
            JitConfig {
                atoms,
                opt_level: OptLevel::Speed,
                ..JitConfig::default()
            },
        )?;
        Ok(Self { jit, interner })
    }

    fn sym(&self, fn_name: &str) -> Result<SymId, Box<dyn Error>> {
        self.interner
            .get(fn_name)
            .ok_or_else(|| format!("missing `{fn_name}`").into())
    }
}

fn run_i64_entry(ctx: &mut RtContext, lib: &PrecompiledLib, sym: SymId, n: usize) -> i64 {
    let mut err_msg: Option<String> = None;
    let mut out_val: i64 = -1;
    let arg_res = i64::try_from(n)
        .map_err(|e| e.to_string())
        .and_then(|v| OwnedWord::from_scalar(Word::int(v)).map_err(|e| e.to_string()));
    match arg_res {
        Ok(arg) => match lib.jit.call_by_name_owned(sym, ctx, &[&arg]) {
            Ok(out) => {
                match out.as_ref(&ctx.heap) {
                    Ok(wref) => match wref.as_int() {
                        Some(v) => out_val = v,
                        None => err_msg = Some("non-int JIT result".to_owned()),
                    },
                    Err(e) => err_msg = Some(e.to_string()),
                }
                if let Err(e) = ctx.heap.release(out) {
                    err_msg = Some(e.to_string());
                }
            }
            Err(e) => err_msg = Some(e.to_string()),
        },
        Err(e) => err_msg = Some(e),
    }
    assert_eq!(err_msg, None, "JIT entry call failed");
    assert_eq!(ctx.heap.live_objects(), 0, "RtHeap leak after JIT call");
    out_val
}

fn prebuild_buf(
    ctx: &mut RtContext,
    lib: &PrecompiledLib,
    builder_sym: SymId,
    n: usize,
) -> Result<OwnedWord, Box<dyn Error>> {
    let arg = OwnedWord::from_scalar(Word::int(i64::try_from(n)?))?;
    Ok(lib.jit.call_by_name_owned(builder_sym, ctx, &[&arg])?)
}

fn call_prebuilt_i64(
    ctx: &mut RtContext,
    lib: &PrecompiledLib,
    sym: SymId,
    buf_ref: &OwnedWord,
    extra: Option<&OwnedWord>,
    expected_live: u64,
) -> i64 {
    let res = match extra {
        Some(ex) => lib.jit.call_by_name_owned(sym, ctx, &[buf_ref, ex]),
        None => lib.jit.call_by_name_owned(sym, ctx, &[buf_ref]),
    };
    let mut val: i64 = -1;
    if let Ok(out) = res {
        if let Ok(wref) = out.as_ref(&ctx.heap)
            && let Some(v) = wref.as_int()
        {
            val = v;
        }
        assert!(ctx.heap.release(out).is_ok(), "release failed");
    }
    assert_eq!(
        ctx.heap.live_objects(),
        expected_live,
        "RtHeap leak during prebuilt buffer call"
    );
    val
}

fn assert_linear(rep: &ScalingReport) -> BenchRes {
    eprintln!(
        "[r9_data_formats_scaling] {} ({:?}): work={:.2}x ({}->{}) bytes={:?} ({}->{})",
        rep.name,
        rep.metric,
        rep.work_ratio,
        rep.work_small,
        rep.work_large,
        rep.bytes_ratio,
        rep.bytes_small,
        rep.bytes_large,
    );
    rep.assert_bytes(BytesExpectation::MustAllocate)?;
    rep.assert_work(WorkExpectation::Linear { min_ratio: 4.0 })?;
    assert!(
        rep.work_ratio <= LINEAR_WORK_CAP,
        "{} work {:.2}x > {LINEAR_WORK_CAP:.2}x",
        rep.name,
        rep.work_ratio
    );
    if let Some(br) = rep.bytes_ratio {
        assert!(
            br <= LINEAR_WORK_CAP,
            "{} bytes {:.2}x > {LINEAR_WORK_CAP:.2}x",
            rep.name,
            br
        );
    }
    Ok(())
}

#[test]
fn r9_formats_bson_msgpack_cbor_protobuf_linear_scaling() -> BenchRes {
    let bson = PrecompiledLib::compile("formats/bson.zed")?;
    let bson_sym = bson.sym("bson_bench_roundtrip_linear")?;
    let mut bson_ctx = RtContext::new(DEFAULT_STACK_LIMIT);
    let bson_rep = check_scaling(
        "r9_bson_128_to_1024",
        128,
        3,
        |sz| sz,
        |&n| {
            let out = run_i64_entry(&mut bson_ctx, &bson, bson_sym, n);
            assert!(out > 0);
            black_box(out)
        },
    )?;
    assert_linear(&bson_rep)?;

    let mpcb = PrecompiledLib::compile("formats/msgpack_cbor.zed")?;
    let mpcb_sym = mpcb.sym("mpcb_bench_roundtrip_linear")?;
    let mut mpcb_ctx = RtContext::new(DEFAULT_STACK_LIMIT);
    let mpcb_rep = check_scaling(
        "r9_msgpack_cbor_128_to_1024",
        128,
        3,
        |sz| sz,
        |&n| {
            let out = run_i64_entry(&mut mpcb_ctx, &mpcb, mpcb_sym, n);
            assert!(out > 0);
            black_box(out)
        },
    )?;
    assert_linear(&mpcb_rep)?;

    let pbw = PrecompiledLib::compile("formats/protobuf_wire.zed")?;
    let pbw_sym = pbw.sym("pbw_bench_roundtrip_linear")?;
    let mut pbw_ctx = RtContext::new(DEFAULT_STACK_LIMIT);
    let pbw_rep = check_scaling(
        "r9_protobuf_wire_128_to_1024",
        128,
        3,
        |sz| sz,
        |&n| {
            let out = run_i64_entry(&mut pbw_ctx, &pbw, pbw_sym, n);
            assert!(out > 0);
            black_box(out)
        },
    )?;
    assert_linear(&pbw_rep)?;

    let j5 = PrecompiledLib::compile("formats/json5.zed")?;
    let j5_sym = j5.sym("json5_bench_linear")?;
    let mut j5_ctx = RtContext::new(DEFAULT_STACK_LIMIT);
    let j5_rep = check_scaling(
        "r9_json5_to_rfc8259_128_to_1024",
        128,
        3,
        |sz| sz,
        |&n| {
            let out = run_i64_entry(&mut j5_ctx, &j5, j5_sym, n);
            assert!(out > 0);
            black_box(out)
        },
    )?;
    assert_linear(&j5_rep)?;
    Ok(())
}

#[test]
fn r9_formats_pickle_npy_columnar_and_magic_sniffer_scaling() -> BenchRes {
    // 1. Safe Python Pickle Protocol 4 decode (`128 -> 1,024` elements, built outside timed window).
    let pkl = PrecompiledLib::compile("formats/pickle_safe.zed")?;
    let pkl_build = pkl.sym("pkl_build_proto4_list")?;
    let pkl_bench = pkl.sym("pkl_bench_decode_linear")?;
    let mut pkl_ctx = RtContext::new(DEFAULT_STACK_LIMIT);
    let pkl_small = prebuild_buf(&mut pkl_ctx, &pkl, pkl_build, 128)?;
    let pkl_large = prebuild_buf(&mut pkl_ctx, &pkl, pkl_build, 1024)?;
    let pkl_live = pkl_ctx.heap.live_objects();
    assert!(pkl_live > 0);
    let pkl_rep = check_scaling(
        "r9_pickle_safe_v4_128_to_1024",
        128,
        3,
        |sz| sz,
        |&sz| {
            let buf_ref = if sz == 128 { &pkl_small } else { &pkl_large };
            let out = call_prebuilt_i64(&mut pkl_ctx, &pkl, pkl_bench, buf_ref, None, pkl_live);
            assert!(out > 0);
            black_box(out)
        },
    )?;
    pkl_ctx.heap.release(pkl_small)?;
    pkl_ctx.heap.release(pkl_large)?;
    assert_eq!(pkl_ctx.heap.live_objects(), 0);
    assert_linear(&pkl_rep)?;

    // 2. NumPy `.npy` + Parquet `PAR1` dictionary columnar batch round-trip (`128 -> 1,024` rows).
    let colw = PrecompiledLib::compile("formats/columnar_wire.zed")?;
    let colw_sym = colw.sym("colw_bench_batch_linear")?;
    let mut colw_ctx = RtContext::new(DEFAULT_STACK_LIMIT);
    let colw_rep = check_scaling(
        "r9_npy_columnar_wire_128_to_1024",
        128,
        3,
        |sz| sz,
        |&n| {
            let out = run_i64_entry(&mut colw_ctx, &colw, colw_sym, n);
            assert!(out > 0);
            black_box(out)
        },
    )?;
    assert_linear(&colw_rep)?;

    // 3. Strictly `O(1)` & `0 -> 0 B` (`ExpectZero`) format magic sniffer across `256 -> 2,048` B!
    let fmt = PrecompiledLib::compile("formats.zed")?;
    let fmt_build = fmt.sym("fmt_build_magic_buf")?;
    let fmt_sniff = fmt.sym("fmt_bench_sniff_o1")?;
    let mut fmt_ctx = RtContext::new(DEFAULT_STACK_LIMIT);
    let fmt_small = prebuild_buf(&mut fmt_ctx, &fmt, fmt_build, 256)?;
    let fmt_large = prebuild_buf(&mut fmt_ctx, &fmt, fmt_build, 2048)?;
    let reps_word = OwnedWord::from_scalar(Word::int(256))?;
    let fmt_live = fmt_ctx.heap.live_objects();
    assert!(fmt_live > 0);
    let sniff_rep = check_scaling(
        "r9_format_magic_sniff_o1_256_to_2048",
        256,
        3,
        |sz| sz,
        |&sz| {
            let buf_ref = if sz == 256 { &fmt_small } else { &fmt_large };
            let out = call_prebuilt_i64(
                &mut fmt_ctx,
                &fmt,
                fmt_sniff,
                buf_ref,
                Some(&reps_word),
                fmt_live,
            );
            assert_eq!(out, 13 * 256);
            black_box(out)
        },
    )?;
    fmt_ctx.heap.release(fmt_small)?;
    fmt_ctx.heap.release(fmt_large)?;
    assert_eq!(fmt_ctx.heap.live_objects(), 0);
    eprintln!(
        "[r9_data_formats_scaling] {} ({:?}): work={:.2}x ({}->{}) bytes={:?} ({}->{})",
        sniff_rep.name,
        sniff_rep.metric,
        sniff_rep.work_ratio,
        sniff_rep.work_small,
        sniff_rep.work_large,
        sniff_rep.bytes_ratio,
        sniff_rep.bytes_small,
        sniff_rep.bytes_large,
    );
    sniff_rep.assert_bytes(BytesExpectation::ExpectZero)?;
    sniff_rep.assert_work(WorkExpectation::Sublinear { max_ratio: 1.5 })?;
    Ok(())
}

#[test]
fn r9_formats_scaling_negative_controls() -> BenchRes {
    let quad = check_scaling(
        "r9_formats_neg_quadratic",
        64,
        3,
        |sz| sz,
        |&n| {
            let mut acc: u64 = 0;
            for i in 0..n {
                for j in 0..n {
                    acc = acc.wrapping_add(black_box((i ^ j) as u64));
                }
            }
            black_box(acc)
        },
    );
    assert!(matches!(quad, Err(BenchError::WorkLimitExceeded { .. })));

    let alloc_rep = check_scaling(
        "r9_formats_neg_unexpected_alloc",
        64,
        3,
        |sz| sz,
        |&n| {
            let v: Vec<u8> = vec![7u8; n];
            black_box(v.len())
        },
    )?;
    assert!(matches!(
        alloc_rep.assert_bytes(BytesExpectation::ExpectZero),
        Err(BenchError::UnexpectedAllocation { .. })
    ));

    let lin_as_o1 = check_scaling(
        "r9_formats_neg_sublinear_violation",
        1024,
        3,
        |sz| sz,
        |&n| {
            let mut acc: u64 = 0;
            for i in 0..n {
                acc = acc.wrapping_add(black_box(i as u64));
            }
            black_box(acc)
        },
    )?;
    assert!(matches!(
        lin_as_o1.assert_work(WorkExpectation::Sublinear { max_ratio: 1.5 }),
        Err(BenchError::SublinearLimitExceeded { .. })
    ));
    Ok(())
}
