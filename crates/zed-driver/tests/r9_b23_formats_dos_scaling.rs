//! Hardware-PMU `1x -> 8x` scaling benchmarks for PB23 W4 (`pickle_safe.zed` & `json5.zed`):
//! - `pickle_long_memo_key` (`1024 -> 8192` digits): `Sublinear { max_ratio: 2.0 }`;
//! - `pickle_many_puts` (`512 -> 4096` PUTs mod 64): `Linear { min_ratio: 4.0 }`;
//! - `json5_long_hex` (`1024 -> 8192` hex digits): `Sublinear { max_ratio: 2.0 }`;
//! - `json5_many_hex` (`1024 -> 8192` hex literals): `Linear { min_ratio: 4.0 }`;
//! - Deterministic negative controls (`SublinearLimitExceeded`, `WorkLimitExceeded`).

#![forbid(unsafe_code)]

use std::error::Error;
use std::fs;
use std::path::PathBuf;

use zed_benchkit::{
    BenchError, BytesExpectation, CountingAllocator, HARD_LIMIT_RATIO, PREFERRED_RATIO,
    ScalingReport, WorkExpectation, WorkMetric, black_box, check_scaling,
};
use zed_codegen::{AtomTable, JitConfig, JitModule, OptLevel};
use zed_intern::{Interner, SymId};
use zed_rt::{DEFAULT_STACK_LIMIT, OwnedWord, RtContext, Word};
use zed_span::FileId;
use zed_stage::{StageLimits, compile_unit_interleaved_with_mode};
use zed_syntax::SyntaxMode;

#[global_allocator]
static ALLOC: CountingAllocator = CountingAllocator;

type BenchRes = Result<(), Box<dyn Error>>;

const LINEAR_CAP: f64 = if cfg!(debug_assertions) {
    HARD_LIMIT_RATIO
} else {
    PREFERRED_RATIO
};

struct Lib {
    jit: JitModule,
    interner: Interner,
}

impl Lib {
    fn compile(rel: &str) -> Result<Self, Box<dyn Error>> {
        let p = PathBuf::from(env!("CARGO_MANIFEST_DIR"))
            .join("../../zed/lib")
            .join(rel);
        let raw = fs::read_to_string(&p)?;
        let src = if raw.starts_with("import ") || raw.contains("\nimport ") {
            let pkg = zed_driver::PackageConfig {
                syntax_mode: SyntaxMode::DotAssign,
                ..zed_driver::PackageConfig::default()
            };
            let ws = zed_driver::load_workspace_from_file(&p, &pkg)?;
            assert!(!ws.has_errors(), "{:?}", ws.diagnostics);
            zed_driver::link_workspace_to_source(&ws)
        } else {
            raw
        };
        let mut interner = Interner::new();
        let staged = compile_unit_interleaved_with_mode(
            FileId(0),
            &src,
            zed_check::intrinsics::IntrinsicCheckConfig::default(),
            &mut interner,
            StageLimits::default(),
            SyntaxMode::DotAssign,
        )?;
        assert!(staged.parsed.errors.is_empty() && staged.resolved.errors.is_empty());
        assert!(!staged.typed.has_errors());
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

    fn sym(&self, name: &str) -> Result<SymId, Box<dyn Error>> {
        self.interner
            .get(name)
            .ok_or_else(|| format!("missing `{name}`").into())
    }
}

fn alloc_bytes(ctx: &mut RtContext, bs: &[u8]) -> Result<OwnedWord, Box<dyn Error>> {
    let mut elems = Vec::with_capacity(bs.len());
    for &b in bs {
        elems.push(OwnedWord::from_scalar(Word::int(i64::from(b)))?);
    }
    let refs: Vec<&OwnedWord> = elems.iter().collect();
    let arr = ctx.heap.alloc_array_owned(&refs)?;
    for w in elems {
        ctx.heap.release(w)?;
    }
    Ok(arr)
}

fn call_and_release(jit: &JitModule, sym: SymId, ctx: &mut RtContext, args: &[&OwnedWord]) -> u64 {
    let out = jit.call_by_name_owned(sym, ctx, args).ok();
    let tag = out.as_ref().map_or(0u64, |w| {
        w.as_ref(&ctx.heap).map_or(0, |r| r.as_word().payload())
    });
    if let Some(w) = out {
        let _ = ctx.heap.release(w);
    }
    black_box(tag)
}

fn log_rep(rep: &ScalingReport) {
    eprintln!(
        "[r9_b23_formats_dos_scaling] {} ({:?}): work={:.2}x ({}->{}) bytes={:?} ({}->{})",
        rep.name,
        rep.metric,
        rep.work_ratio,
        rep.work_small,
        rep.work_large,
        rep.bytes_ratio,
        rep.bytes_small,
        rep.bytes_large
    );
}

fn bench_pickle_dos(ctx: &mut RtContext) -> BenchRes {
    let pkl = Lib::compile("formats/pickle_safe.zed")?;
    let sym_pkl = pkl.sym("pkl_decode_safe")?;
    let (l64, l16, l16k) = (
        OwnedWord::int(64),
        OwnedWord::int(16),
        OwnedWord::int(16_384),
    );

    let mk_pkl_long = |c: &mut RtContext, n: usize| -> Result<OwnedWord, Box<dyn Error>> {
        let mut v = Vec::with_capacity(n + 6);
        v.extend_from_slice(&[0x80, 0x02, 0x4E, b'p']);
        v.resize(4 + n, b'9');
        v.extend_from_slice(&[0x0A, 0x2E]);
        alloc_bytes(c, &v)
    };
    let (pl_sm, pl_lg) = (mk_pkl_long(ctx, 1024)?, mk_pkl_long(ctx, 8192)?);
    let r_pl = check_scaling(
        "pickle_long_memo_key_1024_to_8192",
        1024,
        3,
        |n| n == 1024,
        |&is_sm| {
            let b = if is_sm { &pl_sm } else { &pl_lg };
            call_and_release(&pkl.jit, sym_pkl, ctx, &[b, &l64, &l64, &l16k, &l16])
        },
    )?;
    ctx.heap.release(pl_sm)?;
    ctx.heap.release(pl_lg)?;
    log_rep(&r_pl);
    assert!(matches!(r_pl.metric, WorkMetric::RetiredInstructions));
    r_pl.assert_work(WorkExpectation::Sublinear { max_ratio: 2.0 })?;
    r_pl.assert_bytes(BytesExpectation::MustAllocate)?;

    let mk_pkl_puts = |c: &mut RtContext, n: usize| -> Result<OwnedWord, Box<dyn Error>> {
        let mut v = Vec::with_capacity(n * 6 + 6);
        v.extend_from_slice(&[0x80, 0x02]);
        for i in 0..n {
            v.push(0x4E);
            v.extend_from_slice(format!("p{}\n0", i % 64).as_bytes());
        }
        v.extend_from_slice(&[0x4E, 0x2E]);
        alloc_bytes(c, &v)
    };
    let (pp_sm, pp_lg) = (mk_pkl_puts(ctx, 512)?, mk_pkl_puts(ctx, 4096)?);
    let r_pp = check_scaling(
        "pickle_many_puts_512_to_4096",
        512,
        3,
        |n| n == 512,
        |&is_sm| {
            let b = if is_sm { &pp_sm } else { &pp_lg };
            call_and_release(&pkl.jit, sym_pkl, ctx, &[b, &l64, &l64, &l16k, &l16])
        },
    )?;
    ctx.heap.release(pp_sm)?;
    ctx.heap.release(pp_lg)?;
    log_rep(&r_pp);
    r_pp.assert_work(WorkExpectation::Linear { min_ratio: 4.0 })?;
    r_pp.assert_bytes(BytesExpectation::MustAllocate)?;
    assert!(r_pp.work_ratio <= LINEAR_CAP);
    Ok(())
}

fn bench_json5_dos(ctx: &mut RtContext) -> BenchRes {
    let j5 = Lib::compile("formats/json5.zed")?;
    let sym_j5 = j5.sym("json5_transcode_to_rfc8259")?;
    let (l64, f_bool) = (
        OwnedWord::int(64),
        OwnedWord::from_scalar(Word::bool(false))?,
    );

    let mk_j5_long = |c: &mut RtContext, n: usize| -> Result<OwnedWord, Box<dyn Error>> {
        let mut v = Vec::with_capacity(n + 2);
        v.extend_from_slice(b"0x");
        v.resize(2 + n, b'f');
        alloc_bytes(c, &v)
    };
    let (jl_sm, jl_lg) = (mk_j5_long(ctx, 1024)?, mk_j5_long(ctx, 8192)?);
    let r_jl = check_scaling(
        "json5_long_hex_1024_to_8192",
        1024,
        3,
        |n| n == 1024,
        |&is_sm| {
            let b = if is_sm { &jl_sm } else { &jl_lg };
            call_and_release(&j5.jit, sym_j5, ctx, &[b, &l64, &f_bool])
        },
    )?;
    ctx.heap.release(jl_sm)?;
    ctx.heap.release(jl_lg)?;
    log_rep(&r_jl);
    r_jl.assert_work(WorkExpectation::Sublinear { max_ratio: 2.0 })?;
    r_jl.assert_bytes(BytesExpectation::MustAllocate)?;

    let mk_j5_many = |c: &mut RtContext, n: usize| -> Result<OwnedWord, Box<dyn Error>> {
        let mut v = Vec::with_capacity(n * 5 + 3);
        v.push(b'[');
        for _ in 0..n {
            v.extend_from_slice(b"0xff,");
        }
        v.extend_from_slice(b"0]");
        alloc_bytes(c, &v)
    };
    let (jm_sm, jm_lg) = (mk_j5_many(ctx, 1024)?, mk_j5_many(ctx, 8192)?);
    let r_jm = check_scaling(
        "json5_many_hex_1024_to_8192",
        1024,
        3,
        |n| n == 1024,
        |&is_sm| {
            let b = if is_sm { &jm_sm } else { &jm_lg };
            call_and_release(&j5.jit, sym_j5, ctx, &[b, &l64, &f_bool])
        },
    )?;
    ctx.heap.release(jm_sm)?;
    ctx.heap.release(jm_lg)?;
    log_rep(&r_jm);
    r_jm.assert_work(WorkExpectation::Linear { min_ratio: 4.0 })?;
    r_jm.assert_bytes(BytesExpectation::MustAllocate)?;
    assert!(r_jm.work_ratio <= LINEAR_CAP);
    assert!(matches!(
        r_jm.assert_work(WorkExpectation::Sublinear { max_ratio: 2.0 }),
        Err(BenchError::SublinearLimitExceeded { .. })
    ));
    Ok(())
}

#[test]
fn pb23_w4_pickle_and_json5_dos_pmu_scaling() -> BenchRes {
    let mut ctx = RtContext::new(DEFAULT_STACK_LIMIT);
    bench_pickle_dos(&mut ctx)?;
    bench_json5_dos(&mut ctx)?;
    assert_eq!(ctx.heap.live_objects(), 0);
    let neg_q = check_scaling(
        "w4_neg_ctrl_quadratic",
        96,
        3,
        |n| n,
        |&n| {
            let mut acc = 0u64;
            for i in 0..n {
                for j in 0..n {
                    acc = acc.wrapping_add(black_box((i + j) as u64));
                }
            }
            black_box(acc)
        },
    );
    assert!(matches!(neg_q, Err(BenchError::WorkLimitExceeded { .. })));
    Ok(())
}
