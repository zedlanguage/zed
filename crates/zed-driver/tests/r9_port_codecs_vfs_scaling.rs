//! Pinned hardware-PMU `1x -> 8x` scaling benchmarks and negative controls for
//! self-hosted Postel TSV, archive codecs, and container-agnostic Perceus VFS.

#![forbid(unsafe_code)]

use std::error::Error;
use std::fs;
use std::hint::black_box;
use std::path::Path;

use zed_benchkit::{
    BenchError, BytesExpectation, CountingAllocator, PREFERRED_RATIO, ScalingReport,
    WorkExpectation, WorkMetric, check_scaling, check_scaling_fresh,
};
use zed_codegen::{JitConfig, JitModule, OptLevel};
use zed_driver::{CompileConfig, CompiledUnit, DiagFormat, SyntaxMode, compile_source_with_mode};
use zed_intern::SymId;
use zed_rt::codec_archive::{ArchiveEntry, tar_encode};
use zed_rt::{DEFAULT_STACK_LIMIT, OwnedWord, RtContext};

#[global_allocator]
static ALLOC: CountingAllocator = CountingAllocator;

type BenchRes = Result<(), Box<dyn Error>>;

const O1_CAP: f64 = 1.5;
const LOGN_CAP: f64 = 2.0;
const LINEAR_WORK_CAP: f64 = PREFERRED_RATIO;

const SCALING_DRIVERS: &str = r#"
bench_tsv_decode_n(s0: Vec(int), s1: Vec(int), s2: Vec(int)) -> int = {
    r0 = tsv_decode(s0, tsv_mode_iana_strict(), 0, 16777216, 16);
    r1 = tsv_decode(s1, tsv_mode_iana_escaped(), 0, 16777216, 16);
    r2 = tsv_decode(s2, tsv_mode_quoted_rfc4180(), 0, 16777216, 16);
    if r0.err == 0 && r1.err == 0 && r2.err == 0 { r0.field_lens.len + r1.field_lens.len + r2.field_lens.len } else { -1 }
};
bench_archive_roundtrip_n(p: Vec(Vec(int)), k: Vec(int), d: Vec(Vec(int)), gz: Vec(int)) -> int = {
    te = arc_tar_encode(p, k, d);
    td = arc_tar_decode_raw(te[1], 1048576, 2048, 100);
    ze = arc_zip_encode_stored(p, k, d);
    zd = arc_zip_decode_stored(ze[1], 1048576, 2048, 100);
    gd = arc_cd_gzip_decode(arc_cd_gzip_encode(gz), 1048576, 100);
    if te[0] == 0 && td.err == 0 && ze[0] == 0 && zd.err == 0 && gd.err == 0 { td.entries.len + zd.entries.len + gd.out.len } else { -1 }
};
bench_vfs_tar_walk_n(tb: Vec(int), ln: Vec(int)) -> int = {
    r = vfs_tar_open_entry(vfs_slice_from_bytes(tb, 3), ln, 2048);
    if r[0] == 0 { r[1].len + r[1].offset + 1 } else { -1 }
};
bench_build_arc_index(n: int) -> ArcIndex = {
    paths = loop i {
        while i < n; initial .o: Vec(Vec(int)) = [];
        o' = o.push([101, 47, 48 + ((i div 1000) mod 10), 48 + ((i div 100) mod 10), 48 + ((i div 10) mod 10), 48 + (i mod 10), 46, 116, 120, 116]);
    }.o;
    arc_index_build(paths)
};
bench_build_vfs_slice(n: int) -> VfsSlice =
    vfs_slice_from_bytes(loop i { while i < n; initial .o: Vec(int) = []; o' = o.push(bitAnd(i * 13 + 7, 255)); }.o, 42);
main() -> int = 0;
"#;

struct CompiledScalingJit {
    unit: CompiledUnit,
    jit: JitModule,
}

impl CompiledScalingJit {
    fn compile() -> Result<Self, Box<dyn Error>> {
        let root = Path::new(env!("CARGO_MANIFEST_DIR")).join("../..");
        let mods = [
            "zed/bootstrap_full/rt/codec_text_tsv.zed",
            "zed/bootstrap_full/rt/codec_archive.zed",
            "zed/bootstrap_full/rt/codec_archive/crc_deflate.zed",
            "zed/bootstrap_full/rt/codec_archive/gzip_dec.zed",
            "zed/bootstrap_full/rt/codec_archive/deflate_enc.zed",
            "zed/bootstrap_full/rt/codec_archive/tar.zed",
            "zed/bootstrap_full/rt/codec_archive/zip.zed",
            "zed/bootstrap_full/rt/vfs/cache_budget.zed",
            "zed/bootstrap_full/rt/vfs/slice.zed",
            "zed/bootstrap_full/rt/vfs/tar_view.zed",
            "zed/bootstrap_full/rt/vfs.zed",
        ];
        let mut src = String::new();
        for m in mods {
            src.push_str(&fs::read_to_string(root.join(m))?);
            src.push('\n');
        }
        src.push_str(SCALING_DRIVERS);
        let unit = compile_source_with_mode(
            "r9_codecs_vfs_scaling.zed",
            &src,
            CompileConfig::default(),
            SyntaxMode::DotAssign,
        )?;
        assert!(
            !unit.has_errors(),
            "compile errors:\n{}",
            unit.render_diagnostics(DiagFormat::Plain)
        );
        let elab = unit.elaborated().ok_or("missing elaborated unit")?;
        let jit = JitModule::compile(
            &elab.module,
            &elab.rc_plan,
            JitConfig {
                atoms: unit.atoms,
                opt_level: OptLevel::Speed,
                ..JitConfig::default()
            },
        )?;
        Ok(Self { unit, jit })
    }

    fn sym(&self, name: &str) -> Result<SymId, Box<dyn Error>> {
        self.unit
            .interner
            .get(name)
            .ok_or_else(|| format!("missing symbol `{name}`").into())
    }
}

struct OwnedFixture {
    ctx: RtContext,
    words: Vec<OwnedWord>,
    baseline_live: u64,
}

impl OwnedFixture {
    fn new(ctx: RtContext, words: Vec<OwnedWord>) -> Self {
        let baseline_live = ctx.heap.live_objects();
        assert!(baseline_live > 0, "fixture must own live RtHeap objects");
        Self {
            ctx,
            words,
            baseline_live,
        }
    }

    fn finish_call(&mut self, res: Result<OwnedWord, zed_codegen::CodegenError>) -> u64 {
        assert!(res.is_ok(), "JIT scaling call failed");
        if let Ok(out) = res {
            let val = out
                .as_ref(&self.ctx.heap)
                .ok()
                .and_then(|w| w.as_int())
                .unwrap_or(-1);
            assert!(val > 0, "scaling call returned non-positive {val}");
            assert!(self.ctx.heap.release(out).is_ok());
            let live = self.ctx.heap.live_objects();
            assert_eq!(live, self.baseline_live, "heap leak during PMU scaling");
            black_box((val as u64) ^ live)
        } else {
            0
        }
    }

    fn call_positive_2(&mut self, jit: &JitModule, sym: SymId, extra: &OwnedWord) -> u64 {
        let res = jit.call_by_name_owned(sym, &mut self.ctx, &[&self.words[0], extra]);
        self.finish_call(res)
    }

    fn call_positive_5(&mut self, jit: &JitModule, sym: SymId, extra: &OwnedWord) -> u64 {
        let args = [
            &self.words[0],
            &self.words[1],
            &self.words[2],
            &self.words[3],
            extra,
        ];
        let res = jit.call_by_name_owned(sym, &mut self.ctx, &args);
        self.finish_call(res)
    }

    fn call_positive_owned(&mut self, jit: &JitModule, sym: SymId) -> u64 {
        let args: Vec<&OwnedWord> = self.words.iter().collect();
        let res = jit.call_by_name_owned(sym, &mut self.ctx, &args);
        self.finish_call(res)
    }
}

impl Drop for OwnedFixture {
    fn drop(&mut self) {
        for w in self.words.drain(..) {
            assert!(self.ctx.heap.release(w).is_ok());
        }
        assert_eq!(self.ctx.heap.live_objects(), 0, "OwnedFixture leaked");
    }
}

fn alloc_bytes_pvec(ctx: &mut RtContext, bytes: &[u8]) -> OwnedWord {
    let words: Vec<OwnedWord> = bytes
        .iter()
        .map(|&b| OwnedWord::int(i64::from(b)))
        .collect();
    let refs: Vec<&OwnedWord> = words.iter().collect();
    let alloc = ctx.heap.alloc_pvec_owned(&refs);
    assert!(alloc.is_ok(), "alloc_pvec_owned failed");
    alloc.unwrap_or_else(|_| OwnedWord::int(0))
}

fn alloc_nested_bytes_pvec(ctx: &mut RtContext, items: &[Vec<u8>]) -> OwnedWord {
    let owned: Vec<OwnedWord> = items.iter().map(|b| alloc_bytes_pvec(ctx, b)).collect();
    let refs: Vec<&OwnedWord> = owned.iter().collect();
    let alloc = ctx.heap.alloc_pvec_owned(&refs);
    assert!(alloc.is_ok(), "alloc_pvec_owned nested failed");
    for w in owned {
        assert!(ctx.heap.release(w).is_ok());
    }
    alloc.unwrap_or_else(|_| OwnedWord::int(0))
}

fn assert_report(rep: &ScalingReport, bytes: BytesExpectation, max_w: f64, max_b: f64) -> BenchRes {
    assert_eq!(rep.metric, WorkMetric::RetiredInstructions);
    eprintln!(
        "[r9_port_codecs_vfs_scaling] {} ({:?}): work={:.2}x ({}->{}) bytes={:?} ({}->{})",
        rep.name,
        rep.metric,
        rep.work_ratio,
        rep.work_small,
        rep.work_large,
        rep.bytes_ratio,
        rep.bytes_small,
        rep.bytes_large,
    );
    rep.assert_bytes(bytes)?;
    assert!(
        rep.work_ratio <= max_w,
        "work {:.2}x > {max_w:.2}x in `{}`",
        rep.work_ratio,
        rep.name
    );
    if let Some(br) = rep.bytes_ratio {
        assert!(
            br <= max_b,
            "bytes {:.2}x > {max_b:.2}x in `{}`",
            br,
            rep.name
        );
    }
    Ok(())
}

fn build_tsv_fixture(rows: usize) -> OwnedFixture {
    let (mut s_strict, mut s_esc, mut s_q) = (String::new(), String::new(), String::new());
    for i in 0..rows {
        s_strict.push_str(&format!("k{i:04}\tv{i:04}\t{:05}\n", i * 7));
        s_esc.push_str(&format!("k{i:04}\ta\\tb{i:04}\\nc\t{:05}\n", i * 3));
        s_q.push_str(&format!("\"k{i:04}\"\t\"q\"\"{i:04}\"\"\"\t{:05}\n", i * 5));
    }
    let mut ctx = RtContext::new(DEFAULT_STACK_LIMIT);
    let w0 = alloc_bytes_pvec(&mut ctx, s_strict.as_bytes());
    let w1 = alloc_bytes_pvec(&mut ctx, s_esc.as_bytes());
    let w2 = alloc_bytes_pvec(&mut ctx, s_q.as_bytes());
    OwnedFixture::new(ctx, vec![w0, w1, w2])
}

fn build_archive_fixture(entries: usize) -> OwnedFixture {
    let mut paths = Vec::with_capacity(entries);
    let mut payloads = Vec::with_capacity(entries);
    let mut gz_buf = Vec::with_capacity(entries * 16);
    for i in 0..entries {
        paths.push(format!("dir/f{i:04}.txt").into_bytes());
        let body = format!("payload-{i:04}-ok").into_bytes();
        gz_buf.extend_from_slice(&body);
        payloads.push(body);
    }
    let mut ctx = RtContext::new(DEFAULT_STACK_LIMIT);
    let wp = alloc_nested_bytes_pvec(&mut ctx, &paths);
    let kw: Vec<OwnedWord> = (0..entries).map(|_| OwnedWord::int(0)).collect();
    let kr: Vec<&OwnedWord> = kw.iter().collect();
    let wk = ctx
        .heap
        .alloc_pvec_owned(&kr)
        .unwrap_or_else(|_| OwnedWord::int(0));
    let wd = alloc_nested_bytes_pvec(&mut ctx, &payloads);
    let wg = alloc_bytes_pvec(&mut ctx, &gz_buf);
    OwnedFixture::new(ctx, vec![wp, wk, wd, wg])
}

fn build_vfs_tar_fixture(entries: usize) -> OwnedFixture {
    let ents: Vec<ArchiveEntry> = (0..entries)
        .map(|i| {
            ArchiveEntry::file(
                format!("pkg/f{i:04}.bin"),
                format!("item-{i:04}-payload").into_bytes(),
            )
        })
        .collect();
    let tar_bytes = tar_encode(&ents).unwrap_or_default();
    let last_name = format!("pkg/f{:04}.bin", entries - 1);
    let mut ctx = RtContext::new(DEFAULT_STACK_LIMIT);
    let wt = alloc_bytes_pvec(&mut ctx, &tar_bytes);
    let wn = alloc_bytes_pvec(&mut ctx, last_name.as_bytes());
    OwnedFixture::new(ctx, vec![wt, wn])
}

fn build_index_fixture(jit: &JitModule, build_sym: SymId, cap: usize) -> OwnedFixture {
    let n = cap / 4;
    let mut ctx = RtContext::new(DEFAULT_STACK_LIMIT);
    let built = jit.call_by_name_owned(build_sym, &mut ctx, &[&OwnedWord::int(n as i64)]);
    assert!(built.is_ok(), "bench_build_arc_index failed");
    let idx = built.unwrap_or_else(|_| OwnedWord::int(0));
    let qa = alloc_bytes_pvec(&mut ctx, format!("e/{:04}.txt", n / 3).as_bytes());
    let qb = alloc_bytes_pvec(&mut ctx, format!("e/{:04}.txt", (n * 2) / 3).as_bytes());
    let qm = alloc_bytes_pvec(&mut ctx, b"e/9999.txt");
    OwnedFixture::new(ctx, vec![idx, qa, qb, qm])
}

fn build_slice_fixture(jit: &JitModule, build_sym: SymId, size: usize) -> OwnedFixture {
    let mut ctx = RtContext::new(DEFAULT_STACK_LIMIT);
    let built = jit.call_by_name_owned(build_sym, &mut ctx, &[&OwnedWord::int(size as i64)]);
    assert!(built.is_ok(), "bench_build_vfs_slice failed");
    OwnedFixture::new(ctx, vec![built.unwrap_or_else(|_| OwnedWord::int(0))])
}

fn build_lru_fixture(jit: &JitModule, build_sym: SymId, k: usize) -> OwnedFixture {
    let mut ctx = RtContext::new(DEFAULT_STACK_LIMIT);
    let built = jit.call_by_name_owned(
        build_sym,
        &mut ctx,
        &[&OwnedWord::int(k as i64), &OwnedWord::int(64)],
    );
    assert!(built.is_ok(), "vfsc_lru_build_sized failed");
    OwnedFixture::new(ctx, vec![built.unwrap_or_else(|_| OwnedWord::int(0))])
}

fn verify_negative_controls() -> BenchRes {
    let quad = check_scaling(
        "neg_ctrl_quadratic_codecs",
        256,
        5,
        |n| n,
        |&n| {
            let mut acc = 0_u64;
            for i in 0..n {
                for j in 0..n {
                    acc = acc.wrapping_add(((i ^ j) as u64).wrapping_mul(31));
                }
            }
            black_box(acc)
        },
    );
    assert!(matches!(quad, Err(BenchError::WorkLimitExceeded { .. })));

    let alloc_rep = check_scaling(
        "neg_ctrl_expect_zero_codecs",
        64,
        5,
        |n| n,
        |&n| {
            let v: Vec<u8> = (0..n).map(|i| (i & 255) as u8).collect();
            black_box(v.len())
        },
    )?;
    assert!(matches!(
        alloc_rep.assert_bytes(BytesExpectation::ExpectZero),
        Err(BenchError::UnexpectedAllocation { .. })
    ));

    let lin_rep = check_scaling(
        "neg_ctrl_sublinear_codecs",
        8_192,
        5,
        |n| {
            (0..n as u64)
                .map(|i| i.wrapping_mul(17) ^ 0x5a5a_a5a5)
                .collect::<Vec<u64>>()
        },
        |xs| {
            let mut acc = 0_u64;
            for &x in xs {
                acc = acc.wrapping_add(black_box(x));
            }
            black_box(acc)
        },
    )?;
    let sub_chk = lin_rep.assert_work(WorkExpectation::Sublinear {
        max_ratio: LOGN_CAP,
    });
    assert!(matches!(
        sub_chk,
        Err(BenchError::SublinearLimitExceeded { .. })
    ));
    Ok(())
}

fn run_linear_scaling(sc: &CompiledScalingJit) -> BenchRes {
    let sym_tsv = sc.sym("bench_tsv_decode_n")?;
    let sym_arc = sc.sym("bench_archive_roundtrip_n")?;
    let sym_vfs_walk = sc.sym("bench_vfs_tar_walk_n")?;

    let r_tsv = check_scaling_fresh(
        "tsv_3mode_decode_linear",
        64,
        5,
        build_tsv_fixture,
        |mut fx| (fx.call_positive_owned(&sc.jit, sym_tsv), fx),
    )?;
    assert_report(
        &r_tsv,
        BytesExpectation::MustAllocate,
        LINEAR_WORK_CAP,
        LINEAR_WORK_CAP,
    )?;

    let r_arc = check_scaling_fresh(
        "archive_tar_zip_gzip_linear",
        16,
        3,
        build_archive_fixture,
        |mut fx| (fx.call_positive_owned(&sc.jit, sym_arc), fx),
    )?;
    assert_report(
        &r_arc,
        BytesExpectation::MustAllocate,
        LINEAR_WORK_CAP,
        LINEAR_WORK_CAP,
    )?;

    let r_walk = check_scaling_fresh(
        "vfs_tar_walk_linear",
        32,
        3,
        build_vfs_tar_fixture,
        |mut fx| (fx.call_positive_owned(&sc.jit, sym_vfs_walk), fx),
    )?;
    assert_report(
        &r_walk,
        BytesExpectation::MustAllocate,
        LINEAR_WORK_CAP,
        LINEAR_WORK_CAP,
    )?;
    Ok(())
}

fn run_o1_and_logn_scaling(sc: &CompiledScalingJit) -> BenchRes {
    let sym_build_idx = sc.sym("bench_build_arc_index")?;
    let sym_idx_o1 = sc.sym("arc_bench_index_lookup_o1")?;
    let sym_build_sl = sc.sym("bench_build_vfs_slice")?;
    let sym_rd_o1 = sc.sym("vfs_bench_read_byte_o1")?;
    let sym_sl_o1 = sc.sym("vfs_bench_zero_copy_subslice_o1")?;
    let sym_build_lru = sc.sym("vfsc_lru_build_sized")?;
    let sym_lru_logn = sc.sym("vfsc_bench_lru_evict_logn")?;

    let reps_rd = OwnedWord::int(4096);
    let r_rd = check_scaling_fresh(
        "vfs_public_read_byte_o1",
        16_384,
        5,
        |sz| build_slice_fixture(&sc.jit, sym_build_sl, sz),
        |mut fx| (fx.call_positive_2(&sc.jit, sym_rd_o1, &reps_rd), fx),
    )?;
    assert_report(&r_rd, BytesExpectation::ExpectZero, O1_CAP, O1_CAP)?;

    let reps_sl = OwnedWord::int(2048);
    let r_sl = check_scaling_fresh(
        "vfs_public_zero_copy_subslice_o1",
        16_384,
        5,
        |sz| build_slice_fixture(&sc.jit, sym_build_sl, sz),
        |mut fx| (fx.call_positive_2(&sc.jit, sym_sl_o1, &reps_sl), fx),
    )?;
    assert_report(&r_sl, BytesExpectation::MustAllocate, O1_CAP, O1_CAP)?;

    let reps_idx = OwnedWord::int(2048);
    let r_idx = check_scaling_fresh(
        "archive_index_lookup_logn",
        2_048,
        5,
        |cap| build_index_fixture(&sc.jit, sym_build_idx, cap),
        |mut fx| (fx.call_positive_5(&sc.jit, sym_idx_o1, &reps_idx), fx),
    )?;
    r_idx.assert_work(WorkExpectation::Sublinear {
        max_ratio: LOGN_CAP,
    })?;
    // `PMap::get` over `Vec(int)` keys allocates O(log K) temp compare stacks in `word_cmp.rs`.
    assert_report(&r_idx, BytesExpectation::MustAllocate, LOGN_CAP, LOGN_CAP)?;

    let reps_lru = OwnedWord::int(128);
    let r_lru = check_scaling_fresh(
        "vfs_lru_touch_evict_logn",
        1_024,
        5,
        |k| build_lru_fixture(&sc.jit, sym_build_lru, k),
        |mut fx| (fx.call_positive_2(&sc.jit, sym_lru_logn, &reps_lru), fx),
    )?;
    r_lru.assert_work(WorkExpectation::Sublinear {
        max_ratio: LOGN_CAP,
    })?;
    assert_report(&r_lru, BytesExpectation::MustAllocate, LOGN_CAP, LOGN_CAP)?;
    Ok(())
}

#[test]
fn r9_port_codecs_vfs_pmu_scaling_and_negative_controls() -> BenchRes {
    let sc = CompiledScalingJit::compile()?;
    run_linear_scaling(&sc)?;
    run_o1_and_logn_scaling(&sc)?;
    verify_negative_controls()?;
    Ok(())
}
