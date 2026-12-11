//! Hardware-PMU `1x -> 8x` scaling benchmarks for `PB19` (`P0-1`, `P1-4`, `P1-5`):
//! 1. `vfs_tar_dupcheck_scaling` (`512 -> 4096` distinct TAR entries, opening last entry)
//! 2. `rar5_many_headers` (`512 -> 4096` 7-byte RAR5 service headers + ratio vs 1 header `<= 2.0x`)
//! 3. `arc_index_flood_lookup` (Zed `512 -> 4096` FNV-colliding names, `Sublinear <= 2.0x` work/bytes)
//! 4. `arc_index_flood_build` (Rust `512 -> 4096` FNV-colliding names, `Linear <= 9.0x`, `MustAllocate`)
//! 5. `deflate_empty_fixed_blocks` (`512 -> 4096` empty fixed blocks + ratio vs 1 literal block `<= 2.0x`)
//! 6. Negative controls (`WorkLimitExceeded`, `UnexpectedAllocation`, `SublinearLimitExceeded`).

#![forbid(unsafe_code)]

use std::error::Error;
use std::fs;
use std::path::Path;

use zed_benchkit::{
    BenchError, BytesExpectation, CountingAllocator, HARD_LIMIT_RATIO, PREFERRED_RATIO,
    ScalingReport, WorkExpectation, black_box, check_scaling, check_scaling_fresh,
};
use zed_codegen::{JitConfig, JitModule, OptLevel};
use zed_driver::{CompileConfig, CompiledUnit, DiagFormat, SyntaxMode, compile_source_with_mode};
use zed_intern::SymId;
use zed_rt::codec_archive::limits::fnv1a_64_str;
use zed_rt::codec_archive::{
    ArchiveEntry, ArchiveIndex, RAR5_MAGIC, RarMethod, crc32_ieee, rar5_encode,
};
use zed_rt::{DEFAULT_STACK_LIMIT, OwnedWord, RtContext};

#[global_allocator]
static ALLOC: CountingAllocator = CountingAllocator;

type BenchRes = Result<(), Box<dyn Error>>;

const SCALING_ZED_MODS: &[&str] = &[
    "zed/bootstrap_full/rt/codec_archive.zed",
    "zed/bootstrap_full/rt/codec_archive/crc_deflate.zed",
    "zed/bootstrap_full/rt/codec_archive/rar.zed",
    "zed/bootstrap_full/rt/vfs/cache_budget.zed",
    "zed/bootstrap_full/rt/vfs/slice.zed",
    "zed/bootstrap_full/rt/vfs/tar_view.zed",
];

const B19_SCALING_DRIVER: &str = r#"
b19_vfs_tar_open_last(blob: Vec(int), target: Vec(int)) -> int = {
    op = vfs_tar_open_entry(vfs_slice_from_bytes(blob, 1), target, 8192);
    if op[0] == 0 { op[1].len + 1 } else { -1 }
};
b19_rar5_decode_ok(blob: Vec(int)) -> int = {
    r = arc_rar_decode(blob, 1048576, 8192, 100);
    if r.err == 0 { r.entries.len + 1 } else { -1 }
};
b19_inflate_ok(blob: Vec(int)) -> int = {
    r = arc_cd_inflate_slice(blob, 0, blob.len, 1048576, 100);
    if r.err == 0 { r.out.len + 1 } else { -1 }
};
main() -> int = 0;
"#;

struct CompiledJit {
    unit: CompiledUnit,
    jit: JitModule,
}

impl CompiledJit {
    fn compile(name: &str, rels: &[&str], trailer: &str) -> Result<Self, Box<dyn Error>> {
        let root = Path::new(env!("CARGO_MANIFEST_DIR")).join("../..");
        let mut src = String::new();
        for rel in rels {
            src.push_str(&fs::read_to_string(root.join(rel))?);
            src.push('\n');
        }
        src.push_str(trailer);
        let unit =
            compile_source_with_mode(name, &src, CompileConfig::default(), SyntaxMode::DotAssign)?;
        assert!(
            !unit.has_errors(),
            "{}",
            unit.render_diagnostics(DiagFormat::Plain)
        );
        let elab = unit.elaborated().ok_or("missing elaborated module")?;
        let cfg = JitConfig {
            atoms: unit.atoms,
            opt_level: OptLevel::Speed,
            ..JitConfig::default()
        };
        Ok(Self {
            jit: JitModule::compile(&elab.module, &elab.rc_plan, cfg)?,
            unit,
        })
    }

    fn sym(&self, name: &str) -> Result<SymId, Box<dyn Error>> {
        self.unit
            .interner
            .get(name)
            .ok_or_else(|| format!("missing `{name}`").into())
    }

    fn call_int(&self, sym: SymId, ctx: &mut RtContext, args: &[&OwnedWord]) -> i64 {
        let Ok(out) = self.jit.call_by_name_owned(sym, ctx, args) else {
            return -1;
        };
        let val = out.as_ref(&ctx.heap).ok().and_then(|r| r.as_int());
        let _ = ctx.heap.release(out);
        val.unwrap_or(-1)
    }
}

fn bytes_to_pvec(ctx: &mut RtContext, data: &[u8]) -> Result<OwnedWord, Box<dyn Error>> {
    let words: Vec<OwnedWord> = data.iter().map(|&b| OwnedWord::int(i64::from(b))).collect();
    let refs: Vec<&OwnedWord> = words.iter().collect();
    Ok(ctx.heap.alloc_pvec_owned(&refs)?)
}

fn vec_bytes_to_pvec(ctx: &mut RtContext, items: &[&[u8]]) -> Result<OwnedWord, Box<dyn Error>> {
    let owned: Vec<OwnedWord> = items
        .iter()
        .map(|it| bytes_to_pvec(ctx, it))
        .collect::<Result<_, _>>()?;
    let refs: Vec<&OwnedWord> = owned.iter().collect();
    let res = ctx.heap.alloc_pvec_owned(&refs)?;
    for w in owned {
        ctx.heap.release(w)?;
    }
    Ok(res)
}

struct OwnedFx {
    ctx: RtContext,
    words: Vec<OwnedWord>,
    live_before: u64,
}

impl OwnedFx {
    fn from_slices(slices: &[&[u8]]) -> Self {
        let mut ctx = RtContext::new(DEFAULT_STACK_LIMIT);
        let words = slices
            .iter()
            .filter_map(|s| bytes_to_pvec(&mut ctx, s).ok())
            .collect();
        let live_before = ctx.heap.live_objects();
        Self {
            ctx,
            words,
            live_before,
        }
    }

    fn run_int(mut self, jit: &CompiledJit, sym: SymId, extra: &[&OwnedWord]) -> (Self, i64) {
        let dummy = OwnedWord::int(0);
        let mut args = [&dummy; 8];
        let n = self.words.len() + extra.len();
        for (slot, w) in args
            .iter_mut()
            .zip(self.words.iter().chain(extra.iter().copied()))
        {
            *slot = w;
        }
        let val = jit.call_int(sym, &mut self.ctx, &args[..n]);
        assert!(val > 0, "Zed scaling call failed with {val}");
        assert_eq!(self.ctx.heap.live_objects(), self.live_before);
        (self, black_box(val))
    }
}

impl Drop for OwnedFx {
    fn drop(&mut self) {
        while let Some(w) = self.words.pop() {
            let _ = self.ctx.heap.release(w);
        }
        assert_eq!(self.ctx.heap.live_objects(), 0, "OwnedFx leaked RtHeap");
    }
}

fn log_rep(r: &ScalingReport) {
    eprintln!(
        "[r9_b19_scaling] {} ({:?}): work={:.2}x ({}->{}) bytes={:?} ({}->{})",
        r.name,
        r.metric,
        r.work_ratio,
        r.work_small,
        r.work_large,
        r.bytes_ratio,
        r.bytes_small,
        r.bytes_large,
    );
}

fn assert_linear(r: &ScalingReport, min_ratio: f64, bytes_exp: BytesExpectation) -> BenchRes {
    log_rep(r);
    r.assert_work(WorkExpectation::Linear { min_ratio })?;
    r.assert_bytes(bytes_exp)?;
    assert!(
        r.work_ratio < HARD_LIMIT_RATIO,
        "{} {:.2}x",
        r.name,
        r.work_ratio
    );
    if !cfg!(debug_assertions) {
        assert!(
            r.work_ratio <= PREFERRED_RATIO,
            "{} {:.2}x",
            r.name,
            r.work_ratio
        );
        if let Some(br) = r.bytes_ratio {
            assert!(br <= PREFERRED_RATIO, "{} bytes {br:.2}x", r.name);
        }
    }
    Ok(())
}

fn build_tar_many_names(n: usize) -> (Vec<u8>, Vec<u8>) {
    let mut out = Vec::with_capacity((n + 2) * 512);
    let mut last_name = Vec::new();
    for i in 0..n {
        let name = format!("e{i:04}.txt");
        let nb = name.as_bytes();
        let mut hdr = [0u8; 512];
        hdr[..nb.len()].copy_from_slice(nb);
        hdr[124..136].copy_from_slice(b"00000000000\0");
        hdr[156] = b'0';
        hdr[257..262].copy_from_slice(b"ustar");
        hdr[148..156].fill(b' ');
        let sum: u32 = hdr.iter().map(|&b| u32::from(b)).sum();
        hdr[148..156].copy_from_slice(format!("{sum:06o}\0 ").as_bytes());
        out.extend_from_slice(&hdr);
        if i + 1 == n {
            last_name = nb.to_vec();
        }
    }
    out.resize(out.len() + 1024, 0);
    (out, last_name)
}

fn build_rar5_service_headers(n: usize) -> Vec<u8> {
    let mut out = Vec::with_capacity(8 + (n + 1) * 7);
    out.extend_from_slice(&RAR5_MAGIC);
    let (svc, end) = ([2u8, 3, 0], [2u8, 5, 0]);
    let svc_crc = crc32_ieee(&svc).to_le_bytes();
    for _ in 0..n {
        out.extend_from_slice(&svc_crc);
        out.extend_from_slice(&svc);
    }
    out.extend_from_slice(&crc32_ieee(&end).to_le_bytes());
    out.extend_from_slice(&end);
    out
}

fn find_fnv_colliding_names(count: usize) -> Vec<String> {
    let (mut out, prefix, mut buf) = (Vec::with_capacity(count), fnv1a_64_str("f/"), [0u8; 20]);
    for i in 0u64.. {
        let (mut v, mut pos) = (i, buf.len());
        while pos == buf.len() || v > 0 {
            pos -= 1;
            buf[pos] = b'0' + (v % 10) as u8;
            v /= 10;
        }
        let h = buf[pos..].iter().fold(prefix, |acc, &b| {
            (acc ^ u64::from(b)).wrapping_mul(0x0000_0100_0000_01b3)
        });
        if (h & 0x3FFF) == 0 {
            out.push(format!("f/{i}"));
            if out.len() >= count {
                break;
            }
        }
    }
    out
}

fn build_deflate_fixed(n: usize, empty_blocks: bool) -> Vec<u8> {
    let (mut out, mut buf, mut cnt) = (Vec::with_capacity(n * 2 + 8), 0u32, 0u32);
    let mut push = |bits: u32, len: u32, msb: bool| {
        for k in 0..len {
            let bit = (bits >> if msb { len - 1 - k } else { k }) & 1;
            buf |= bit << cnt;
            cnt += 1;
            if cnt == 8 {
                out.push(buf as u8);
                buf = 0;
                cnt = 0;
            }
        }
    };
    if empty_blocks {
        for i in 0..n {
            push(u32::from(i + 1 == n), 1, false);
            push(1, 2, false);
            push(0, 7, true);
        }
    } else {
        push(1, 1, false);
        push(1, 2, false);
        for _ in 0..n {
            push(0x30 + u32::from(b'a'), 8, true);
        }
        push(0, 7, true);
    }
    if cnt > 0 {
        out.push(buf as u8);
    }
    out
}

fn bench_ratio_2x(
    name: &str,
    jit: &CompiledJit,
    sym: SymId,
    iters: usize,
    a: &[u8],
    b: &[u8],
) -> BenchRes {
    let rep = check_scaling_fresh(
        name,
        1,
        iters,
        |k| OwnedFx::from_slices(&[if k == 1 { a } else { b }]),
        |fx| fx.run_int(jit, sym, &[]),
    )?;
    log_rep(&rep);
    rep.assert_work(WorkExpectation::Sublinear { max_ratio: 2.0 })?;
    Ok(())
}

fn bench_vfs_tar_dupcheck(jit: &CompiledJit) -> BenchRes {
    let sym = jit.sym("b19_vfs_tar_open_last")?;
    let rep = check_scaling_fresh(
        "vfs_tar_dupcheck_512_to_4096",
        512,
        3,
        |n| {
            let (raw, tgt) = build_tar_many_names(n);
            OwnedFx::from_slices(&[&raw, &tgt])
        },
        |fx| fx.run_int(jit, sym, &[]),
    )?;
    log_rep(&rep);
    rep.assert_work(WorkExpectation::Linear { min_ratio: 6.0 })?;
    rep.assert_bytes(BytesExpectation::MustAllocate)?;
    assert!(rep.work_ratio < HARD_LIMIT_RATIO, "{:.2}x", rep.work_ratio);
    Ok(())
}

fn bench_rar5_many_headers(jit: &CompiledJit) -> BenchRes {
    let sym = jit.sym("b19_rar5_decode_ok")?;
    let rep = check_scaling_fresh(
        "rar5_many_headers_512_to_4096",
        512,
        3,
        |n| OwnedFx::from_slices(&[&build_rar5_service_headers(n)]),
        |fx| fx.run_int(jit, sym, &[]),
    )?;
    assert_linear(&rep, 5.0, BytesExpectation::MustAllocate)?;
    let one_raw = rar5_encode(
        &[ArchiveEntry::file("p.bin", vec![b'A'; 4096 * 7])],
        RarMethod::Stored,
    )?;
    bench_ratio_2x(
        "rar5_4096_headers_vs_single_header",
        jit,
        sym,
        3,
        &one_raw,
        &build_rar5_service_headers(4096),
    )
}

fn bench_index_flood(jit: &CompiledJit) -> BenchRes {
    let names = find_fnv_colliding_names(4096);
    let (sym_build, sym_probe, reps_w) = (
        jit.sym("arc_index_build")?,
        jit.sym("arc_bench_index_lookup_o1")?,
        OwnedWord::int(1024),
    );
    let z_rep = check_scaling_fresh(
        "arc_index_flood_lookup_zed_512_to_4096",
        512,
        5,
        |n| {
            let slice: Vec<&[u8]> = names[..n].iter().map(String::as_bytes).collect();
            let mut ctx = RtContext::new(DEFAULT_STACK_LIMIT);
            let pw = vec_bytes_to_pvec(&mut ctx, &slice).ok();
            let idx = pw
                .as_ref()
                .and_then(|p| jit.jit.call_by_name_owned(sym_build, &mut ctx, &[p]).ok());
            if let Some(p) = pw {
                let _ = ctx.heap.release(p);
            }
            let words = idx
                .into_iter()
                .chain(bytes_to_pvec(&mut ctx, slice[0]).ok())
                .chain(bytes_to_pvec(&mut ctx, slice[n - 1]).ok())
                .chain(bytes_to_pvec(&mut ctx, b"f/missing").ok())
                .collect();
            let live_before = ctx.heap.live_objects();
            OwnedFx {
                ctx,
                words,
                live_before,
            }
        },
        |fx| fx.run_int(jit, sym_probe, &[&reps_w]),
    )?;
    log_rep(&z_rep);
    z_rep.assert_work(WorkExpectation::Sublinear { max_ratio: 2.0 })?;
    z_rep.assert_bytes(BytesExpectation::MustAllocate)?;
    assert!(z_rep.bytes_ratio.unwrap_or(9.9) <= 2.0);

    let r_rep = check_scaling_fresh(
        "arc_index_flood_build_rust_512_to_4096",
        512,
        5,
        |n| {
            names[..n]
                .iter()
                .map(|s| ArchiveEntry::file(s.clone(), Vec::new()))
                .collect::<Vec<_>>()
        },
        |entries| {
            let idx = ArchiveIndex::from_entries(entries);
            assert!(idx.get_exact(names[idx.len() - 1].as_str()).is_some());
            let n = idx.len();
            (idx, black_box(n))
        },
    )?;
    assert_linear(&r_rep, 4.0, BytesExpectation::MustAllocate)
}

fn bench_deflate_empty_fixed(jit: &CompiledJit) -> BenchRes {
    let sym = jit.sym("b19_inflate_ok")?;
    let rep = check_scaling_fresh(
        "deflate_empty_fixed_blocks_512_to_4096",
        512,
        5,
        |n| OwnedFx::from_slices(&[&build_deflate_fixed(n, true)]),
        |fx| fx.run_int(jit, sym, &[]),
    )?;
    assert_linear(&rep, 5.0, BytesExpectation::MustAllocate)?;
    bench_ratio_2x(
        "deflate_4096_empty_blocks_vs_one_literal_block",
        jit,
        sym,
        5,
        &build_deflate_fixed(4096, false),
        &build_deflate_fixed(4096, true),
    )
}

fn verify_negative_controls() -> BenchRes {
    let neg_quad = check_scaling(
        "neg_ctrl_quadratic_b19",
        96,
        3,
        |n| n,
        |&n| {
            let mut acc = 0u64;
            for i in 0..n {
                for j in 0..n {
                    acc = acc.wrapping_add(((i ^ j) & 31) as u64);
                }
            }
            black_box(acc)
        },
    );
    assert!(matches!(
        neg_quad,
        Err(BenchError::WorkLimitExceeded { .. })
    ));

    let neg_alloc = check_scaling(
        "neg_ctrl_alloc_expect_zero_b19",
        64,
        3,
        |n| n,
        |&n| {
            let v: Vec<u64> = (0..n as u64).collect();
            black_box(v.len())
        },
    )?;
    assert!(matches!(
        neg_alloc.assert_bytes(BytesExpectation::ExpectZero),
        Err(BenchError::UnexpectedAllocation { .. })
    ));
    assert!(matches!(
        neg_alloc.assert_work(WorkExpectation::Sublinear { max_ratio: 2.0 }),
        Err(BenchError::SublinearLimitExceeded { .. })
    ));
    Ok(())
}

#[test]
fn r9_b19_all_pmu_scaling_and_negative_controls() -> BenchRes {
    let jit = CompiledJit::compile("r9_b19_scaling", SCALING_ZED_MODS, B19_SCALING_DRIVER)?;
    bench_vfs_tar_dupcheck(&jit)?;
    bench_rar5_many_headers(&jit)?;
    bench_index_flood(&jit)?;
    bench_deflate_empty_fixed(&jit)?;
    verify_negative_controls()
}
