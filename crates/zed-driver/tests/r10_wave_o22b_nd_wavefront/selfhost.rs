//! Differential Rust-vs-Zed oracle for `zed/selfhost/rt/wavefront_affine.zed` via
//! `zed/selfhost/rt/tests/probe_wavefront_affine.zed`.

#![forbid(unsafe_code)]

use std::error::Error;
use std::fs;
use std::path::{Path, PathBuf};
use std::sync::atomic::{AtomicU64, Ordering};

use zed_codegen::{JitConfig, JitModule, OptLevel};
use zed_driver::SyntaxMode::DotAssign;
use zed_driver::{
    CompileConfig, DiagFormat, PackageConfig, compile_source_with_mode, link_workspace_to_source,
    load_workspace_from_file, render_diagnostics, word_to_kernel,
};
use zed_kernel::Value;
use zed_rt::{
    AffineDispatchMode, AffineExecMode, AffineSimdTarget, AffineTilePlan, AffineTilePolicy,
    AffineWavefrontSpec, RtContext, UnimodularSkew, WavefrontError, WavefrontSimdStripPlan,
    linear_stride_of, plan_unimodular_skew, solve_simd_step, verify_step_in_kernel,
};

type TestResult = Result<(), Box<dyn Error>>;

struct TempDirGuard(PathBuf);

impl TempDirGuard {
    fn new() -> Result<Self, Box<dyn Error>> {
        static NEXT: AtomicU64 = AtomicU64::new(1);
        let id = NEXT.fetch_add(1, Ordering::Relaxed);
        let name = format!("zed_r10_wave_o22b_selfhost_{}_{id}", std::process::id());
        let dir = std::env::temp_dir().join(name);
        let _ = fs::remove_dir_all(&dir);
        fs::create_dir_all(&dir)?;
        Ok(Self(fs::canonicalize(&dir)?))
    }
}

impl Drop for TempDirGuard {
    fn drop(&mut self) {
        let _ = fs::remove_dir_all(&self.0);
    }
}

fn err_code(err: &WavefrontError) -> i128 {
    match err {
        WavefrontError::InvalidHyperplane { .. } => 1,
        WavefrontError::EmptyDependenceSet => 2,
        WavefrontError::DimensionMismatch { .. } => 3,
        WavefrontError::NonPositiveHyperplaneStep { .. } => 4,
        WavefrontError::InvalidTileSize { .. } => 5,
        _ => 99,
    }
}

fn policy(threads: usize, no_threads: bool, quantum: usize, cells: usize) -> AffineTilePolicy {
    AffineTilePolicy {
        threads,
        no_threads,
        min_work_quantum: quantum,
        max_tile_cells: cells,
        simd: AffineSimdTarget::I32X4,
        exec: AffineExecMode::SimdStrip,
    }
}

fn skewed_box(dims: &[usize], u: &[i64]) -> (Vec<i128>, Vec<i128>) {
    let d = dims.len();
    let (mut lo, mut ext) = (Vec::with_capacity(d), Vec::with_capacity(d));
    for row in u.chunks_exact(d) {
        let (mut l, mut h) = (0i128, 0i128);
        for (&a, &n) in row.iter().zip(dims) {
            let t = i128::from(a) * (n as i128 - 1);
            l += t.min(0);
            h += t.max(0);
        }
        lo.push(l);
        ext.push(h - l + 1);
    }
    (lo, ext)
}

fn side_for_cells(d: usize, max_cells: usize) -> i128 {
    let pow_le = |base: usize| -> bool {
        let mut acc = 1usize;
        for _ in 0..d {
            match acc.checked_mul(base) {
                Some(v) if v <= max_cells => acc = v,
                _ => return false,
            }
        }
        true
    };
    let mut s = 1usize;
    while pow_le(s + 1) {
        s += 1;
    }
    s as i128
}

fn push_shape(
    out: &mut Vec<i128>,
    dims: &[usize],
    normal: &[i64],
    deps: &[&[i32]],
    pols: &[AffineTilePolicy],
) {
    let spec = match AffineWavefrontSpec::new(dims, normal, deps) {
        Err(e) => {
            out.push(-err_code(&e));
            return;
        }
        Ok(s) => s,
    };
    let (w_min, w_max) = spec.wave_bounds();
    out.extend([
        spec.volume() as i128,
        i128::from(spec.min_step()),
        i128::from(spec.lag()),
        spec.frontier_ring_width() as i128,
        i128::from(w_min),
        i128::from(w_max),
    ]);
    out.extend(spec.strides().iter().map(|&s| s as i128));
    match plan_unimodular_skew(spec.normal(), spec.deps()) {
        Err(e) => out.push(-err_code(&e)),
        Ok(sk) => {
            let (lo, ext) = skewed_box(spec.dims(), sk.matrix());
            out.extend(sk.matrix().iter().map(|&x| i128::from(x)));
            out.extend(sk.inverse().iter().map(|&x| i128::from(x)));
            out.extend(lo);
            out.extend(ext);
            out.push(i128::from(sk.verify().is_ok()));
        }
    }
    match solve_simd_step(spec.normal(), spec.strides()) {
        Ok(Some(v)) => {
            let ls = match linear_stride_of(&v.step, spec.strides()) {
                Ok(x) => i128::from(x),
                Err(e) => -err_code(&e),
            };
            let ver = match verify_step_in_kernel(spec.normal(), &v.step) {
                Ok(()) => 0,
                Err(e) => err_code(&e),
            };
            out.extend([1, i128::from(v.linear_stride), ls, ver]);
            out.extend(v.step.iter().map(|&x| i128::from(x)));
        }
        Ok(None) => out.push(0),
        Err(e) => out.push(-err_code(&e)),
    }
    for pol in pols {
        match AffineTilePlan::build(&spec, pol) {
            Err(e) => out.push(-err_code(&e)),
            Ok(p) => {
                let mode = i128::from(p.mode() == AffineDispatchMode::ParallelTiled);
                let stride = p
                    .strip_plan()
                    .map_or(0, WavefrontSimdStripPlan::linear_stride);
                out.extend([
                    mode,
                    p.p_max() as i128,
                    p.tile_wave_count() as i128,
                    p.tile_count() as i128,
                    p.workers() as i128,
                    p.lanes() as i128,
                    i128::from(stride),
                ]);
                out.extend(p.tile_extents().iter().map(|&x| x as i128));
                out.extend(p.tile_counts().iter().map(|&x| x as i128));
            }
        }
    }
}

fn rust_shapes_oracle() -> Vec<i128> {
    let p8 = policy(8, false, 65_536, 65_536);
    let p1 = policy(1, false, 65_536, 65_536);
    let pn = policy(8, true, 65_536, 65_536);
    let q8 = policy(8, false, 1, 65_536);
    let unit3: [&[i32]; 3] = [&[1, 0, 0], &[0, 1, 0], &[0, 0, 1]];
    let unit4: [&[i32]; 4] = [&[1, 0, 0, 0], &[0, 1, 0, 0], &[0, 0, 1, 0], &[0, 0, 0, 1]];
    let mut out = Vec::new();
    push_shape(
        &mut out,
        &[320, 320],
        &[1, 1],
        &[&[1, 0], &[0, 1], &[1, 1]],
        &[p8, p1, pn],
    );
    push_shape(
        &mut out,
        &[256, 256],
        &[2, 1],
        &[&[1, 0], &[1, -1]],
        &[p8, p1],
    );
    push_shape(&mut out, &[48, 48, 48], &[1, 1, 1], &unit3, &[p8]);
    push_shape(
        &mut out,
        &[32, 32, 32],
        &[2, 1, 1],
        &[&[1, 0, -1], &[0, 1, 0], &[0, 0, 1]],
        &[q8, p8],
    );
    push_shape(
        &mut out,
        &[10, 10, 10, 10],
        &[1, 1, 1, 1],
        &unit4,
        &[q8, p8],
    );
    push_shape(
        &mut out,
        &[64, 64],
        &[1, 2],
        &[&[-1, 1], &[0, 1]],
        &[policy(4, false, 1, 65_536)],
    );
    push_shape(&mut out, &[100], &[1], &[&[1]], &[policy(4, false, 1, 64)]);
    push_shape(
        &mut out,
        &[16, 16],
        &[1, 1],
        &[&[1, 0], &[0, 1]],
        &[policy(8, false, 1, 0), policy(300, false, 1, 64)],
    );
    push_shape(&mut out, &[4, 4], &[1, 1], &[&[1, -1]], &[p1]);
    push_shape(&mut out, &[4], &[1, 1], &[&[1, 0]], &[p1]);
    push_shape(&mut out, &[4, 4], &[1, 1], &[&[1, 0, 0]], &[p1]);
    push_shape(&mut out, &[4, 0], &[1, 1], &[&[1, 0]], &[p1]);
    push_shape(&mut out, &[4, 4], &[1, 1], &[], &[p1]);
    push_shape(&mut out, &[], &[], &[&[1]], &[p1]);
    out
}

fn push_direct_skews_and_solves(out: &mut Vec<i128>) {
    let ident = UnimodularSkew::identity(3);
    out.extend(ident.matrix().iter().map(|&x| i128::from(x)));
    out.extend(ident.inverse().iter().map(|&x| i128::from(x)));
    let skews: [(&[i64], Vec<Vec<i32>>); 4] = [
        (&[1, 1], vec![vec![2, -1], vec![0, 1]]),
        (&[2, 4], vec![vec![-1, 1]]),
        (&[-1, 3], vec![vec![-2, 0]]),
        (&[0, 2, 1], vec![vec![-1, 1, 0]]),
    ];
    for (n, deps) in skews {
        match plan_unimodular_skew(n, &deps) {
            Ok(s) => {
                out.extend(s.matrix().iter().map(|&x| i128::from(x)));
                out.extend(s.inverse().iter().map(|&x| i128::from(x)));
            }
            Err(e) => out.push(-err_code(&e)),
        }
    }
    let solves: [(&[i64], &[usize]); 7] = [
        (&[2, 4, 3], &[12, 3, 1]),
        (&[0, 3], &[5, 1]),
        (&[1], &[1]),
        (&[0], &[1]),
        (&[1, 1], &[1]),
        (&[-1, 2], &[7, 1]),
        (&[3, -2, 0], &[20, 4, 1]),
    ];
    for (n, s) in solves {
        match solve_simd_step(n, s) {
            Ok(Some(v)) => {
                out.push(1);
                out.push(i128::from(v.linear_stride));
                out.extend(v.step.iter().map(|&x| i128::from(x)));
            }
            Ok(None) => out.push(0),
            Err(e) => out.push(-err_code(&e)),
        }
    }
}

fn rust_direct_oracle() -> Vec<i128> {
    let mut out = Vec::new();
    for (vb, eb) in [
        (128, 64),
        (128, 32),
        (256, 32),
        (64, 64),
        (256, 0),
        (512, 32),
        (256, 64),
    ] {
        out.push(AffineSimdTarget::new(vb, eb).lanes() as i128);
    }
    for (d, cells) in [
        (2, 65_536),
        (3, 65_536),
        (4, 65_536),
        (1, 64),
        (3, 1_000),
        (2, 0),
    ] {
        out.push(side_for_cells(d, cells));
    }
    let froms: [(usize, &[i64], &[i64]); 4] = [
        (2, &[1, 0, 1, 1], &[1, 0, -1, 1]),
        (2, &[2, 0, 0, 1], &[1, 0, 0, 1]),
        (2, &[1, 0, 0], &[1, 0, 0, 1]),
        (0, &[], &[]),
    ];
    for (dim, u, inv) in froms {
        out.push(match UnimodularSkew::from_parts(dim, u, inv) {
            Ok(_) => 0,
            Err(e) => -err_code(&e),
        });
    }
    for (n, v) in [
        (&[1i64, 1][..], &[1i64, -1][..]),
        (&[1, 1], &[1, 1]),
        (&[1, 1], &[0, 0]),
        (&[1, 1], &[1]),
    ] {
        out.push(match verify_step_in_kernel(n, v) {
            Ok(()) => 0,
            Err(e) => err_code(&e),
        });
    }
    for (v, s) in [(&[1i64, -1][..], &[320usize, 1][..]), (&[1], &[320, 1])] {
        out.push(match linear_stride_of(v, s) {
            Ok(x) => i128::from(x),
            Err(e) => -err_code(&e),
        });
    }
    push_direct_skews_and_solves(&mut out);
    out
}

fn eval_selfhost_probe() -> Result<Vec<i128>, Box<dyn Error>> {
    let tmp = TempDirGuard::new()?;
    let root = Path::new(env!("CARGO_MANIFEST_DIR")).join("../../zed/selfhost/rt");
    fs::write(
        tmp.0.join("zed.manifest"),
        "version = \"0.1.0\";\ncompiler = \"0.1.0\";\n",
    )?;
    fs::create_dir_all(tmp.0.join("rt/tests"))?;
    fs::copy(
        root.join("wavefront_affine.zed"),
        tmp.0.join("rt/wavefront_affine.zed"),
    )?;
    fs::copy(
        root.join("tests/probe_wavefront_affine.zed"),
        tmp.0.join("rt/tests/probe_wavefront_affine.zed"),
    )?;
    let entry = tmp.0.join("entry.zed");
    fs::write(
        &entry,
        "//! Selfhost probe entry.\n\
         import rt.tests.probe_wavefront_affine.{probe_wavefront_affine};\n\
         /// Runs the affine wavefront planning probe.\n\
         run_probe() -> [int] = probe_wavefront_affine();\n\
         /// Unused entry point.\n\
         main() -> int = 0;\n",
    )?;
    let cfg = PackageConfig {
        syntax_mode: DotAssign,
        ..PackageConfig::default()
    };
    let ws = load_workspace_from_file(&entry, &cfg)?;
    if ws.has_errors() {
        return Err(
            render_diagnostics(ws.diagnostics.as_slice(), &ws.sources, DiagFormat::Plain).into(),
        );
    }
    let linked = link_workspace_to_source(&ws);
    let unit = compile_source_with_mode(
        "r10_wave_o22b_selfhost",
        &linked,
        CompileConfig::default(),
        DotAssign,
    )?;
    assert!(
        !unit.has_errors() && unit.diagnostics.warning_count() == 0,
        "{}",
        unit.render_diagnostics(DiagFormat::Plain)
    );
    let res = unit.residual().ok_or("missing residual ZIR")?;
    let jit = JitModule::compile(
        &res.residual_module,
        &res.residual_rc_plan,
        JitConfig {
            opt_level: OptLevel::Speed,
            atoms: unit.atoms,
            ..JitConfig::default()
        },
    )?;
    let sym = unit
        .interner
        .get("run_probe")
        .ok_or("missing JIT symbol `run_probe`")?;
    let mut ctx = RtContext::default();
    let owned = jit.call_by_name_owned(sym, &mut ctx, &[])?;
    let val = word_to_kernel(&ctx, owned.as_ref(&ctx.heap)?)?;
    ctx.heap.release(owned).map_err(|e| format!("{e:?}"))?;
    assert_eq!(ctx.heap.live_objects(), 0, "selfhost probe leaked RtHeap");
    let items = match &val {
        Value::Tuple(items) => items.as_slice(),
        other => return Err(format!("expected Tuple/Array, got {other:?}").into()),
    };
    items
        .iter()
        .map(|v| match v {
            Value::Int(n) => n.to_i128().ok_or_else(|| "int out of i128 range".into()),
            other => Err(format!("expected Int, got {other:?}").into()),
        })
        .collect()
}

pub(super) fn selfhost_affine_probe_matches_rust_oracle() -> TestResult {
    let mut want = rust_shapes_oracle();
    want.extend(rust_direct_oracle());
    let got = eval_selfhost_probe()?;
    assert_eq!(got, want, "selfhost wavefront_affine.zed != Rust oracle");
    Ok(())
}
