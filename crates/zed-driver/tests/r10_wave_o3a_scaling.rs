//! Hardware-PMU `1x -> 8x` scaling benchmarks and negative controls for Wave O3-A
//! (`NichedPairNode` 24-byte slab allocation, iterative teardown, and read-only traversal).

#![forbid(unsafe_code)]

use std::error::Error;
use std::hint::black_box;

use zed_benchkit::{BytesExpectation, CountingAllocator, WorkExpectation, check_scaling};
use zed_codegen::{JitConfig, JitModule, OptLevel};
use zed_driver::{
    CompileConfig, CompiledUnit, DiagFormat, MiddleEndLevel, SyntaxMode, compile_source_with_mode,
};
use zed_rt::{OwnedWord, RtContext};

#[global_allocator]
static ALLOC: CountingAllocator = CountingAllocator;

type TestRes = Result<(), Box<dyn Error>>;

const NICHE_TREE_SCALING_SRC: &str = r#"
type Tree = #leaf | (Tree, Tree);

make_tree(d: int[0..=20]) -> Tree = if d == 0 {
  #leaf
} else {
  (make_tree(d - 1), make_tree(d - 1))
};

check_tree(t: Tree) -> int = match t {
  #leaf -> 1,
  (l, r) -> 1 + check_tree(l) + check_tree(r),
};

build_chain_and_count(n: int) -> int = {
  t = loop i {
    initial .acc: Tree = #leaf;
    while i < n;
    acc' = (#leaf, acc);
  }.acc;
  check_tree(t)
};

read_only_loop(t: Tree, n: int) -> int = loop i {
  initial .acc: int = 0;
  while i < n;
  acc' = acc + check_tree(t);
}.acc;

main(m: MainArgs) -> int = {
  t = make_tree(4);
  build_chain_and_count(m.args.len + 4) + read_only_loop(t, m.args.len + 4)
};
"#;

fn compile_o3a_jit(entries: &[&str]) -> Result<(JitModule, Vec<zed_zir::FuncId>), Box<dyn Error>> {
    let cu: CompiledUnit = compile_source_with_mode(
        "o3a_scaling.zed",
        NICHE_TREE_SCALING_SRC,
        CompileConfig::at(MiddleEndLevel::Release),
        SyntaxMode::DotAssign,
    )?;
    if cu.has_errors() {
        return Err(cu.render_diagnostics(DiagFormat::Plain).into());
    }
    let res = cu.staged.residual.as_ref().ok_or("missing residual")?;
    let mut fids = Vec::with_capacity(entries.len());
    for &entry_name in entries {
        let fid = res
            .residual_module
            .funcs
            .iter_enumerated()
            .find(|(_, f)| cu.interner.resolve(f.name) == Some(entry_name))
            .map(|(id, _)| id)
            .ok_or_else(|| format!("missing entry func `{entry_name}`"))?;
        fids.push(fid);
    }
    let jit = JitModule::compile(
        &res.residual_module,
        &res.residual_rc_plan,
        JitConfig {
            opt_level: OptLevel::Speed,
            atoms: cu.atoms,
            ..JitConfig::default()
        },
    )?;
    Ok((jit, fids))
}

#[test]
fn wave_o3a_niched_tree_build_teardown_linear_pmu_scaling() -> TestRes {
    let (jit, fids) = compile_o3a_jit(&["build_chain_and_count"])?;
    let fid = fids[0];
    let mut warm_ctx = RtContext::new(256);
    let warm_arg = OwnedWord::int(16);
    let w0 = jit.call_func_owned(fid, &mut warm_ctx, &[&warm_arg])?;
    assert_eq!(w0.as_int(), Some(33));
    warm_ctx.heap.release(w0)?;
    assert_eq!(warm_ctx.heap.live_objects(), 0);

    let rep = check_scaling(
        "wave_o3a_niched_tree_build_teardown",
        512,
        3,
        |n| n as i64,
        |&n| {
            let mut ctx = RtContext::new(256);
            let arg = OwnedWord::int(black_box(n));
            let w = jit
                .call_func_owned(fid, &mut ctx, &[&arg])
                .unwrap_or_else(|_| OwnedWord::int(0));
            let v = w.as_int().unwrap_or(0);
            let _ = ctx.heap.release(w);
            assert_eq!(ctx.heap.live_objects(), 0);
            black_box(v)
        },
    )?;
    rep.assert_bytes(BytesExpectation::MustAllocate)?;
    rep.assert_work(WorkExpectation::Linear { min_ratio: 1.5 })?;
    Ok(())
}

#[test]
fn wave_o3a_niched_tree_readonly_traversal_zero_alloc_pmu_scaling() -> TestRes {
    let (jit, fids) = compile_o3a_jit(&["make_tree", "read_only_loop"])?;
    let (make_fid, read_fid) = (fids[0], fids[1]);
    let mut ctx = RtContext::new(256);
    let depth = OwnedWord::int(4);
    let tree = jit.call_func_owned(make_fid, &mut ctx, &[&depth])?;
    let warm_n = OwnedWord::int(4);
    let w0 = jit.call_func_owned(read_fid, &mut ctx, &[&tree, &warm_n])?;
    assert_eq!(w0.as_int(), Some(4 * 31));
    ctx.heap.release(w0)?;

    let rep = check_scaling(
        "wave_o3a_niched_tree_readonly_traversal",
        128,
        3,
        |n| n as i64,
        |&n| {
            let arg = OwnedWord::int(black_box(n));
            let w = jit
                .call_func_owned(read_fid, &mut ctx, &[&tree, &arg])
                .unwrap_or_else(|_| OwnedWord::int(0));
            let v = w.as_int().unwrap_or(0);
            let _ = ctx.heap.release(w);
            black_box(v)
        },
    )?;
    ctx.heap.release(tree)?;
    assert_eq!(ctx.heap.live_objects(), 0);
    rep.assert_bytes(BytesExpectation::ExpectZero)?;
    rep.assert_work(WorkExpectation::Linear { min_ratio: 1.5 })?;
    Ok(())
}

#[test]
fn wave_o3a_scaling_negative_controls() -> TestRes {
    let quad = check_scaling(
        "wave_o3a_neg_quadratic",
        64,
        3,
        |n| n,
        |&n| {
            let mut s = 0u64;
            for i in 0..black_box(n) {
                for j in 0..n {
                    s = s.wrapping_add((i ^ j) as u64);
                }
            }
            black_box(s)
        },
    );
    assert!(quad.is_err(), "quadratic work must fail linear check");

    let alloc_rep = check_scaling(
        "wave_o3a_neg_unexpected_alloc",
        256,
        3,
        |n| n,
        |&n| {
            let v: Vec<u64> = (0..black_box(n) as u64).collect();
            black_box(v.len())
        },
    )?;
    assert!(
        alloc_rep
            .assert_bytes(BytesExpectation::ExpectZero)
            .is_err()
    );
    Ok(())
}
