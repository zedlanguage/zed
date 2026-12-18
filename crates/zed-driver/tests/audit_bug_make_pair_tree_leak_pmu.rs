//! P0 memory-leak bisect, structural diagnostic probe, 4-way `< 1 MB` stripped ELF parity,
//! and Core-0 hardware-PMU `1x -> 8x` scaling test for `make_pair_tree(6)` in
//! `zed/tests/part19_wave_opts_and_runtime_parity_test.zed`.

#![forbid(unsafe_code)]

use std::error::Error;
use std::fs;
use std::path::PathBuf;

use zed_benchkit::{
    BenchError, BytesExpectation, CountingAllocator, PREFERRED_RATIO, WorkExpectation, black_box,
    check_scaling,
};
use zed_codegen::ffi_call::extract_elf_rpaths;
use zed_codegen::{COMPILER_SYMBOL_DENYLIST, JitConfig, JitModule, OptLevel, check_standalone_elf};
use zed_driver::SyntaxMode::DotAssign;
use zed_driver::{
    BuildConfig, CompileConfig, MAX_STANDALONE_AOT_BYTES, OracleConfig, RunConfig, build_aot,
    compile_source_with_mode, run_jit, run_tests_file_with_mode, verify_differential_with_mode,
};
use zed_rt::{OwnedWord, RtContext};
use zed_zir::{
    CanonicalNicheContext, CanonicalNicheKind, NodeKind, PrimOp, RcOp, ZirType,
    classify_canonical_niche,
};

#[global_allocator]
static ALLOC: CountingAllocator = CountingAllocator;

type TestRes = Result<(), Box<dyn Error>>;

const PAIR_TREE_HEADER: &str = r#"
type PairTree = #leaf | (PairTree, PairTree);
local make_pair_tree(d: int[0..=10]) -> PairTree = if d == 0 { #leaf } else {
  (make_pair_tree(d - 1), make_pair_tree(d - 1))
};
local check_pair_tree(t: PairTree) -> int = match t {
  #leaf -> 1,
  (l, r) -> 1 + check_pair_tree(l) + check_pair_tree(r),
};
"#;

const STANDALONE_PAIR_TREE_D6: &str = r#"
type PairTree = #leaf | (PairTree, PairTree);
local make_pair_tree(d: int[0..=10]) -> PairTree = if d == 0 { #leaf } else {
  (make_pair_tree(d - 1), make_pair_tree(d - 1))
};
local check_pair_tree(t: PairTree) -> int = match t {
  #leaf -> 1,
  (l, r) -> 1 + check_pair_tree(l) + check_pair_tree(r),
};
main() -> int = check_pair_tree(make_pair_tree(6));
"#;

const MINIMAL_CROSS_REPR_REPRO: &str = r#"
type PairTree = #leaf | (PairTree, PairTree);
local make_pair_tree(d: int[0..=10]) -> PairTree = if d == 0 { #leaf } else {
  (make_pair_tree(d - 1), make_pair_tree(d - 1))
};
local check_pair_tree(t: PairTree) -> int = match t {
  #leaf -> 1,
  (l, r) -> 1 + check_pair_tree(l) + check_pair_tree(r),
};
local escaping_pair_loop(n: int) -> (int, int) = loop i {
  initial acc: (int, int) = (1, 2);
  while i < n;
  acc' = (acc[1], acc[0] + acc[1]);
  acc'
};
main() -> bool {
  a = check_pair_tree(make_pair_tree(6)) == 127;
  esc = escaping_pair_loop(6);
  a && esc[0] == 21 && esc[1] == 34
}
"#;

const TREE_PLUS_RECORD_SOURCE: &str = r#"
type PairTree = #leaf | (PairTree, PairTree);
type PairRec = { a: int, b: int };
local make_pair_tree(d: int[0..=10]) -> PairTree = if d == 0 { #leaf } else {
  (make_pair_tree(d - 1), make_pair_tree(d - 1))
};
local check_pair_tree(t: PairTree) -> int = match t {
  #leaf -> 1,
  (l, r) -> 1 + check_pair_tree(l) + check_pair_tree(r),
};
local record_pair_loop(n: int) -> int = loop i {
  initial r: PairRec = { a: 1, b: 2 };
  while i < n;
  r' = { a: r.b, b: r.a + r.b };
  r'.b
};
main() -> bool = check_pair_tree(make_pair_tree(6)) == 127 && record_pair_loop(6) == 34;
"#;

const PAIR_TREE_PMU_SOURCE: &str = r#"
type PairTree = #leaf | (PairTree, PairTree);
local make_pair_tree(d: int[0..=10]) -> PairTree = if d == 0 { #leaf } else {
  (make_pair_tree(d - 1), make_pair_tree(d - 1))
};
local check_pair_tree(t: PairTree) -> int = match t {
  #leaf -> 1,
  (l, r) -> 1 + check_pair_tree(l) + check_pair_tree(r),
};
bench_pair_tree_reps(n: int) -> int = loop i {
  initial acc = 0;
  while i < n;
  acc' = acc + check_pair_tree(make_pair_tree(5));
  acc'
};
main() -> int = bench_pair_tree_reps(4);
"#;

fn run_cfg(use_residual: bool, opt_level: OptLevel, enable_proof_opts: bool) -> RunConfig {
    RunConfig {
        use_residual,
        opt_level,
        enable_proof_opts,
        ..RunConfig::default()
    }
}

fn repo_root() -> PathBuf {
    PathBuf::from(env!("CARGO_MANIFEST_DIR"))
        .parent()
        .and_then(|p| p.parent())
        .map(PathBuf::from)
        .unwrap_or_else(|| PathBuf::from("."))
}

fn is_niched_pair_union(ty: &ZirType) -> bool {
    let info = classify_canonical_niche(ty, None, CanonicalNicheContext::default());
    matches!(
        info.kind,
        CanonicalNicheKind::NichedPtr { bare_atom_count: 1 }
    )
}

fn is_niched_pair_component_type(ty: &ZirType) -> bool {
    if is_niched_pair_union(ty) {
        return true;
    }
    matches!(
        ty,
        ZirType::Tuple(elems)
            if elems.len() == 2 && elems.iter().all(is_niched_pair_union)
    )
}

#[test]
fn pair_tree_standalone_and_disjoint_loops_zero_leaks() -> TestRes {
    for (depth, expected) in [
        (0, "int:1"),
        (1, "int:3"),
        (2, "int:7"),
        (3, "int:15"),
        (6, "int:127"),
    ] {
        let src = format!(
            "{PAIR_TREE_HEADER}\nmain() -> int = check_pair_tree(make_pair_tree({depth}));"
        );
        let unit = compile_source_with_mode(
            &format!("pair_tree_d{depth}"),
            &src,
            CompileConfig::default(),
            DotAssign,
        )?;
        for cfg in [
            run_cfg(false, OptLevel::Fast, false),
            run_cfg(true, OptLevel::Fast, false),
            run_cfg(false, OptLevel::Speed, true),
            run_cfg(true, OptLevel::Speed, true),
        ] {
            let out = run_jit(&unit, &cfg, None)?;
            assert_eq!(out.canonical, expected);
            assert_eq!(out.live_objects, 0, "depth={depth} cfg={cfg:?}");
        }
    }

    let rec_unit = compile_source_with_mode(
        "tree_plus_rec",
        TREE_PLUS_RECORD_SOURCE,
        CompileConfig::default(),
        DotAssign,
    )?;
    let rec_out = run_jit(&rec_unit, &run_cfg(true, OptLevel::Speed, true), None)?;
    assert_eq!(rec_out.canonical, "bool:true");
    assert_eq!(rec_out.live_objects, 0);

    let repro_unit = compile_source_with_mode(
        "tree_plus_esc_noproof",
        MINIMAL_CROSS_REPR_REPRO,
        CompileConfig::default(),
        DotAssign,
    )?;
    for cfg in [
        run_cfg(false, OptLevel::Fast, false),
        run_cfg(true, OptLevel::Fast, false),
        run_cfg(true, OptLevel::Speed, false),
    ] {
        let out = run_jit(&repro_unit, &cfg, None)?;
        assert_eq!(out.canonical, "bool:true");
        assert_eq!(out.live_objects, 0, "repro noproof cfg={cfg:?}");
    }

    let part19 = repo_root().join("zed/tests/part19_wave_opts_and_runtime_parity_test.zed");
    for cfg in [
        run_cfg(false, OptLevel::Fast, false),
        run_cfg(true, OptLevel::Fast, false),
        run_cfg(true, OptLevel::Speed, false),
    ] {
        let sum = run_tests_file_with_mode(&part19, &cfg, DotAssign)?;
        assert_eq!(sum.failed, 0, "part19 noproof failures: {:?}", sum.cases);
        assert!(sum.passed >= 7);
    }
    Ok(())
}

#[test]
fn cross_repr_try_reuse_structural_diagnostic_probe() -> TestRes {
    let unit = compile_source_with_mode(
        "cross_repr_probe",
        MINIMAL_CROSS_REPR_REPRO,
        CompileConfig::default(),
        DotAssign,
    )?;
    let res = unit.staged.residual.as_ref().ok_or("missing residual")?;
    let module = &res.residual_module;
    let rc_plan = &res.residual_rc_plan;

    let mut cross_repr_sites = 0usize;
    for (nid, node) in module.nodes.iter_enumerated() {
        if !matches!(node.kind, NodeKind::Prim(PrimOp::TupleMake)) {
            continue;
        }
        let Some(nplan) = rc_plan.node(nid) else {
            continue;
        };
        let Some(&out_vid) = module.node_outputs(nid).and_then(|outs| outs.first()) else {
            continue;
        };
        let Some(out_fact) = module.edge_fact(out_vid) else {
            continue;
        };
        for &op in &nplan.pre {
            if let RcOp::TryReuse { from, target_node } = op
                && target_node == nid
                && let Some(from_fact) = module.edge_fact(from)
                && is_niched_pair_component_type(&from_fact.ty)
                && !is_niched_pair_component_type(&out_fact.ty)
            {
                cross_repr_sites += 1;
                eprintln!(
                    "[bug63_probe] cross-repr TryReuse confirmed: from={from:?} ({:?}) -> \
                     target_node={nid:?} out={out_vid:?} ({:?})",
                    from_fact.ty, out_fact.ty
                );
            }
        }
    }
    assert!(
        cross_repr_sites >= 1,
        "expected cross-representation RcOp::TryReuse from NichedPtr PairTree to non-niched TupleMake"
    );
    Ok(())
}

#[test]
fn pair_tree_4way_differential_and_stripped_elf_under_1mb() -> TestRes {
    let diff = verify_differential_with_mode(
        "pair_tree_4way",
        STANDALONE_PAIR_TREE_D6,
        &OracleConfig::default(),
        DotAssign,
    )?;
    assert_eq!(
        [
            diff.kernel_canonical.as_str(),
            diff.jit_pre_pe_canonical.as_str(),
            diff.jit_post_pe_canonical.as_str(),
            diff.aot_canonical.as_str(),
        ],
        ["int:127"; 4]
    );
    assert!(diff.aot_size_bytes < MAX_STANDALONE_AOT_BYTES);

    let unit = compile_source_with_mode(
        "pair_tree_elf",
        STANDALONE_PAIR_TREE_D6,
        CompileConfig::default(),
        DotAssign,
    )?;
    let elf_p = std::env::temp_dir().join(format!("zed_pair_tree_elf_{}.bin", std::process::id()));
    let _ = fs::remove_file(&elf_p);
    let mut bcfg = BuildConfig::new(elf_p.clone());
    bcfg.strip = true;
    let _ = build_aot(&unit, &bcfg)?;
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
        "[bug63_4way] canonical={} stripped_elf={} B debug_bytes={} live_objects=0",
        diff.aot_canonical, audit.total_bytes, audit.debug_bytes
    );
    Ok(())
}

#[test]
fn pair_tree_core0_pmu_1x_to_8x_scaling_and_negative_controls() -> TestRes {
    let unit = compile_source_with_mode(
        "pair_tree_pmu",
        PAIR_TREE_PMU_SOURCE,
        CompileConfig::default(),
        DotAssign,
    )?;
    let res = unit.staged.residual.as_ref().ok_or("missing residual")?;
    let jcfg = JitConfig {
        opt_level: OptLevel::Speed,
        ..JitConfig::default()
    };
    let jit = JitModule::compile(&res.residual_module, &res.residual_rc_plan, jcfg)?;
    let fid = res
        .residual_module
        .funcs
        .iter_enumerated()
        .find(|(_, f)| unit.interner.resolve(f.name) == Some("bench_pair_tree_reps"))
        .map(|(id, _)| id)
        .ok_or("missing bench_pair_tree_reps")?;

    let mut ctx = RtContext::default();
    let rep = check_scaling(
        "bench_pair_tree_reps",
        8,
        64,
        |n| n,
        |&n| {
            let arg = OwnedWord::int(i64::try_from(n).unwrap_or(8));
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
        "[bug63_pmu] {} {:?} {:.2}x ({}->{}) b={:?}",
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

    let quad = check_scaling(
        "bug63_neg_quad",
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
        "bug63_neg_alloc",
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
