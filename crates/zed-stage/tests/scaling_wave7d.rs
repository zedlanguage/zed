//! Hardened hardware-PMU `O(n log n)` 1x-vs-8x scaling benchmarks for:
//! - Many independent waiting `Once` self-loops (`extract_once_cycle_witnesses`)
//! - Single large waiting `Once` cycle (`extract_once_cycle_witnesses`)
//! - Growing big-integer bit widths in `const_val_mem_bytes`, `PeCache`, and
//!   `eval_r1_expr` VM stack pushes/pops.

#![forbid(unsafe_code)]

use std::hint::black_box;

use zed_benchkit::{
    BenchError, BytesExpectation, CountingAllocator, PREFERRED_RATIO, ScalingReport,
    WorkExpectation, check_scaling, check_scaling_fresh,
};
use zed_hash::FastHashMap;
use zed_intern::Interner;
use zed_num::Int;
use zed_resolve::{DefId, PreludeConfig, ResolvedUnit, resolve_unit};
use zed_span::{FileId, Span};
use zed_stage::dag::{CompileDag, CompileNodeId, CompileNodeKind, EdgeKind};
use zed_stage::{
    PeCache, PeEvalOutcome, PureFnTable, StageLimits, build_residual_zir, compile_unit_interleaved,
    const_val_mem_bytes, eval_r1_expr,
};
use zed_syntax::ast::{Decl, DeclId, ExprId};
use zed_syntax::{ParseOutput, parse_module};
use zed_zir::{
    ConstVal, EdgeFact, ModuleBuilder, NodeKind, ParamSpec, PrimOp, RegionKind, ZirModule, ZirType,
};

#[global_allocator]
static ALLOC: CountingAllocator = CountingAllocator;

fn build_many_once_self_loops(n: usize) -> (usize, CompileDag, Vec<bool>) {
    let mut dag = CompileDag::new();
    for i in 0..n {
        let u = dag.add_node(
            CompileNodeKind::CheckDecl {
                decl: DeclId(i as u32),
                def: Some(DefId(i as u32)),
            },
            "loop",
            Span::synthetic(),
        );
        dag.add_edge(u, u, EdgeKind::HardDep);
    }
    let waiting = vec![true; n];
    (n, dag, waiting)
}

fn build_single_large_once_cycle(n: usize) -> (usize, CompileDag, Vec<bool>) {
    let mut dag = CompileDag::new();
    let mut nodes: Vec<CompileNodeId> = Vec::with_capacity(n);
    for i in 0..n {
        let u = dag.add_node(
            CompileNodeKind::CheckDecl {
                decl: DeclId(i as u32),
                def: Some(DefId(i as u32)),
            },
            "ring",
            Span::synthetic(),
        );
        nodes.push(u);
    }
    for i in 0..n {
        dag.add_edge(nodes[i], nodes[(i + 1) % n], EdgeKind::HardDep);
    }
    let waiting = vec![true; n];
    (n, dag, waiting)
}

struct BigIntVmFixture {
    parsed: ParseOutput,
    resolved: ResolvedUnit,
    interner: Interner,
    pure_fns: PureFnTable,
    known: FastHashMap<DefId, ConstVal>,
    root_expr: ExprId,
    big_val: ConstVal,
}

fn prepare_bigint_vm_fixture(bit_width: usize) -> BigIntVmFixture {
    let mut interner = Interner::new();
    let src = "\
step(n: int, x: int) -> int = if n <= 0 { x } else { step(n - 1, x) };
big_k = 1;
run_k = step(16, big_k);
";
    let parsed = parse_module(FileId(77), src, &mut interner);
    let prelude = PreludeConfig::standard(&mut interner);
    let resolved = resolve_unit(&parsed.arena, &parsed.top_decls, &interner, &prelude);
    let mut pure_fns = PureFnTable::default();
    for &d in &parsed.top_decls {
        pure_fns.register_decl(&parsed.arena, &resolved, d);
    }
    pure_fns.finalize_transitive_purity(&parsed.arena, &resolved, &interner);

    let big_int = Int::from(2).pow(bit_width as u32);
    let big_val = ConstVal::Int(big_int);
    let k_def_opt = resolved.decl_def(parsed.top_decls[1]);
    assert!(k_def_opt.is_some(), "big_k def");
    let k_def = k_def_opt.unwrap_or(DefId(0));
    let mut known = FastHashMap::default();
    known.insert(k_def, big_val.clone());
    let root_opt = match parsed.arena.decl(parsed.top_decls[2]) {
        Some(Decl::Bind { value, .. }) => Some(*value),
        _ => None,
    };
    assert!(root_opt.is_some(), "missing run_k bind");
    let root_expr = root_opt.unwrap_or(ExprId(0));
    BigIntVmFixture {
        parsed,
        resolved,
        interner,
        pure_fns,
        known,
        root_expr,
        big_val,
    }
}

struct DeepChainFixture {
    module: ZirModule,
    interner: Interner,
}

fn prepare_deep_pure_chain_fixture(n: usize) -> DeepChainFixture {
    let mut src = String::new();
    for i in 0..n {
        let next = i + 1;
        src.push_str(&format!(
            "c_{i}(x: int) -> int = if x > 0 {{ c_{next}(x - 1) + 1 }} else {{ c_{next}(0) }};\n"
        ));
    }
    src.push_str(&format!("c_{n}(x: int) -> int = x;\n"));
    src.push_str("main(x: int) -> int = c_0(x);\n");

    let mut interner = Interner::new();
    let staged = compile_unit_interleaved(FileId(78), &src, &mut interner, StageLimits::default());
    assert!(staged.is_ok(), "deep chain staging succeeds");
    let module = staged
        .ok()
        .and_then(|u| u.elaborated)
        .map_or_else(ZirModule::default, |e| e.module);
    assert_eq!(module.funcs.len(), n + 2);
    DeepChainFixture { module, interner }
}

fn assert_scaling(report: &ScalingReport, require_bytes: bool) {
    eprintln!(
        "{}: work={:.2}x ({} -> {}) bytes={:?} ({:?} -> {:?}) metric={:?}",
        report.name,
        report.work_ratio,
        report.work_small,
        report.work_large,
        report.bytes_ratio,
        report.bytes_small,
        report.bytes_large,
        report.metric,
    );
    let work_check = report.assert_work(WorkExpectation::Linear { min_ratio: 4.0 });
    assert!(
        work_check.is_ok(),
        "{} failed WorkExpectation::Linear: {:?}",
        report.name,
        work_check.err()
    );
    assert!(
        !report.above_preferred && report.work_ratio <= PREFERRED_RATIO,
        "{} work_ratio {:.2}x exceeded {:.1}x",
        report.name,
        report.work_ratio,
        PREFERRED_RATIO,
    );
    if require_bytes {
        let bytes_check = report.assert_bytes(BytesExpectation::MustAllocate);
        assert!(
            bytes_check.is_ok(),
            "{} failed BytesExpectation::MustAllocate: {:?}",
            report.name,
            bytes_check.err()
        );
    }
    if let Some(br) = report.bytes_ratio {
        assert!(
            br <= PREFERRED_RATIO,
            "{} bytes_ratio {:.2}x exceeded {:.1}x",
            report.name,
            br,
            PREFERRED_RATIO,
        );
    }
}

#[test]
fn zed_stage_wave7d_hardened_scaling_suite() {
    let many_loops_rep = check_scaling(
        "compile_dag_many_once_self_loops",
        500,
        3,
        build_many_once_self_loops,
        |(n, dag, waiting)| {
            let witnesses = dag.extract_once_cycle_witnesses(waiting);
            assert_eq!(witnesses.len(), *n);
            black_box(witnesses)
        },
    )
    .expect("many self-loops benchmark succeeds");
    assert_scaling(&many_loops_rep, true);

    let single_ring_rep = check_scaling(
        "compile_dag_single_large_once_cycle",
        500,
        3,
        build_single_large_once_cycle,
        |(n, dag, waiting)| {
            let witnesses = dag.extract_once_cycle_witnesses(waiting);
            assert_eq!(witnesses.len(), 1);
            assert_eq!(witnesses[0].cycle_nodes.len(), *n + 1);
            black_box(witnesses)
        },
    )
    .expect("single large cycle benchmark succeeds");
    assert_scaling(&single_ring_rep, true);

    let bigint_vm_rep = check_scaling_fresh(
        "eval_r1_bigint_mem_bytes_and_stack",
        32_768,
        3,
        prepare_bigint_vm_fixture,
        |fix| {
            let expected_bytes = const_val_mem_bytes(&fix.big_val);
            assert!(expected_bytes > 4_000);
            let mut digest_acc = 0u8;
            for idx in 0..8u32 {
                let d1 = PeCache::key_for_expr(fix.root_expr, &[(DefId(idx), &fix.big_val)]);
                let d2 = PeCache::key_for_call(
                    DefId(idx),
                    std::slice::from_ref(&fix.big_val),
                    Some(&fix.interner),
                );
                digest_acc ^= d1.as_bytes()[0] ^ d2.as_bytes()[0];
            }
            let outcome = eval_r1_expr(
                &fix.parsed.arena,
                &fix.resolved,
                &fix.interner,
                fix.root_expr,
                &fix.known,
                &fix.pure_fns,
                StageLimits::default(),
            );
            assert!(
                matches!(&outcome, PeEvalOutcome::Evaluated(v) if v == &fix.big_val),
                "expected Evaluated(big_val), got {outcome:?}"
            );
            black_box((digest_acc, expected_bytes));
            (outcome, fix)
        },
    )
    .expect("bigint VM stack + canonical hash benchmark succeeds");
    assert_scaling(&bigint_vm_rep, true);

    let chain_rep = check_scaling_fresh(
        "residual_zir_deep_pure_call_chain",
        16,
        3,
        prepare_deep_pure_chain_fixture,
        |fix| {
            let res = build_residual_zir(&fix.module, &FastHashMap::default(), &fix.interner);
            assert!(res.is_ok(), "memoized residual chain fold succeeds");
            let res = res.ok();
            black_box(&res);
            (res, fix)
        },
    )
    .expect("deep pure call chain residual fold benchmark succeeds");
    assert_scaling(&chain_rep, true);

    check_nested_gamma_scaling("residual_zir_nested_gamma_topo", false).expect("same selector");

    // Negative control (`R2-A06`): prove an O(n^2) regression fails `check_scaling` loudly.
    let quad_neg = check_scaling(
        "zed_stage_wave7d_quadratic_neg_control",
        64,
        3,
        |n| n,
        |&n| {
            let mut acc = 0u64;
            for i in 0..n as u64 {
                for j in 0..n as u64 {
                    acc = acc.wrapping_add(i.wrapping_mul(j) ^ 0x9e37_79b9);
                }
            }
            black_box(acc)
        },
    );
    assert!(
        matches!(quad_neg, Err(BenchError::WorkLimitExceeded { .. })),
        "expected quadratic negative control to fail WorkLimitExceeded, got {quad_neg:?}"
    );
}

#[test]
fn residual_zir_nested_gamma_distinct_selectors() {
    check_nested_gamma_scaling("residual_zir_nested_gamma_distinct_selectors", true)
        .expect("distinct selectors");
}

fn check_nested_gamma_scaling(
    name: &str,
    distinct: bool,
) -> Result<(), Box<dyn std::error::Error>> {
    let small = prepare_nested_gamma_fixture(96, distinct)?;
    let large = prepare_nested_gamma_fixture(768, distinct)?;
    let residual = |fix: &DeepChainFixture| {
        build_residual_zir(&fix.module, &FastHashMap::default(), &fix.interner)
    };
    // Check both residual shapes outside the measured window.
    for (depth, fix) in [(96, &small), (768, &large)] {
        let result = residual(fix)?;
        let gammas = result
            .residual_module
            .nodes
            .iter_enumerated()
            .filter(|(_, n)| matches!(n.kind, NodeKind::Gamma { .. }))
            .count();
        let expected = if distinct { depth } else { 1 };
        assert_eq!(gammas, expected);
        assert_eq!(result.pruned_branches, depth - expected);
    }
    let report = check_scaling(
        name,
        96,
        3,
        |depth| if depth == 96 { &small } else { &large },
        |fix| {
            let result = residual(fix);
            assert!(result.is_ok(), "nested Gamma residual");
            result
        },
    )?;
    assert_scaling(&report, true);
    Ok(())
}

fn prepare_nested_gamma_fixture(
    depth: usize,
    distinct: bool,
) -> Result<DeepChainFixture, zed_zir::ZirError> {
    let mut interner = Interner::new();
    let int_f = EdgeFact::typed(ZirType::Int);
    let bool_f = EdgeFact::typed(ZirType::Bool);
    let mut b = ModuleBuilder::new();
    let selector_count = if distinct { depth } else { 1 };
    let mut params = vec![ParamSpec::new(bool_f); selector_count];
    params.push(ParamSpec::new(int_f.clone()));
    let (fid, root_body, root_params) = b.begin_function(
        interner.intern("nested_gamma"),
        &params,
        true,
        Span::synthetic(),
    )?;
    b.set_entry(fid);
    let selector = |level| root_params[if distinct { level } else { 0 }];
    let x = root_params[selector_count];
    let (_, one) = b.emit_const(
        root_body,
        ConstVal::Int(Int::from(1)),
        int_f.clone(),
        Span::synthetic(),
    )?;

    let mut branch_pairs = Vec::with_capacity(depth);
    for _ in 0..depth {
        let (f_br, _) = b.create_region(RegionKind::GammaBranch, &[])?;
        let (t_br, _) = b.create_region(RegionKind::GammaBranch, &[])?;
        branch_pairs.push((f_br, t_br));
    }
    let mut inner_out = {
        let (f_leaf, t_leaf) = branch_pairs[depth - 1];
        b.set_region_results(f_leaf, &[x])?;
        let (_, inc) = b.emit_prim(
            t_leaf,
            PrimOp::Add,
            &[x, one],
            int_f.clone(),
            Span::synthetic(),
        )?;
        b.set_region_results(t_leaf, &[inc])?;
        (f_leaf, t_leaf)
    };
    for lvl in (0..depth - 1).rev() {
        let (f_br, t_br) = branch_pairs[lvl];
        b.set_region_results(f_br, &[x])?;
        let (_, g_outs) = b.emit_gamma(
            t_br,
            selector(lvl + 1),
            &[],
            &[inner_out.0, inner_out.1],
            std::slice::from_ref(&int_f),
            Span::synthetic(),
        )?;
        b.set_region_results(t_br, &g_outs)?;
        inner_out = (f_br, t_br);
    }
    let (_, top_outs) = b.emit_gamma(
        root_body,
        selector(0),
        &[],
        &[inner_out.0, inner_out.1],
        std::slice::from_ref(&int_f),
        Span::synthetic(),
    )?;
    b.set_region_results(root_body, &top_outs)?;
    Ok(DeepChainFixture {
        module: b.finish(),
        interner,
    })
}
