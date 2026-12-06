//! Hardware-PMU `1x -> 8x` scaling benchmarks for `R7-02b/place-solver`
//! (`crates/zed-opt/src/{placement, rpc_cut}`, `ZED_BENCH_REQUIRE_PMU=1`).
//!
//! Uses borrowed pre-built fixtures (`check_scaling`) with ZERO setup/teardown
//! noise inside measured closures and verifies:
//! 1. `O(V + E)` `plan_placement` + `verify_placement_plan` (`64 -> 512` 4-wide antichain layers),
//! 2. `O(V + E)` `solve_rpc_cut` + `verify_rpc_cut` (`64 -> 512` Corpus-#30 client/server pipelines),
//! 3. `O(1)` zero-allocation `PlacementProfile::validate` + `check_contract_handshake` (`<= 1.5x`, `ExpectZero`),
//! 4. Quadratic (`WorkLimitExceeded`) & `ExpectZero` (`UnexpectedAllocation`) negative controls.

#![forbid(unsafe_code)]

use std::error::Error;
use std::hint::black_box;

use zed_benchkit::{
    BenchError, BytesExpectation, CountingAllocator, HARD_LIMIT_RATIO, PREFERRED_RATIO,
    ScalingReport, WorkExpectation, check_scaling,
};
use zed_intern::Interner;
use zed_num::Int;
use zed_opt::placement::{
    PlacementConfig, PlacementProfile, PlacementTargetKind, plan_placement, verify_placement_plan,
};
use zed_opt::rpc_cut::{
    AuthorityPin, RpcEdge, RpcGraph, check_contract_handshake, solve_rpc_cut, verify_rpc_cut,
};
use zed_span::Span;
use zed_zir::{
    ConstVal, CostHint, DdgEdgeRank, EdgeFact, ModuleBuilder, ParamSpec, RegionKind, ValueDdgRank,
    VersionRank, ZirModule, ZirType,
};

#[global_allocator]
static ALLOC: CountingAllocator = CountingAllocator;

type BenchRes = Result<(), Box<dyn Error>>;

struct PlacementFixture {
    module: ZirModule,
    config: PlacementConfig,
}

fn build_placement_fixture(n_layers: usize) -> PlacementFixture {
    let mut interner = Interner::new();
    let mut b = ModuleBuilder::new();
    let Ok((reg, params)) = b.create_region(
        RegionKind::Function,
        &[ParamSpec {
            fact: EdgeFact::typed(ZirType::Int).with_cost(CostHint::Constant(50)),
            name: None,
        }],
    ) else {
        return PlacementFixture {
            module: ZirModule::new(),
            config: PlacementConfig::new(PlacementProfile::multicore_cpu(4)),
        };
    };
    let mut prev_layer = [params[0]; 4];
    let mut ranks = Vec::with_capacity(n_layers * 4 + 1);
    ranks.push(ValueDdgRank::new(
        params[0],
        None,
        DdgEdgeRank::Tier1Static,
        VersionRank::new(0, 0),
    ));
    for layer in 0..n_layers {
        let mut next_layer = [params[0]; 4];
        for lane in 0..4usize {
            let work = if lane == 0 { 800 } else { 120 };
            let fact = EdgeFact::typed(ZirType::Int).with_cost(CostHint::Bounded {
                work,
                alloc_bytes: 2_048,
            });
            if let Ok((_, v)) = b.emit_const(
                reg,
                ConstVal::Int(Int::from((layer * 4 + lane) as i64)),
                fact,
                Span::synthetic(),
            ) {
                next_layer[lane] = v;
                ranks.push(ValueDdgRank::new(
                    v,
                    Some(prev_layer[lane]),
                    DdgEdgeRank::Tier1Static,
                    VersionRank::new(0, (layer as u64) + 1),
                ));
            }
        }
        prev_layer = next_layer;
    }
    let _ = b.set_region_results(reg, &[prev_layer[0]]);
    if let Ok(fid) = b.add_function(interner.intern("bench_place"), reg, true, Span::synthetic()) {
        b.set_entry(fid);
    }
    let mut module = b.finish();
    module.ddg_ranks = ranks;
    let config = PlacementConfig::new(PlacementProfile::hybrid_cpu_gpu(
        4,
        PlacementTargetKind::GpuCuda,
    ));
    PlacementFixture { module, config }
}

fn build_rpc_fixture(n_endpoints: usize) -> RpcGraph {
    let mut g = RpcGraph::new();
    g.nodes.reserve(n_endpoints * 6);
    g.edges.reserve(n_endpoints * 5);
    for i in 0..n_endpoints {
        let c_in = g.add_node("stdin", AuthorityPin::ClientOnly, false, true);
        let parse = g.add_node("parse", AuthorityPin::Flexible, false, false);
        let ans = g.add_node("answer", AuthorityPin::Flexible, false, false);
        let tbl = g.add_node("prices", AuthorityPin::ServerOnly, false, false);
        let ser = g.add_node("ser", AuthorityPin::Flexible, false, false);
        let c_out = g.add_node("stdout", AuthorityPin::ClientOnly, false, true);
        let req_kp = format!("ep{i}.req");
        let resp_kp = format!("ep{i}.resp");
        g.add_edge(RpcEdge {
            src: c_in,
            dst: parse,
            keypath: "in".to_owned(),
            schema_tag: "str".to_owned(),
            wire_cost: 64,
            grammar_serializable: true,
            secret_payload: false,
        });
        g.add_edge(RpcEdge {
            src: parse,
            dst: ans,
            keypath: req_kp,
            schema_tag: "Req".to_owned(),
            wire_cost: 16,
            grammar_serializable: true,
            secret_payload: false,
        });
        g.add_edge(RpcEdge {
            src: tbl,
            dst: ans,
            keypath: "tbl".to_owned(),
            schema_tag: "Map".to_owned(),
            wire_cost: 512,
            grammar_serializable: true,
            secret_payload: false,
        });
        g.add_edge(RpcEdge {
            src: ans,
            dst: ser,
            keypath: resp_kp,
            schema_tag: "Resp".to_owned(),
            wire_cost: 16,
            grammar_serializable: true,
            secret_payload: false,
        });
        g.add_edge(RpcEdge {
            src: ser,
            dst: c_out,
            keypath: "out".to_owned(),
            schema_tag: "str".to_owned(),
            wire_cost: 64,
            grammar_serializable: true,
            secret_payload: false,
        });
    }
    g
}

fn assert_linear(report: &ScalingReport, bytes: BytesExpectation) -> Result<(), BenchError> {
    println!(
        "[scaling] {}: {:?} n={}..{} work={}->{} ({:.2}x) bytes={}->{} ({:?})",
        report.name,
        report.metric,
        report.small_n,
        report.large_n,
        report.work_small,
        report.work_large,
        report.work_ratio,
        report.bytes_small,
        report.bytes_large,
        report.bytes_ratio
    );
    report.assert_work(WorkExpectation::Linear { min_ratio: 5.0 })?;
    report.assert_bytes(bytes)?;
    assert!(
        report.work_ratio < HARD_LIMIT_RATIO && !report.above_preferred,
        "{} work {:.2}x exceeded preferred {:.1}x ({:?})",
        report.name,
        report.work_ratio,
        PREFERRED_RATIO,
        report.metric
    );
    if let Some(br) = report.bytes_ratio {
        assert!(
            br <= PREFERRED_RATIO,
            "{} bytes {:.2}x exceeded preferred {:.1}x",
            report.name,
            br,
            PREFERRED_RATIO
        );
    }
    Ok(())
}

fn assert_constant(report: &ScalingReport) -> Result<(), BenchError> {
    println!(
        "[scaling] {}: {:?} n={}..{} work={}->{} ({:.2}x) bytes={}->{} ({:?})",
        report.name,
        report.metric,
        report.small_n,
        report.large_n,
        report.work_small,
        report.work_large,
        report.work_ratio,
        report.bytes_small,
        report.bytes_large,
        report.bytes_ratio
    );
    report.assert_work(WorkExpectation::Sublinear { max_ratio: 1.5 })?;
    report.assert_bytes(BytesExpectation::ExpectZero)?;
    Ok(())
}

#[test]
fn r7_place_solver_pmu_scaling_and_negative_controls() -> BenchRes {
    // 1. O(V + E) antichain placement + verification (64 -> 512 layers = 257 -> 2,049 values).
    let probe_place = build_placement_fixture(8);
    let probe_plan = plan_placement(&probe_place.module, None, &probe_place.config)?;
    verify_placement_plan(&probe_place.module, &probe_plan, &probe_place.config)?;
    let r_place = check_scaling(
        "place_antichain_heft_gpu_64_to_512",
        64,
        8,
        build_placement_fixture,
        |fix| {
            let plan = plan_placement(&fix.module, None, &fix.config);
            assert!(plan.is_ok());
            if let Ok(ref p) = plan {
                assert!(verify_placement_plan(&fix.module, p, &fix.config).is_ok());
            }
            black_box(plan)
        },
    )?;
    assert_linear(&r_place, BytesExpectation::MustAllocate)?;

    // 2. O(V + E) iterative Dinic auto-RPC keypath cut + verification (64 -> 512 endpoints).
    let probe_rpc = build_rpc_fixture(8);
    let probe_cut = solve_rpc_cut(&probe_rpc)?;
    verify_rpc_cut(&probe_rpc, &probe_cut)?;
    let r_rpc = check_scaling(
        "rpc_keypath_min_cut_64_to_512",
        64,
        8,
        build_rpc_fixture,
        |graph| {
            let plan = solve_rpc_cut(graph);
            assert!(plan.is_ok());
            if let Ok(ref p) = plan {
                assert!(verify_rpc_cut(graph, p).is_ok());
            }
            black_box(plan)
        },
    )?;
    assert_linear(&r_rpc, BytesExpectation::MustAllocate)?;

    // 3. O(1) zero-allocation profile validation + contract handshake check.
    let r_o1 = check_scaling(
        "place_profile_and_handshake_o1_zero_alloc",
        1_024,
        8,
        |n| {
            let d = [(n & 0xFF) as u8; 32];
            (
                PlacementProfile::hybrid_cpu_gpu(4, PlacementTargetKind::GpuCuda),
                d,
            )
        },
        |(prof, digest)| {
            let mut ok_cnt = 0u64;
            for _ in 0..256 {
                if prof.validate().is_ok() && check_contract_handshake(*digest, *digest).is_ok() {
                    ok_cnt += 1;
                }
            }
            black_box(ok_cnt)
        },
    )?;
    assert_constant(&r_o1)?;

    // 4. Negative controls: quadratic & unexpected allocation.
    let neg_quad = check_scaling(
        "neg_ctrl_quadratic_place_solver",
        64,
        8,
        |n| n,
        |&n| {
            let mut acc = 0u64;
            for i in 0..n {
                for j in 0..n {
                    acc = acc.wrapping_add(((i ^ j) & 15) as u64);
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
        "neg_ctrl_alloc_under_expect_zero_place_solver",
        64,
        8,
        |n| n,
        |&n| {
            let v: Vec<u64> = (0..n as u64).collect();
            black_box(v)
        },
    )?;
    assert!(matches!(
        neg_alloc.assert_bytes(BytesExpectation::ExpectZero),
        Err(BenchError::UnexpectedAllocation { .. })
    ));
    Ok(())
}
