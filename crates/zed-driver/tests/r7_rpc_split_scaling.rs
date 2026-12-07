//! Hardware-PMU `1x -> 8x` scaling benchmarks and negative controls for
//! `R7-03b/rpc-split` (`zed_driver::rpc_split`).
//!
//! Compile in `zed-build` (`--profile bench-test --all-features --no-run`) and
//! run under `ZED_BENCH_REQUIRE_PMU=1 --test-threads=1` on isolated CPUs.

#![forbid(unsafe_code)]

use std::error::Error;
use std::fmt::Write;

use zed_benchkit::{
    BenchError, BytesExpectation, CountingAllocator, PREFERRED_RATIO, ScalingReport,
    WorkExpectation, black_box, check_scaling, check_scaling_fresh,
};
use zed_check::store_schema::StoreAccessMode;
use zed_driver::rpc_split::{
    CORPUS_30_ROUTE_ID, RpcLoopbackBus, RpcRouteBinding, RpcSplitRequest, RpcStorePin,
    build_corpus_30_split_plan, build_rpc_split_plan, corpus_30_server_handler,
    open_corpus_30_price_store, validate_corpus_30_store_schema,
};
use zed_opt::rpc_cut::{AuthorityPin, RpcEdge, RpcGraph};
use zed_stage::StageLimits;

#[global_allocator]
static ALLOC: CountingAllocator = CountingAllocator;

type TestRes = Result<(), Box<dyn Error>>;

const RUNS: usize = 5;

fn assert_linear_report(report: &ScalingReport) -> TestRes {
    eprintln!(
        "{}: work={:.2}x ({} -> {}) bytes={:?} ({} -> {}) metric={:?}",
        report.name,
        report.work_ratio,
        report.work_small,
        report.work_large,
        report.bytes_ratio,
        report.bytes_small,
        report.bytes_large,
        report.metric,
    );
    report.assert_work(WorkExpectation::Linear { min_ratio: 4.0 })?;
    assert!(
        report.work_ratio <= PREFERRED_RATIO,
        "{} work_ratio {:.2}x exceeded preferred {:.1}x",
        report.name,
        report.work_ratio,
        PREFERRED_RATIO,
    );
    report.assert_bytes(BytesExpectation::MustAllocate)?;
    let br = report
        .bytes_ratio
        .ok_or("expected measurable bytes ratio")?;
    assert!(
        br <= PREFERRED_RATIO,
        "{} bytes_ratio {:.2}x exceeded preferred {:.1}x",
        report.name,
        br,
        PREFERRED_RATIO,
    );
    Ok(())
}

fn build_n_route_split_request(n: usize) -> RpcSplitRequest {
    let mut g = RpcGraph::new();
    let client_root = g.add_node("client_root", AuthorityPin::ClientOnly, false, false);
    let server_root = g.add_node("server_root", AuthorityPin::ServerOnly, false, false);
    let store_node = g.add_node("server_store", AuthorityPin::ServerOnly, false, true);

    let mut grammar = String::with_capacity(n * 110 + 64);
    grammar.push_str("type Tok = Utf8String matching grammar { alpha+ };\n");
    let mut routes = Vec::with_capacity(n);

    for i in 0..n {
        let req_kp = format!("svc.req.{i:04}");
        let resp_kp = format!("svc.resp.{i:04}");
        let req_rule = format!("Req{i:04}");
        let resp_rule = format!("Resp{i:04}");
        let _ = writeln!(
            grammar,
            r#"struct {req_rule} grammar {{ "q{i:04}" a: Tok }}"#
        );
        let _ = writeln!(
            grammar,
            r#"struct {resp_rule} grammar {{ "r{i:04}" b: Tok }}"#
        );
        g.add_edge(RpcEdge {
            src: client_root,
            dst: server_root,
            keypath: req_kp.clone(),
            schema_tag: req_rule.clone(),
            wire_cost: 8,
            grammar_serializable: true,
            secret_payload: false,
        });
        g.add_edge(RpcEdge {
            src: server_root,
            dst: client_root,
            keypath: resp_kp.clone(),
            schema_tag: resp_rule.clone(),
            wire_cost: 8,
            grammar_serializable: true,
            secret_payload: false,
        });
        routes.push(RpcRouteBinding {
            route_id: format!("route.{i:04}"),
            request_keypath: req_kp,
            response_keypath: resp_kp,
            request_rule: req_rule,
            response_rule: resp_rule,
            required_server_cap: "store:catalog".to_owned(),
            max_payload_bytes: 512,
        });
    }

    RpcSplitRequest {
        service_name: "scaled_rpc_svc".to_owned(),
        graph: g,
        store_pins: vec![RpcStorePin {
            node: store_node,
            table_name: "catalog".to_owned(),
            schema_version: 1,
            schema_fingerprint: 0x51A1_E001,
            access_mode: StoreAccessMode::ReadWrite,
            capability_name: "store:catalog".to_owned(),
        }],
        client_capabilities: vec!["port:ui".to_owned()],
        server_capabilities: vec!["store:catalog".to_owned()],
        grammar_source: grammar,
        routes,
        stage_limits: StageLimits::default(),
    }
}

#[test]
fn rpc_split_end_to_end_cut_grammar_codegen_linear_scaling() -> TestRes {
    let small = build_n_route_split_request(16);
    let large = build_n_route_split_request(128);
    let _ = build_rpc_split_plan(&small)?;
    let _ = build_rpc_split_plan(&large)?;

    let report = check_scaling(
        "rpc_split_cut_grammar_codegen",
        16,
        RUNS,
        |n| n,
        |&n| {
            let req = if n == 16 { &small } else { &large };
            black_box(build_rpc_split_plan(black_box(req)).ok())
        },
    )?;
    assert_linear_report(&report)
}

#[test]
fn rpc_loopback_wire_roundtrip_over_persist_store_linear_scaling() -> TestRes {
    let setup = validate_corpus_30_store_schema()?;
    let plan = build_corpus_30_split_plan(&setup.validated_schema, &setup.interner)?;
    let payloads: [&[u8]; 4] = [b"get apple", b"buy pear 1", b"get kiwi", b"buy plum 1"];

    let report = check_scaling_fresh(
        "rpc_loopback_wire_roundtrip_persist_store",
        32,
        RUNS,
        |n| {
            let store_pair = open_corpus_30_price_store(&[
                ("apple", 3, 10_000),
                ("pear", 5, 10_000),
                ("plum", 2, 10_000),
            ])
            .ok();
            let bus = RpcLoopbackBus::new(&plan);
            let batch: Vec<&[u8]> = (0..n).map(|i| payloads[i % payloads.len()]).collect();
            (store_pair, bus, batch)
        },
        |(store_pair, mut bus, batch)| {
            let (mut store, mut reg) = store_pair?;
            let mut total_bytes = 0usize;
            for &raw in &batch {
                if let Ok((_, wire)) = bus.call_roundtrip(
                    CORPUS_30_ROUTE_ID,
                    black_box(raw),
                    &mut store,
                    &mut reg,
                    corpus_30_server_handler,
                ) {
                    total_bytes = total_bytes.saturating_add(wire.len());
                }
            }
            Some((store, reg, bus, black_box(total_bytes)))
        },
    )?;
    assert_linear_report(&report)
}

#[test]
fn rpc_wire_schema_digest_and_route_lookup_o1_zero_alloc_scaling() -> TestRes {
    let small_plan = build_rpc_split_plan(&build_n_route_split_request(16))?;
    let large_plan = build_rpc_split_plan(&build_n_route_split_request(128))?;
    let small_keys: Vec<(String, _)> = small_plan
        .routes
        .iter()
        .map(|r| (r.route_id.clone(), r.wire_schema_digest))
        .collect();
    let large_keys: Vec<(String, _)> = large_plan
        .routes
        .iter()
        .map(|r| (r.route_id.clone(), r.wire_schema_digest))
        .collect();

    let report = check_scaling(
        "rpc_wire_schema_digest_route_lookup_o1",
        16,
        RUNS,
        |n| n,
        |&n| {
            let (plan, keys) = if n == 16 {
                (&small_plan, &small_keys)
            } else {
                (&large_plan, &large_keys)
            };
            let mut acc = 0usize;
            for i in 0..1_024usize {
                let (ref rid, digest) = keys[i % keys.len()];
                if plan
                    .verify_wire_schema_digest(black_box(plan.wire_schema_digest))
                    .is_ok()
                    && let Ok(route) =
                        plan.verify_route_digest(black_box(rid.as_str()), black_box(digest))
                {
                    acc = acc.wrapping_add(route.max_payload_bytes);
                }
            }
            black_box(acc)
        },
    )?;
    eprintln!(
        "{}: work={:.2}x ({} -> {}) bytes={} -> {} metric={:?}",
        report.name,
        report.work_ratio,
        report.work_small,
        report.work_large,
        report.bytes_small,
        report.bytes_large,
        report.metric,
    );
    report.assert_work(WorkExpectation::Sublinear { max_ratio: 1.5 })?;
    report.assert_bytes(BytesExpectation::ExpectZero)?;
    Ok(())
}

#[test]
fn negative_controls_prove_rpc_split_scaling_checks_can_fail() -> TestRes {
    let quad = check_scaling(
        "rpc_split_neg_quad",
        64,
        RUNS,
        |n| n,
        |&n| {
            let mut acc = 0u64;
            for i in 0..n {
                for j in 0..n {
                    acc = acc.wrapping_add(black_box((i.wrapping_mul(j)) as u64));
                }
            }
            black_box(acc)
        },
    );
    assert!(matches!(quad, Err(BenchError::WorkLimitExceeded { .. })));

    let alloc = check_scaling(
        "rpc_split_neg_alloc",
        64,
        RUNS,
        |n| n,
        |&n| (0..n).map(black_box).collect::<Vec<usize>>(),
    )?;
    assert!(matches!(
        alloc.assert_bytes(BytesExpectation::ExpectZero),
        Err(BenchError::UnexpectedAllocation { .. })
    ));
    Ok(())
}
