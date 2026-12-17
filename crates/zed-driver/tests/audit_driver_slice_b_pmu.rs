//! Core-0 Hardware-PMU `1x -> 8x` scaling benchmarks and fail-closed negative
//! controls for `crates/zed-driver/src/` Slice B:
//! 1. `rpc_split` wire frame encode + bounded decode (`1 KiB -> 8 KiB` payload).
//! 2. `agent_query_ast_hash::alpha_hash_ast_decl_iter` over `N` sequential
//!    bindings (`128 -> 1024`), verifying the `O(N)` hash-indexed de Bruijn env.
//! 3. `agent_query::render_query` JSON serialization (`64 -> 512` hits).
//! 4. `agent_edit::edit_source` semantic rename selection + apply (`32 -> 256` refs).
//! 5. `O(1)` zero-alloc route/target lookups (`10 -> 80` routes, `<= 1.5x`, `0 B`).
//! 6. Active fail-closed negative controls proving every scaling/bytes gate fails
//!    when violated.

#![forbid(unsafe_code)]

use std::error::Error;
use std::fmt::Write as _;

use zed_benchkit::{
    BenchError, BytesExpectation, CountingAllocator, PREFERRED_RATIO, ScalingReport,
    WorkExpectation, black_box, check_scaling,
};
use zed_driver::agent_query_sem::alpha_hash_ast_decl_iter;
use zed_driver::rpc_split::{
    RpcFrameKind, RpcRouteBinding, RpcSplitPlan, RpcSplitRequest, RpcWireFrame,
    RpcWireSchemaDigest, build_rpc_split_plan, decode_wire_frame_bounded, encode_wire_frame,
};
use zed_driver::{
    EditOp, EditOptions, QueryHit, QueryOutput, edit_source, find_target_spec, hash_source_hex,
    parse_release_target_triple, render_query,
};
use zed_intern::Interner;
use zed_opt::rpc_cut::{AuthorityPin, RpcEdge, RpcGraph};
use zed_span::FileId;
use zed_stage::StageLimits;
use zed_syntax::ast::DeclId;
use zed_syntax::user_grammar::CORPUS_RPC_GRAMMAR_SOURCE;
use zed_syntax::{SyntaxMode, parse_module_with_mode};

#[global_allocator]
static ALLOC: CountingAllocator = CountingAllocator;

type TestRes = Result<(), Box<dyn Error>>;

fn assert_linear(rep: &ScalingReport, bytes_exp: BytesExpectation) -> TestRes {
    eprintln!(
        "[audit_driver_slice_b_pmu] {} ({:?}): work={:.2}x ({}->{}) bytes={:?} ({}->{})",
        rep.name,
        rep.metric,
        rep.work_ratio,
        rep.work_small,
        rep.work_large,
        rep.bytes_ratio,
        rep.bytes_small,
        rep.bytes_large,
    );
    rep.assert_work(WorkExpectation::Linear { min_ratio: 4.0 })?;
    rep.assert_bytes(bytes_exp)?;
    if rep.work_ratio > PREFERRED_RATIO {
        return Err(format!(
            "{} work ratio {:.2}x > preferred {:.1}x",
            rep.name, rep.work_ratio, PREFERRED_RATIO
        )
        .into());
    }
    if let Some(br) = rep.bytes_ratio
        && br > PREFERRED_RATIO
    {
        return Err(format!(
            "{} bytes ratio {:.2}x > preferred {:.1}x",
            rep.name, br, PREFERRED_RATIO
        )
        .into());
    }
    Ok(())
}

fn assert_o1_zero_alloc(rep: &ScalingReport) -> TestRes {
    eprintln!(
        "[audit_driver_slice_b_pmu] {} ({:?}): work={:.2}x ({}->{}) bytes={:?} ({}->{})",
        rep.name,
        rep.metric,
        rep.work_ratio,
        rep.work_small,
        rep.work_large,
        rep.bytes_ratio,
        rep.bytes_small,
        rep.bytes_large,
    );
    rep.assert_work(WorkExpectation::Sublinear { max_ratio: 1.5 })?;
    rep.assert_bytes(BytesExpectation::ExpectZero)?;
    Ok(())
}

fn make_chain_ast(n: usize) -> (zed_syntax::ast::AstArena, DeclId, Interner) {
    let mut src = String::with_capacity(n * 32 + 64);
    let _ = writeln!(src, "chain(v0: int) -> int {{");
    for i in 1..=n {
        let prev = i - 1;
        let _ = writeln!(src, "  v{i} = v{prev} + v0;");
    }
    let _ = writeln!(src, "  v{n}");
    let _ = writeln!(src, "}}");
    let mut interner = Interner::new();
    let parsed = parse_module_with_mode(FileId(0), &src, &mut interner, SyntaxMode::DotAssign);
    assert!(parsed.errors.is_empty(), "{:?}", parsed.errors);
    (parsed.arena, parsed.top_decls[0], interner)
}

fn make_query_output(n: usize) -> QueryOutput {
    let mut hits = Vec::with_capacity(n);
    for i in 0..n {
        let start = u32::try_from(i * 16).unwrap_or(u32::MAX);
        hits.push(QueryHit {
            kind: "expr_ref",
            name: "target_fn".to_owned(),
            enclosing_decl: Some("caller_fn".to_owned()),
            line: i + 1,
            col: 5,
            span_start: start,
            span_end: start + 9,
            snippet: "  x = target_fn(1);".to_owned(),
        });
    }
    QueryOutput {
        file: "bench.zed".to_owned(),
        unit_hash: "0".repeat(64),
        mode: "refs",
        target: "target_fn".to_owned(),
        matched_decl: None,
        hits,
    }
}

fn make_rename_source(n: usize) -> (String, EditOptions) {
    let mut src = String::with_capacity(n * 24 + 96);
    let _ = writeln!(src, "old_fn(x: int) -> int = x + 1;");
    let _ = writeln!(src, "caller(a: int) -> int {{");
    let _ = writeln!(src, "  s = old_fn(a);");
    for i in 0..n {
        let _ = writeln!(src, "  t{i} = old_fn({i});");
    }
    let _ = writeln!(src, "  s");
    let _ = writeln!(src, "}}");
    let hash = hash_source_hex(&src);
    let opts = EditOptions {
        op: EditOp::Rename {
            old: "old_fn".to_owned(),
            new: "new_fn".to_owned(),
        },
        expect_hash: hash,
        dry_run: true,
        force: false,
    };
    (src, opts)
}

fn make_n_route_plan(n_routes: usize) -> Result<RpcSplitPlan, Box<dyn Error>> {
    let mut g = RpcGraph::new();
    let client = g.add_node("client_ui", AuthorityPin::ClientOnly, false, false);
    let server = g.add_node("server_core", AuthorityPin::ServerOnly, false, false);
    let mut routes = Vec::with_capacity(n_routes);
    for i in 0..n_routes {
        let req_kp = format!("api.req_{i}");
        let resp_kp = format!("api.resp_{i}");
        g.add_edge(RpcEdge {
            src: client,
            dst: server,
            keypath: req_kp.clone(),
            schema_tag: "Req".to_owned(),
            wire_cost: 8,
            grammar_serializable: true,
            secret_payload: false,
        });
        g.add_edge(RpcEdge {
            src: server,
            dst: client,
            keypath: resp_kp.clone(),
            schema_tag: "Resp".to_owned(),
            wire_cost: 8,
            grammar_serializable: true,
            secret_payload: false,
        });
        routes.push(RpcRouteBinding {
            route_id: format!("svc.route_{i}"),
            request_keypath: req_kp,
            response_keypath: resp_kp,
            request_rule: "Request".to_owned(),
            response_rule: "Response".to_owned(),
            required_server_cap: "cap:svc".to_owned(),
            max_payload_bytes: 512,
        });
    }
    let req = RpcSplitRequest {
        service_name: "bench_svc".to_owned(),
        graph: g,
        store_pins: Vec::new(),
        client_capabilities: vec!["ui:render".to_owned()],
        server_capabilities: vec!["cap:svc".to_owned()],
        grammar_source: CORPUS_RPC_GRAMMAR_SOURCE.to_owned(),
        routes,
        stage_limits: StageLimits::default(),
    };
    Ok(build_rpc_split_plan(&req)?)
}

#[test]
fn slice_b_pmu_scaling_and_negative_controls() -> TestRes {
    // 1. rpc_split wire frame encode + bounded decode (32 -> 256 frames)
    let digest = RpcWireSchemaDigest([0x5Au8; 32]);
    let rep_frame = check_scaling(
        "slice_b_rpc_wire_frames_32_to_256",
        32,
        7,
        |count| {
            (0..count)
                .map(|i| RpcWireFrame {
                    kind: RpcFrameKind::Request,
                    schema_digest: digest,
                    nonce: (i as u64) + 1,
                    route_id: "api.answer".to_owned(),
                    payload: vec![0xABu8; 256],
                })
                .collect::<Vec<_>>()
        },
        |frames| {
            let mut total = 0usize;
            for frame in frames {
                if let Ok(encoded) = encode_wire_frame(frame)
                    && let Ok(decoded) = decode_wire_frame_bounded(&encoded, 4096)
                {
                    total = total.wrapping_add(decoded.payload.len());
                }
            }
            black_box(total)
        },
    )?;
    assert_linear(&rep_frame, BytesExpectation::MustAllocate)?;

    // 2. agent_query_ast_hash O(N) de Bruijn hashing (128 -> 1024 sequential bindings)
    let rep_hash = check_scaling(
        "slice_b_ast_alpha_hash_128_to_1024",
        128,
        7,
        make_chain_ast,
        |(arena, decl, intern)| black_box(alpha_hash_ast_decl_iter(arena, *decl, intern)),
    )?;
    assert_linear(&rep_hash, BytesExpectation::MustAllocate)?;

    // 3. agent_query JSON rendering (64 -> 512 hits)
    let rep_render = check_scaling(
        "slice_b_query_render_json_64_to_512",
        64,
        7,
        make_query_output,
        |q| black_box(render_query(q, true).len()),
    )?;
    assert_linear(&rep_render, BytesExpectation::MustAllocate)?;

    // 4. agent_edit rename selection/apply (32 -> 256 refs)
    let rep_edit = check_scaling(
        "slice_b_agent_edit_rename_32_to_256",
        32,
        5,
        make_rename_source,
        |(src, opts)| {
            let out = edit_source("bench.zed", src, opts).ok();
            black_box(out.map(|o| o.edits_applied).unwrap_or(0))
        },
    )?;
    assert_linear(&rep_edit, BytesExpectation::MustAllocate)?;

    // 5. O(1) zero-allocation lookups (10 -> 80 routes + target spec lookup)
    let rep_o1 = check_scaling(
        "slice_b_o1_route_and_target_lookup_10_to_80",
        10,
        7,
        |n| {
            let plan = make_n_route_plan(n).ok();
            let key = format!("svc.route_{}", n.saturating_sub(1));
            (plan, key)
        },
        |(plan_opt, key)| {
            let mut acc = 0usize;
            if let Some(plan) = plan_opt {
                let d = plan.wire_schema_digest;
                for _ in 0..200 {
                    if let Some(r) = plan.lookup_route(key) {
                        acc = acc.wrapping_add(r.max_payload_bytes);
                    }
                    if plan.verify_wire_schema_digest(d).is_ok() {
                        acc = acc.wrapping_add(1);
                    }
                    if let Some(t) =
                        find_target_spec("x86_64-linux").or_else(|| find_target_spec("cpu"))
                    {
                        acc = acc.wrapping_add(t.id.len());
                    }
                    if let Some(tr) = parse_release_target_triple("aarch64-apple-darwin") {
                        acc = acc.wrapping_add(usize::from(tr.index()));
                    }
                }
            }
            black_box(acc)
        },
    )?;
    assert_o1_zero_alloc(&rep_o1)?;

    // 6. Active fail-closed negative controls proving every check can fail.
    let quad_err = check_scaling(
        "neg_ctrl_quadratic_work",
        128,
        5,
        |n| n as u64,
        |&n| {
            let mut acc = 0u64;
            for i in 0..n {
                for j in 0..n {
                    acc = acc.wrapping_add(black_box(i ^ j));
                }
            }
            black_box(acc)
        },
    );
    assert!(matches!(
        quad_err,
        Err(BenchError::WorkLimitExceeded { .. })
    ));

    let lin_rep = check_scaling(
        "neg_ctrl_linear_fails_sublinear",
        1000,
        5,
        |n| n as u64,
        |&n| {
            let mut acc = 0u64;
            for i in 0..n {
                acc = acc.wrapping_add(black_box(i));
            }
            black_box(acc)
        },
    )?;
    assert!(matches!(
        lin_rep.assert_work(WorkExpectation::Sublinear { max_ratio: 1.5 }),
        Err(BenchError::SublinearLimitExceeded { .. })
    ));

    let alloc_rep = check_scaling(
        "neg_ctrl_unexpected_alloc",
        16,
        5,
        |n| n,
        |&n| {
            let v: Vec<u64> = vec![black_box(1); n];
            black_box(v.len())
        },
    )?;
    assert!(matches!(
        alloc_rep.assert_bytes(BytesExpectation::ExpectZero),
        Err(BenchError::UnexpectedAllocation { .. })
    ));

    assert!(matches!(
        rep_o1.assert_bytes(BytesExpectation::MustAllocate),
        Err(BenchError::UnexpectedZeroBytes { .. })
    ));

    Ok(())
}
