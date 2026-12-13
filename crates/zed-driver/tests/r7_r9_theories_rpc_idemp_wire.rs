//! End-to-end integration, 4-way differential parity (`zed-kernel == Pre-PE JIT ==
//! Post-PE JIT == stripped AOT ELF < 1 MB`, `0` compiler symbols, `live_objects() == 0`),
//! dual-syntax (`Legacy` & `DotAssign`), and fail-closed negative-control test suite for:
//! 1. `R7-03b/theories`: real `.zed` `@theory` (`Semigroup -> Monoid -> CommMonoid`),
//!    `@model` conformance + provider-swap `CallerProofBoundary` invariance, `#chain`
//!    derivations verified in Layer-2 & Layer-3 `ProofKernel`, and post-`mix` `@decides`
//!    `#reflect` execution through `check_unit`, `compile_unit_interleaved`, and
//!    `compile_source_with_mode`;
//! 2. `R7-03b/rpc-split`: real partitioned client/server `.zed` compilation + native
//!    Cranelift JIT stubs (`RpcNativeClientJit`) executing Corpus `#30` over real OS
//!    `127.0.0.1:0` loopback TCP sockets (`LoopbackTcp`) and deterministic framed pipes
//!    (`DeterministicPipe`) with schema/capability/replay/taint boundary checks;
//! 3. `R9-02c/perceus-resources-idemp`: `PerceusResource` C-ABI & `IntrusiveDropQueue`
//!    `rc == 0` teardown via native Cranelift JIT (`ResourceNativeJit`) across normal,
//!    early-return failure-atom, and nested parent/child chains (`live_objects() == 0`,
//!    `open_resources == 0`), plus `@idempotentWrite`, `retry`/`hedge`, and `@resource`
//!    enforcement in compiled `.zed` programs.

#![forbid(unsafe_code)]

use std::error::Error;
use std::fs;
use std::path::{Path, PathBuf};
use std::sync::atomic::{AtomicU64, Ordering};
use std::sync::{Arc, Mutex, PoisonError};

use zed_check::theories::{
    E_CHAIN_INVALID_STEP, E_MODEL_MISSING_MEMBER, E_MODEL_UNPROVED_LAW, E_THEORY_IMPORT_CYCLE,
    E_THEORY_NO_LAWS,
};
use zed_check::{
    E_IDEMPOTENT_WRITE_CONTRACT, E_NON_IDEMPOTENT_HEDGE, E_NON_IDEMPOTENT_RETRY,
    E_RESOURCE_MISSING_CLOSE, E_RESOURCE_NON_IDEMPOTENT_CLOSE, check_unit,
};
use zed_codegen::ffi_call::extract_elf_rpaths;
use zed_codegen::ssa_resource::ResourceNativeJit;
use zed_codegen::ssa_rpc_split::RpcDecodeSpec;
use zed_codegen::{COMPILER_SYMBOL_DENYLIST, OptLevel};
use zed_driver::rpc_split::{
    CORPUS_30_ROUTE_ID, RpcSanitizePolicy, RpcWireSchemaDigest, build_corpus_30_split_plan,
    emit_corpus_30_split_zed, validate_corpus_30_store_schema,
};
use zed_driver::rpc_split_wire::{
    RpcTransportMode, call_single_wired_rpc, check_rpc_cut_boundary, compile_split_partitions,
    run_corpus_30_wired_transport, spawn_corpus_30_tcp_server,
};
use zed_driver::{
    BuildConfig, CompileConfig, DiagFormat, MAX_STANDALONE_AOT_BYTES, OracleConfig, build_aot,
    compile_source_with_mode, inspect_elf64, is_elf_magic, verify_differential_with_mode,
};
use zed_intern::Interner;
use zed_opt::rpc_cut::{AuthorityPin, RpcCutError, RpcEdge, RpcGraph};
use zed_resolve::{PreludeConfig, resolve_unit};
use zed_rt::{
    DEFAULT_STACK_LIMIT, FailureAtom, ManagedResource, RT_RPC_KIND_REQUEST, RT_RPC_KIND_RESPONSE,
    ResourceSpec, ResourceTracker, RtContext, RtRpcTcpClient, builtin_atom,
};
use zed_span::FileId;
use zed_stage::decides_wire::{E_DECIDES_REFLECT_FAILED, E_DECIDES_STAGE_REJECTED};
use zed_stage::{StageLimits, compile_unit_interleaved_with_mode};
use zed_syntax::{SyntaxMode, parse_module_with_mode};

type TestRes = Result<(), Box<dyn Error>>;

static ELF_SEQ: AtomicU64 = AtomicU64::new(0);

fn corpus_path(rel: &str) -> PathBuf {
    Path::new(env!("CARGO_MANIFEST_DIR"))
        .join("../../zed/corpus")
        .join(rel)
}

fn verify_4way_and_stripped_elf(
    tag: &str,
    src: &str,
    mode: SyntaxMode,
    expected: &str,
) -> Result<u64, Box<dyn Error>> {
    let rep = verify_differential_with_mode(tag, src, &OracleConfig::default(), mode)?;
    assert_eq!(rep.kernel_canonical, expected);
    assert_eq!(rep.jit_pre_pe_canonical, expected);
    assert_eq!(rep.jit_post_pe_canonical, expected);
    assert_eq!(rep.aot_canonical, expected);
    assert!(rep.max_check_executions <= 1);
    assert!(rep.aot_size_bytes < MAX_STANDALONE_AOT_BYTES);

    let unit =
        compile_source_with_mode(&format!("{tag}.zed"), src, CompileConfig::default(), mode)?;
    assert!(
        !unit.has_errors(),
        "{tag} ({mode:?}): {}",
        unit.render_diagnostics(DiagFormat::Plain)
    );
    let seq = ELF_SEQ.fetch_add(1, Ordering::Relaxed);
    let out_path = std::env::temp_dir().join(format!(
        "zed-r7r9-wire-{tag}-{mode:?}-{}-{seq}",
        std::process::id()
    ));
    let mut cfg = BuildConfig::new(out_path.clone());
    cfg.opt_level = OptLevel::Speed;
    cfg.enable_proof_opts = true;
    cfg.strip = true;
    cfg.emit_dwarf = false;
    let built = build_aot(&unit, &cfg)?;
    let bytes = fs::read(&out_path)?;
    let _ = fs::remove_file(&out_path);

    assert!(is_elf_magic(&bytes), "{tag}: invalid ELF magic");
    assert!(built.binary.size_bytes < MAX_STANDALONE_AOT_BYTES);
    let elf = inspect_elf64(&bytes)?;
    assert_eq!(elf.debug_bytes, 0, "{tag}: stripped ELF kept debug bytes");
    assert!(
        extract_elf_rpaths(&bytes)?.is_empty(),
        "{tag}: stripped ELF leaked host rpaths"
    );
    for sym in elf
        .defined
        .iter()
        .map(|s| s.name.as_str())
        .chain(elf.undefined.iter().map(String::as_str))
    {
        let low = sym.to_ascii_lowercase();
        for &banned in COMPILER_SYMBOL_DENYLIST {
            assert!(
                !low.contains(banned),
                "{tag}: leaked compiler symbol `{sym}` (`{banned}`)"
            );
        }
    }
    Ok(built.binary.size_bytes)
}

const THEORIES_END_TO_END_ZED: &str = r#"
@theory
interface Semigroup(T) {
    combine: (T, T) -> T,
    law assoc(a: T, b: T, c: T) = combine(combine(a, b), c) == combine(a, combine(b, c)),
}

@theory
interface Monoid(T) {
    import Semigroup(T),
    empty: T,
    law left_id(a: T) = combine(empty, a) == a,
    law right_id(a: T) = combine(a, empty) == a,
}

@theory
interface CommMonoid(T) {
    import Monoid(T),
    law comm(a: T, b: T) = combine(a, b) == combine(b, a),
}

@model("CommMonoid", carrier: "int")
struct IntAddModelA {
    combine: (int, int) -> int = (x, y) -> x + y,
    empty: int = 0,
}

@model("CommMonoid", carrier: "int")
struct IntAddModelB {
    combine: (int, int) -> int = (x, y) -> y + x,
    empty: int = 0,
}

law add_comm(x: int, y: int) = x + y == y + x;
law add_zero(x: int) = x + 0 == x;

law chain_add(a: int, b: int) = (a + b) + 0 == b + a proof {
    #chain(
        claims: [(a + b) + 0, a + b, b + a],
        steps: [
            #use("add_zero", a + b),
            #use("add_comm", a, b)
        ]
    )
}

@decides(theory: "CommMonoid", strategy: #poly_eq)
norm_poly(x: int) -> bool = x == x;

law poly_reflected(a: int, b: int) = (a + b) * (a + b) == a * a + 2 * a * b + b * b proof {
    #reflect("norm_poly")
}

main() -> int = 42;
"#;

#[test]
fn theories_models_chain_and_decides_wire_end_to_end_both_modes_and_4way_parity() -> TestRes {
    for mode in [SyntaxMode::Legacy, SyntaxMode::DotAssign] {
        // 1. Direct `check_unit` path.
        let mut syms = Interner::new();
        let parsed = parse_module_with_mode(FileId(0), THEORIES_END_TO_END_ZED, &mut syms, mode);
        assert!(parsed.errors.is_empty(), "{mode:?}: {:?}", parsed.errors);
        let prel = PreludeConfig::standard(&mut syms);
        let resolved = resolve_unit(&parsed.arena, &parsed.top_decls, &syms, &prel);
        assert!(
            resolved.errors.is_empty(),
            "{mode:?}: {:?}",
            resolved.errors
        );
        let typed = check_unit(
            &parsed.arena,
            &parsed.top_decls,
            &resolved,
            &mut syms,
            Some(THEORIES_END_TO_END_ZED),
        );
        assert!(!typed.has_errors(), "{mode:?}: {:?}", typed.diags);
        let th = typed
            .theories
            .as_deref()
            .ok_or("missing TheoriesWireSummary")?;
        assert_eq!(th.theories.len(), 3);
        assert_eq!(th.models.len(), 2);
        assert_eq!(th.chains.len(), 1);
        assert_eq!(th.decides_decls.len(), 1);
        assert_eq!(th.reflect_goals.len(), 1);
        // Provider-swap invariance: distinct model impl digests, identical CallerProofBoundary!
        assert_ne!(th.models[0].impl_digest, th.models[1].impl_digest);
        assert_eq!(
            th.models[0].report.caller_boundary,
            th.models[1].report.caller_boundary
        );

        // 2. Interleaved staging (`compile_unit_interleaved_with_mode`) seals `#chain` + `@decides`.
        let mut st_syms = Interner::new();
        let staged = compile_unit_interleaved_with_mode(
            FileId(0),
            THEORIES_END_TO_END_ZED,
            zed_check::IntrinsicCheckConfig::default(),
            &mut st_syms,
            StageLimits::default(),
            mode,
        )?;
        assert!(
            !staged.typed.has_errors(),
            "{mode:?}: {:?}",
            staged.typed.diags
        );
        let dec = staged
            .staging
            .decides
            .as_deref()
            .ok_or("missing DecidesWireSummary")?;
        assert_eq!(dec.registered_normalizers.len(), 1);
        assert_eq!(dec.sealed_chains.len(), 1);
        assert_eq!(dec.reflection_verdicts.len(), 1);
        assert!(dec.reflection_verdicts[0].1.sealed_theorem.is_some());

        // 3. Full `compile_source_with_mode` + 4-way `< 1 MB` stripped ELF parity.
        let sz = verify_4way_and_stripped_elf(
            "theories_decides_e2e",
            THEORIES_END_TO_END_ZED,
            mode,
            "int:42",
        )?;
        assert!(sz < MAX_STANDALONE_AOT_BYTES);
    }
    Ok(())
}

#[test]
fn theories_models_chain_and_decides_fail_closed_negative_controls() -> TestRes {
    let cases: &[(&str, &str, &str)] = &[
        (
            "zero_law_theory",
            r#"
@theory
interface NoLaws(T) {
    op: (T, T) -> T,
}
main() -> int = 0;
"#,
            E_THEORY_NO_LAWS,
        ),
        (
            "cyclic_theory_import",
            r#"
@theory
interface CycA(T) {
    import CycB(T),
    a: T,
    law la(x: T) = x == x,
}
@theory
interface CycB(T) {
    import CycA(T),
    b: T,
    law lb(x: T) = x == x,
}
main() -> int = 0;
"#,
            E_THEORY_IMPORT_CYCLE,
        ),
        (
            "invalid_model_sub_monoid",
            r#"
@theory
interface Monoid(T) {
    combine: (T, T) -> T,
    empty: T,
    law assoc(a: T, b: T, c: T) = combine(combine(a, b), c) == combine(a, combine(b, c)),
    law left_id(a: T) = combine(empty, a) == a,
}
@model("Monoid", carrier: "int")
struct BadSubMonoid {
    combine: (int, int) -> int = (x, y) -> x - y,
    empty: int = 0,
}
main() -> int = 0;
"#,
            E_MODEL_UNPROVED_LAW,
        ),
        (
            "refuted_f64_carrier_model",
            r#"
@theory
interface Semigroup(T) {
    combine: (T, T) -> T,
    law assoc(a: T, b: T, c: T) = combine(combine(a, b), c) == combine(a, combine(b, c)),
}
@model("Semigroup", carrier: "f64")
struct BadF64Model {
    combine: (f64, f64) -> f64 = (x, y) -> x + y,
}
main() -> int = 0;
"#,
            E_MODEL_UNPROVED_LAW,
        ),
        (
            "missing_model_member",
            r#"
@theory
interface Monoid(T) {
    combine: (T, T) -> T,
    empty: T,
    law assoc(a: T, b: T, c: T) = combine(combine(a, b), c) == combine(a, combine(b, c)),
}
@model("Monoid", carrier: "int")
struct MissingEmpty {
    combine: (int, int) -> int = (x, y) -> x + y,
}
main() -> int = 0;
"#,
            E_MODEL_MISSING_MEMBER,
        ),
        (
            "broken_chain_step",
            r#"
law add_comm(x: int, y: int) = x + y == y + x;
law bad_chain(a: int, b: int) = a + b == a + b + 1 proof {
    #chain(
        claims: [a + b, b + a, a + b + 1],
        steps: [
            #use("add_comm", a, b),
            #refl
        ]
    )
}
main() -> int = 0;
"#,
            E_CHAIN_INVALID_STEP,
        ),
        (
            "impure_decides_rejected",
            r#"
@theory
interface Monoid(T) {
    combine: (T, T) -> T,
    law assoc(a: T, b: T, c: T) = combine(combine(a, b), c) == combine(a, combine(b, c)),
}
@decides(theory: "Monoid", strategy: #poly_eq)
impure_norm(x: int) -> bool = {
    stdout <- "nope";
    x == x
};
main() -> int = 0;
"#,
            E_DECIDES_STAGE_REJECTED,
        ),
        (
            "refuted_reflect_goal",
            r#"
@theory
interface Monoid(T) {
    combine: (T, T) -> T,
    law assoc(a: T, b: T, c: T) = combine(combine(a, b), c) == combine(a, combine(b, c)),
}
@decides(theory: "Monoid", strategy: #poly_eq)
norm_poly(x: int) -> bool = x == x;
law false_poly(a: int, b: int) = (a + b) * (a + b) == a * a + b * b proof {
    #reflect("norm_poly")
}
main() -> int = 0;
"#,
            E_DECIDES_REFLECT_FAILED,
        ),
    ];

    for &(tag, src, expected_code) in cases {
        for mode in [SyntaxMode::Legacy, SyntaxMode::DotAssign] {
            let unit = compile_source_with_mode(
                &format!("{tag}.zed"),
                src,
                CompileConfig::default(),
                mode,
            )?;
            let rendered = unit.render_diagnostics(DiagFormat::Plain);
            assert!(
                unit.has_errors()
                    && unit
                        .diagnostics
                        .as_slice()
                        .iter()
                        .any(|d| d.code.0 == expected_code),
                "[{tag} {mode:?}] expected `{expected_code}`, got:\n{rendered}"
            );
        }
    }
    Ok(())
}

#[test]
fn rpc_split_real_tcp_and_pipe_corpus30_partitions_and_negative_controls() -> TestRes {
    let corpus_in = fs::read_to_string(corpus_path("30-client-server.in"))?;
    let corpus_out = fs::read_to_string(corpus_path("30-client-server.out"))?;
    let setup = validate_corpus_30_store_schema()?;
    let plan = build_corpus_30_split_plan(&setup.validated_schema, &setup.interner)?;

    // 1. Compile real client & server `.zed` partitions in BOTH Legacy and DotAssign.
    for mode in [SyntaxMode::Legacy, SyntaxMode::DotAssign] {
        let parts = compile_split_partitions(&plan, mode, OptLevel::Fast)?;
        assert_eq!(parts.wire_schema_digest, plan.wire_schema_digest);
        assert!(!parts.client_unit.has_errors());
        assert!(!parts.server_unit.has_errors());

        // 2. Execute Corpus #30 end-to-end over BOTH real 127.0.0.1 TCP and deterministic pipe.
        for transport in [
            RpcTransportMode::LoopbackTcp,
            RpcTransportMode::DeterministicPipe,
        ] {
            let rep = run_corpus_30_wired_transport(
                &plan,
                &parts.native_client_jit,
                &corpus_in,
                transport,
                RpcSanitizePolicy::default(),
            )?;
            assert_eq!(
                rep.output, corpus_out,
                "{mode:?}/{transport:?} output mismatch"
            );
            assert_eq!(rep.rpc_requests, 4);
            assert_eq!(rep.local_syntax_errors, 2);
            assert_eq!(rep.client_live_objects, 0, "client leaked heap objects");
            assert!(rep.server.zero_unconsumed_txns);
            assert_eq!(rep.server.store_generation, 3);
            assert_eq!(rep.server.item_stocks.get("pear"), Some(&96));
            assert_eq!(rep.server.item_stocks.get("plum"), Some(&90));
        }
    }

    // 3. 4-way `< 1 MB` stripped ELF parity on auto-split Corpus #30 in Legacy mode.
    let expected_lines: Vec<&str> = corpus_out.lines().collect();
    let expected_canon = format!(
        "tuple:(str:\"{}\",str:\"{}\",str:\"{}\",str:\"{}\",str:\"{}\",str:\"{}\")",
        expected_lines[0],
        expected_lines[1],
        expected_lines[2],
        expected_lines[3],
        expected_lines[4],
        expected_lines[5],
    );
    let split_src = emit_corpus_30_split_zed(&plan);
    verify_4way_and_stripped_elf(
        "rpc_split_wired_corpus30",
        &split_src,
        SyntaxMode::DotAssign,
        &expected_canon,
    )?;

    // 4. Negative controls over real loopback TCP:
    //    (a) schema digest mismatch -> `#contractMismatch` / transport abort
    //    (b) missing server capability -> rejected fail-closed
    //    (c) tainted/oversized `#untrusted` payload -> rejected fail-closed
    //    (d) `#secret` cut edge -> rejected at partition-plan time!
    let parts = compile_split_partitions(&plan, SyntaxMode::DotAssign, OptLevel::Fast)?;
    let strict_policy = RpcSanitizePolicy {
        max_leaf_bytes: 3, // rejects `"apple"` (`5 > 3`) as tainted/oversized!
        ..RpcSanitizePolicy::default()
    };
    let (srv_taint, _rx_taint) = spawn_corpus_30_tcp_server(plan.clone(), strict_policy, None)?;
    let mut rt = RtContext::new(DEFAULT_STACK_LIMIT);
    rt.set_rpc_client(Box::new(RtRpcTcpClient::connect(srv_taint.addr())?));
    let taint_res = call_single_wired_rpc(
        &parts.native_client_jit,
        &mut rt,
        CORPUS_30_ROUTE_ID,
        plan.wire_schema_digest,
        "get apple",
    )?;
    assert!(
        taint_res.is_err(),
        "tainted/oversized payload must be rejected at server boundary"
    );
    assert_eq!(rt.heap.live_objects(), 0);
    drop(rt.take_rpc_client());
    srv_taint.shutdown();

    let (srv_schema, _rx_schema) =
        spawn_corpus_30_tcp_server(plan.clone(), RpcSanitizePolicy::default(), Some(vec![]))?;
    let mut rt2 = RtContext::new(DEFAULT_STACK_LIMIT);
    rt2.set_rpc_client(Box::new(RtRpcTcpClient::connect(srv_schema.addr())?));
    let wrong_digest = RpcWireSchemaDigest([0xAB; 32]);
    let schema_res = call_single_wired_rpc(
        &parts.native_client_jit,
        &mut rt2,
        CORPUS_30_ROUTE_ID,
        wrong_digest,
        "get apple",
    )?;
    assert!(schema_res.is_err(), "schema mismatch must fail closed");
    assert_eq!(rt2.heap.live_objects(), 0);
    drop(rt2.take_rpc_client());
    srv_schema.shutdown();

    let mut secret_graph = RpcGraph::new();
    let c = secret_graph.add_node("client_ui", AuthorityPin::ClientOnly, false, false);
    let s = secret_graph.add_node("server_db", AuthorityPin::ServerOnly, false, true);
    secret_graph.add_edge(RpcEdge {
        src: c,
        dst: s,
        keypath: "api.secret_token".to_owned(),
        schema_tag: "SecretKey".to_owned(),
        wire_cost: 8,
        grammar_serializable: true,
        secret_payload: true,
    });
    assert!(matches!(
        check_rpc_cut_boundary(&secret_graph),
        Err(RpcCutError::SecretLeakAcrossBoundary { .. })
    ));
    Ok(())
}

struct TrackedResSpec;

struct TrackedHandle {
    id: u64,
    closed_log: Arc<Mutex<Vec<u64>>>,
}

impl ResourceSpec<TrackedHandle, (u64, Arc<Mutex<Vec<u64>>>), &'static str> for TrackedResSpec {
    const TYPE_NAME: &'static str = "WiredTrackedHandle";

    fn init((id, closed_log): (u64, Arc<Mutex<Vec<u64>>>)) -> Result<TrackedHandle, &'static str> {
        Ok(TrackedHandle { id, closed_log })
    }

    fn close(resource: TrackedHandle) {
        resource
            .closed_log
            .lock()
            .unwrap_or_else(PoisonError::into_inner)
            .push(resource.id);
    }
}

#[test]
fn perceus_resource_intrusive_drop_native_jit_and_idempotent_write_enforcement() -> TestRes {
    // 1. Native Cranelift JIT (`ResourceNativeJit`) exercising normal path,
    //    explicit idempotent double-close, early-return `#timeout` failure-atom
    //    unwind, and child->parent `IntrusiveDropQueue` teardown!
    let jit = ResourceNativeJit::compile(OptLevel::Speed)?;

    let mut ctx_ok = RtContext::new(DEFAULT_STACK_LIMIT);
    let out_ok = jit.run_early_return(&mut ctx_ok, 77, false);
    assert_eq!(out_ok.as_int(), Some(77));
    assert_eq!(ctx_ok.heap.live_objects(), 0);
    let st_ok = ctx_ok.resource_stats();
    assert!(st_ok.is_conserved(), "normal path leaked: {st_ok:?}");
    assert_eq!(st_ok.init_count, 2);
    assert_eq!(st_ok.physical_close_count, 2);
    assert_eq!(st_ok.open_resources, 0);
    assert!(st_ok.idempotent_noop_close_count >= 2);

    let mut ctx_fail = RtContext::new(DEFAULT_STACK_LIMIT);
    let out_fail = jit.run_early_return(&mut ctx_fail, 77, true);
    assert_eq!(out_fail.as_atom(), Some(builtin_atom::TIMEOUT));
    assert_eq!(ctx_fail.heap.live_objects(), 0);
    let st_fail = ctx_fail.resource_stats();
    assert!(
        st_fail.is_conserved(),
        "early-return path leaked: {st_fail:?}"
    );
    assert_eq!(st_fail.init_count, 2);
    assert_eq!(st_fail.physical_close_count, 2);
    assert_eq!(st_fail.open_resources, 0);
    assert_eq!(st_fail.on_error_count, 1);

    // 2. ManagedResource + ResourceTracker attached directly to RtHeap RC Word chain:
    //    proves child closes strictly BEFORE parent on `rc == 0` via IntrusiveDropQueue!
    let log = Arc::new(Mutex::new(Vec::<u64>::new()));
    let tracker = ResourceTracker::with_event_log();
    let parent_mr = ManagedResource::acquire_with_deps::<_, _, TrackedResSpec>(
        (10, Arc::clone(&log)),
        Vec::new(),
        Some(tracker.clone()),
    )?;
    let child_mr = ManagedResource::acquire_with_deps::<_, _, TrackedResSpec>(
        (20, Arc::clone(&log)),
        Vec::new(),
        Some(tracker.clone()),
    )?;
    let mut ctx_chain = RtContext::new(DEFAULT_STACK_LIMIT);
    ctx_chain.heap.attach_resource_tracker(tracker.clone());
    let p_owned = ctx_chain
        .heap
        .alloc_managed_resource_owned(1, &parent_mr, None)?;
    let c_owned = ctx_chain
        .heap
        .alloc_managed_resource_owned(2, &child_mr, Some(&p_owned))?;
    drop(parent_mr);
    drop(child_mr);
    // Non-closing default `on_error`: sibling holder remains usable.
    let closed_on_err = ctx_chain
        .heap
        .resource_on_error_owned(&c_owned, FailureAtom::timeout().code)?;
    assert!(!closed_on_err);
    assert!(!ctx_chain.heap.resource_is_closed_owned(&c_owned));
    // Release parent handle first (child retains it), then release child handle ->
    // IntrusiveDropQueue closes child (20) strictly BEFORE parent (10)!
    ctx_chain.heap.release(p_owned)?;
    assert_eq!(ctx_chain.resource_stats().open_resources, 2);
    ctx_chain.heap.release(c_owned)?;
    assert_eq!(ctx_chain.heap.live_objects(), 0);
    assert!(ctx_chain.resource_stats().is_conserved());
    assert!(tracker.is_conserved());
    assert_eq!(
        *log.lock().unwrap_or_else(PoisonError::into_inner),
        vec![20, 10]
    );

    // 3. Real `.zed` programs with `@resource` & `@idempotentWrite` across BOTH modes + 4-way parity.
    let valid_legacy = r#"
@resource
struct FileHandle {
    fd: int,
    closed: bool,
}

@idempotentWrite
FileHandle.close() -> FileHandle = FileHandle(fd: this.fd, closed: true);

@idempotentWrite
pure_compute(x: int) -> int = x * 2;

main() -> int = {
    local h = FileHandle(fd: 3, closed: false);
    local h2 = h.close().close();
    if h2.closed { pure_compute(21) } else { 0 }
};
"#;
    let valid_dot = r#"
@resource
struct FileHandle {
    fd: int,
    closed: bool,
}

@idempotentWrite
FileHandle.close() -> FileHandle = FileHandle(fd: this.fd, closed: true);

@idempotentWrite
pure_compute(x: int) -> int = x * 2;

main() -> int {
    h = FileHandle(fd: 3, closed: false);
    h2 = h.close().close();
    if h2.closed { pure_compute(21) } else { 0 }
}
"#;
    verify_4way_and_stripped_elf(
        "res_idemp_legacy",
        valid_legacy,
        SyntaxMode::Legacy,
        "int:42",
    )?;
    verify_4way_and_stripped_elf("res_idemp_dot", valid_dot, SyntaxMode::DotAssign, "int:42")?;

    // 4. Fail-closed negative controls for `@idempotentWrite`, `retry`, `hedge`, and `@resource`!
    let bad_idemp = r#"
@idempotentWrite
bad_writer(x: int) -> int = {
    stdout <- "append";
    x
};
main() -> int = 0;
"#;
    let bad_retry = r#"
@foreign(writesExternal: true)
log_append(x: int) -> int;
retry(op: int) -> int = op;
main() -> int = retry(log_append(1));
"#;
    let bad_hedge = r#"
@foreign(writesExternal: true)
log_append(x: int) -> int;
hedge(op: int) -> int = op;
main() -> int = hedge(log_append(1));
"#;
    let bad_resource = r#"
@resource
struct MissingCloseHandle {
    fd: int,
}
main() -> int = 0;
"#;
    for &(tag, src, expected_code) in &[
        ("bad_idemp", bad_idemp, E_IDEMPOTENT_WRITE_CONTRACT),
        ("bad_retry", bad_retry, E_NON_IDEMPOTENT_RETRY),
        ("bad_hedge", bad_hedge, E_NON_IDEMPOTENT_HEDGE),
        ("bad_resource", bad_resource, E_RESOURCE_MISSING_CLOSE),
    ] {
        for mode in [SyntaxMode::Legacy, SyntaxMode::DotAssign] {
            let unit = compile_source_with_mode(
                &format!("{tag}.zed"),
                src,
                CompileConfig::default(),
                mode,
            )?;
            assert!(
                unit.has_errors()
                    && unit
                        .diagnostics
                        .as_slice()
                        .iter()
                        .any(|d| d.code.0 == expected_code),
                "[{tag} {mode:?}] expected `{expected_code}`, got:\n{}",
                unit.render_diagnostics(DiagFormat::Plain)
            );
        }
    }
    Ok(())
}

#[test]
fn extra_branch_coverage_bool_models_monoid_decides_rpc_frame_stubs_and_resource_close() -> TestRes
{
    // 1. Record-bind `@model`, `bool` carrier exhaustive discharge, `#rewrite` chain,
    //    and `@decides` `#monoid_flatten` / `#comm_monoid_sort` normalizers.
    let src = r#"
@theory
interface BoolMonoid(T) {
    combine: (T, T) -> T,
    empty: T,
    law assoc(a: T, b: T, c: T) = combine(combine(a, b), c) == combine(a, combine(b, c)),
    law left_id(a: T) = combine(empty, a) == a,
    law right_id(a: T) = combine(a, empty) == a,
    law comm(a: T, b: T) = combine(a, b) == combine(b, a),
}

@model("BoolMonoid", carrier: "bool")
bool_or_model = {
    combine: (x: bool, y: bool) -> x || y,
    empty: false,
};

@decides(theory: "BoolMonoid", strategy: #monoid_flatten, op: "combine", identity: "empty")
norm_flat(x: int) -> bool = x == x;

@decides(theory: "BoolMonoid", strategy: #comm_monoid_sort, op: "combine", identity: "empty")
norm_ac(x: int) -> bool = x == x;

law add_zero(x: int) = x + 0 == x;
law rw_chain(a: int) = (a + 0) + 0 == a proof {
    #chain(
        claims: [(a + 0) + 0, a + 0, a],
        steps: [
            #rewrite("add_zero", dir: #ltr, at: [#lhs], bindings: { x: a }),
            #rewrite("add_zero", dir: #ltr, at: [], bindings: { x: a })
        ]
    )
}

main() -> int = 7;
"#;
    let unit = compile_source_with_mode(
        "bool_model_monoid_decides.zed",
        src,
        CompileConfig::default(),
        SyntaxMode::Legacy,
    )?;
    assert!(
        !unit.has_errors(),
        "unexpected diagnostics:\n{}",
        unit.render_diagnostics(DiagFormat::Plain)
    );
    let th = unit
        .staged
        .typed
        .theories
        .as_deref()
        .ok_or("missing theories summary")?;
    assert_eq!(th.models.len(), 1);
    assert_eq!(th.chains.len(), 1);
    let dec = unit
        .staged
        .staging
        .decides
        .as_deref()
        .ok_or("missing decides summary")?;
    assert_eq!(dec.registered_normalizers.len(), 2);
    assert_eq!(dec.sealed_chains.len(), 1);

    // 2. Native Cranelift JIT `encode_frame_owned` + `decode_frame_owned` happy path
    //    and negative controls (wrong kind, wrong digest, wrong route, replay nonce).
    let setup = validate_corpus_30_store_schema()?;
    let plan = build_corpus_30_split_plan(&setup.validated_schema, &setup.interner)?;
    let parts = compile_split_partitions(&plan, SyntaxMode::DotAssign, OptLevel::Fast)?;
    let mut ctx = RtContext::new(DEFAULT_STACK_LIMIT);
    let route = ctx.heap.alloc_rope_str_owned("api.answer")?;
    let wrong_route = ctx.heap.alloc_rope_str_owned("api.other")?;
    let digest = ctx
        .heap
        .alloc_bytes_owned(plan.wire_schema_digest.as_bytes())?;
    let wrong_digest = ctx.heap.alloc_bytes_owned(&[0x11u8; 32])?;
    let payload = ctx.heap.alloc_rope_str_owned("get apple")?;

    let frame = parts.native_client_jit.encode_frame_owned(
        &mut ctx,
        RT_RPC_KIND_REQUEST,
        5,
        &digest,
        &route,
        &payload,
    )?;
    let decoded = parts.native_client_jit.decode_frame_owned(
        &mut ctx,
        RpcDecodeSpec {
            expected_kind: RT_RPC_KIND_REQUEST,
            last_nonce: 4,
            as_utf8: true,
        },
        &digest,
        &route,
        &frame,
    )?;
    let wref = decoded.as_ref(&ctx.heap)?;
    assert_eq!(ctx.heap.inspect_rope_to_string(wref)?, "get apple");

    let bad_kind = parts.native_client_jit.decode_frame_owned(
        &mut ctx,
        RpcDecodeSpec {
            expected_kind: RT_RPC_KIND_RESPONSE,
            last_nonce: 4,
            as_utf8: true,
        },
        &digest,
        &route,
        &frame,
    )?;
    assert_eq!(bad_kind.as_atom(), Some(builtin_atom::INVALID_LIMIT));

    let bad_dig = parts.native_client_jit.decode_frame_owned(
        &mut ctx,
        RpcDecodeSpec {
            expected_kind: RT_RPC_KIND_REQUEST,
            last_nonce: 4,
            as_utf8: false,
        },
        &wrong_digest,
        &route,
        &frame,
    )?;
    assert_eq!(bad_dig.as_atom(), Some(builtin_atom::CONTRACT_MISMATCH));

    let bad_rt = parts.native_client_jit.decode_frame_owned(
        &mut ctx,
        RpcDecodeSpec {
            expected_kind: RT_RPC_KIND_REQUEST,
            last_nonce: 4,
            as_utf8: false,
        },
        &digest,
        &wrong_route,
        &frame,
    )?;
    assert_eq!(bad_rt.as_atom(), Some(builtin_atom::NOT_FOUND));

    let replay = parts.native_client_jit.decode_frame_owned(
        &mut ctx,
        RpcDecodeSpec {
            expected_kind: RT_RPC_KIND_REQUEST,
            last_nonce: 5,
            as_utf8: true,
        },
        &digest,
        &route,
        &frame,
    )?;
    assert_eq!(replay.as_atom(), Some(builtin_atom::CONTRACT_MISMATCH));

    for owned in [
        replay,
        bad_rt,
        bad_dig,
        bad_kind,
        decoded,
        frame,
        payload,
        wrong_digest,
        digest,
        wrong_route,
        route,
    ] {
        ctx.heap.release(owned)?;
    }
    assert_eq!(ctx.heap.live_objects(), 0);

    // 3. `@resource` with non-idempotent `Type.close()` fails closed with `E_RESOURCE_NON_IDEMPOTENT_CLOSE`,
    //    and `@idempotentWrite` on an expression fails closed with `E_IDEMPOTENT_WRITE_CONTRACT`.
    let bad_close_src = r#"
@resource
struct LeakyHandle {
    fd: int,
}
LeakyHandle.close() -> int = {
    stdout <- "non_idempotent_append";
    this.fd
};
main() -> int = 0;
"#;
    let bad_close = compile_source_with_mode(
        "bad_resource_close.zed",
        bad_close_src,
        CompileConfig::default(),
        SyntaxMode::Legacy,
    )?;
    assert!(
        bad_close
            .diagnostics
            .as_slice()
            .iter()
            .any(|d| d.code.0 == E_RESOURCE_NON_IDEMPOTENT_CLOSE),
        "expected {E_RESOURCE_NON_IDEMPOTENT_CLOSE}, got:\n{}",
        bad_close.render_diagnostics(DiagFormat::Plain)
    );

    let bad_expr_idemp_src = r#"
@foreign(writesExternal: true)
log_append(x: int) -> int;
main() -> int = @idempotentWrite log_append(1);
"#;
    let bad_expr_idemp = compile_source_with_mode(
        "bad_expr_idemp.zed",
        bad_expr_idemp_src,
        CompileConfig::default(),
        SyntaxMode::Legacy,
    )?;
    assert!(
        bad_expr_idemp
            .diagnostics
            .as_slice()
            .iter()
            .any(|d| d.code.0 == E_IDEMPOTENT_WRITE_CONTRACT),
        "expected {E_IDEMPOTENT_WRITE_CONTRACT}, got:\n{}",
        bad_expr_idemp.render_diagnostics(DiagFormat::Plain)
    );

    // 4. Direct `resource_close_owned` idempotency check.
    let log = Arc::new(Mutex::new(Vec::<u64>::new()));
    let mr = ManagedResource::acquire::<_, _, TrackedResSpec>((99, Arc::clone(&log)))?;
    let mut rctx = RtContext::new(DEFAULT_STACK_LIMIT);
    let owned_res = rctx.heap.alloc_managed_resource_owned(3, &mr, None)?;
    drop(mr);
    assert!(rctx.heap.resource_close_owned(&owned_res)?);
    assert!(!rctx.heap.resource_close_owned(&owned_res)?);
    assert!(rctx.heap.resource_is_closed_owned(&owned_res));
    rctx.heap.release(owned_res)?;
    assert_eq!(rctx.heap.live_objects(), 0);
    assert!(rctx.resource_stats().is_conserved());
    assert_eq!(
        *log.lock().unwrap_or_else(PoisonError::into_inner),
        vec![99]
    );
    Ok(())
}
