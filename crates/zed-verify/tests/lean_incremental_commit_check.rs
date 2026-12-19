//! Lean 4 (`--trust=0`) machine-check + executable `zed-verify` parity +
//! fail-closed negative controls + Core-0 PMU scaling test for Wave 4 Bug #2/#5/#8
//! incremental law-replay commit & keypath/remap metadata pruning soundness
//! (`verify/lean/ZedVerify/IncrementalCommitSoundness.lean`).

#![forbid(unsafe_code)]

use std::error::Error;
use std::fs;
use std::path::{Path, PathBuf};
use std::process::Command;

use zed_benchkit::{
    BenchError, BytesExpectation, CountingAllocator, HARD_LIMIT_RATIO, WorkExpectation, black_box,
    check_scaling,
};
use zed_hash::FxHashSet;
use zed_intern::Interner;
use zed_num::Int;
use zed_span::Span;
use zed_verify::{
    AlgebraLawId, Grade, LawReplayContext, LawReplayError, RewriteStep, StepJustification,
    VerifyCert, replay_law_cert, replay_law_trace,
};
use zed_zir::{
    ConstVal, EdgeFact, EmptyLevelPolicy, KeyPath, KeyStep, LineageTransform, ModuleBuilder,
    NodeId, NodeRemapInfo, OriginDescriptor, ParamSpec, PrimOp, RegionKind, RemapMoveKind, ValueId,
    ValueKeyPath, ZIR_INJECTIVITY_CATALOG_VERSION, ZirCatalogEntry, ZirEdgeInvertibility,
    ZirInjectivityCert, ZirModule, ZirRemapOp, ZirType, ZirWitnessDetail, alpha_hash_cert,
    alpha_hash_module, collect_metadata_value_deps, validate_module,
};

#[global_allocator]
static ALLOC: CountingAllocator = CountingAllocator;

type TestRes = Result<(), Box<dyn Error>>;
const RUNS: usize = 5;

fn sp() -> Span {
    Span::synthetic()
}
fn f_int() -> EdgeFact {
    EdgeFact::typed(ZirType::Int)
}
fn f_map() -> EdgeFact {
    EdgeFact::typed(ZirType::Map(Box::new(ZirType::Int), Box::new(ZirType::Int)))
}

fn workspace_root() -> PathBuf {
    PathBuf::from(env!("CARGO_MANIFEST_DIR"))
        .parent()
        .and_then(Path::parent)
        .map(PathBuf::from)
        .unwrap_or_else(|| PathBuf::from("."))
}

fn strip_lean_comments(src: &str) -> String {
    let mut out = String::with_capacity(src.len());
    let b = src.as_bytes();
    let (mut i, mut depth) = (0usize, 0usize);
    while i < b.len() {
        if depth == 0 && i + 1 < b.len() && b[i] == b'-' && b[i + 1] == b'-' {
            while i < b.len() && b[i] != b'\n' {
                i += 1;
            }
            continue;
        }
        if i + 1 < b.len() && b[i] == b'/' && b[i + 1] == b'-' {
            depth += 1;
            i += 2;
            continue;
        }
        if depth > 0 && i + 1 < b.len() && b[i] == b'-' && b[i + 1] == b'/' {
            depth -= 1;
            i += 2;
            continue;
        }
        if depth == 0 {
            out.push(b[i] as char);
        }
        i += 1;
    }
    out
}

fn locate_lean_binary() -> Option<PathBuf> {
    if Command::new("lean").arg("--version").output().is_ok() {
        return Some(PathBuf::from("lean"));
    }
    std::env::var("HOME")
        .ok()
        .map(|h| PathBuf::from(h).join(".elan/bin/lean"))
        .filter(|p| p.is_file())
}

#[test]
fn lean_incremental_commit_proofs_pass_trust_zero_and_zero_bypass() -> TestRes {
    let lean_file = workspace_root().join("verify/lean/ZedVerify/IncrementalCommitSoundness.lean");
    let src = fs::read_to_string(&lean_file)?;
    let stripped = strip_lean_comments(&src);

    for tok in stripped.split(|c: char| !(c.is_ascii_alphanumeric() || c == '_')) {
        assert!(
            !matches!(
                tok,
                "sorry"
                    | "admit"
                    | "axiom"
                    | "unsafe"
                    | "implemented_by"
                    | "extern"
                    | "partial"
                    | "opaque"
                    | "native_decide"
            ),
            "forbidden Lean bypass token `{tok}` found in {}",
            lean_file.display()
        );
    }

    let theorem_count = stripped
        .lines()
        .filter(|l| {
            let t = l.trim_start();
            t.starts_with("theorem ") || t.starts_with("private theorem ")
        })
        .count();
    let axiom_guard_count = stripped
        .lines()
        .filter(|l| l.trim_start().starts_with("#print axioms "))
        .count();
    let guard_msgs_count = stripped
        .lines()
        .filter(|l| l.trim_start().starts_with("#guard_msgs"))
        .count();
    assert!(
        theorem_count >= 25
            && theorem_count == axiom_guard_count
            && axiom_guard_count == guard_msgs_count,
        "theorems={theorem_count} axioms={axiom_guard_count} guards={guard_msgs_count}"
    );

    if let Some(lean_bin) = locate_lean_binary() {
        let status = Command::new(&lean_bin)
            .args(["--trust=0", "-DwarningAsError=true"])
            .arg(&lean_file)
            .status()?;
        assert!(status.success(), "lean --trust=0 failed on {lean_file:?}");
    }
    Ok(())
}

struct Bug5Modules {
    m0: ZirModule,
    m1: ZirModule,
    m2: ZirModule,
    n0: NodeId,
    n1: NodeId,
}

fn build_bug5_two_step_modules(it: &mut Interner) -> Result<Bug5Modules, Box<dyn Error>> {
    let fname = it.intern("bug5_keypath_drop");
    let fld = it.intern("src_key");

    let mut b0 = ModuleBuilder::new();
    let (f0, r0, p0) = b0.begin_function(fname, &[ParamSpec::new(f_int())], true, sp())?;
    b0.set_entry(f0);
    let (n0, v0) = b0.emit_prim(r0, PrimOp::Add, &[p0[0], p0[0]], f_int(), sp())?;
    let (n1, v1) = b0.emit_prim(r0, PrimOp::Add, &[v0, p0[0]], f_int(), sp())?;
    let (_, c_ret) = b0.emit_const(r0, ConstVal::Int(Int::from(42)), f_int(), sp())?;
    b0.set_region_results(r0, &[c_ret])?;
    let mut m0 = b0.finish();
    m0.keypaths.push(ValueKeyPath {
        value: v1,
        source: Some(v0),
        transform: LineageTransform::Preserve,
        keypath: KeyPath::from_steps(vec![KeyStep::Field(fld)]),
        origin: OriginDescriptor::new(None, sp()),
    });

    let mut b1 = ModuleBuilder::new();
    let (f1, r1, p1) = b1.begin_function(fname, &[ParamSpec::new(f_int())], true, sp())?;
    b1.set_entry(f1);
    let _ = b1.emit_prim(r1, PrimOp::Add, &[p1[0], p1[0]], f_int(), sp())?;
    let (_, c_ret1) = b1.emit_const(r1, ConstVal::Int(Int::from(42)), f_int(), sp())?;
    b1.set_region_results(r1, &[c_ret1])?;
    let m1 = b1.finish();

    let mut b2 = ModuleBuilder::new();
    let (f2, r2, _) = b2.begin_function(fname, &[ParamSpec::new(f_int())], true, sp())?;
    b2.set_entry(f2);
    let (_, c_ret2) = b2.emit_const(r2, ConstVal::Int(Int::from(42)), f_int(), sp())?;
    b2.set_region_results(r2, &[c_ret2])?;
    Ok(Bug5Modules {
        m0,
        m1,
        m2: b2.finish(),
        n0,
        n1,
    })
}

#[test]
fn parity_bug5_drop_keypath_before_dead_pruning_multi_step() -> TestRes {
    let mut it = Interner::new();
    let Bug5Modules { m0, m1, m2, n0, n1 } = build_bug5_two_step_modules(&mut it)?;
    validate_module(&m0)?;
    validate_module(&m1)?;
    validate_module(&m2)?;
    let (h0, h1, h2) = (
        alpha_hash_module(&m0, &it)?,
        alpha_hash_module(&m1, &it)?,
        alpha_hash_module(&m2, &it)?,
    );

    let step0 = RewriteStep {
        before: h0,
        after: h1,
        matched: vec![n1.0],
        justification: StepJustification::law_with_sides(AlgebraLawId::DeadPruning, Vec::new()),
    };
    let step1 = RewriteStep {
        before: h1,
        after: h2,
        matched: vec![n0.0],
        justification: StepJustification::law_with_sides(AlgebraLawId::DeadPruning, Vec::new()),
    };
    let cert = VerifyCert {
        initial: h0,
        final_addr: h2,
        steps: vec![step0, step1],
    };
    let ctx = LawReplayContext::default();

    assert_eq!(replay_law_cert(&m0, &m2, &cert, &it, &ctx)?, Grade::Proved);
    assert_eq!(
        replay_law_trace(&m0, &[&m1, &m2], &cert, &it, &ctx)?,
        Grade::Proved
    );
    assert!(m1.keypaths.is_empty() && m2.keypaths.is_empty());

    // Negative control: pruning n0 before dropping n1's KeyPath must fail closed.
    let bad_cert = VerifyCert {
        initial: h0,
        final_addr: h2,
        steps: vec![RewriteStep {
            before: h0,
            after: h2,
            matched: vec![n0.0],
            justification: StepJustification::law_with_sides(AlgebraLawId::DeadPruning, Vec::new()),
        }],
    };
    assert!(matches!(
        replay_law_cert(&m0, &m2, &bad_cert, &it, &ctx),
        Err(LawReplayError::SideConditionFailed {
            step: 0,
            law: AlgebraLawId::DeadPruning,
            ..
        })
    ));
    Ok(())
}

#[test]
fn parity_bug1_bug2_metadata_protection_and_remap_pruning() -> TestRes {
    let mut it = Interner::new();
    let mut b = ModuleBuilder::new();
    let (fid, root, ps) = b.begin_function(
        it.intern("bug12_meta_protect"),
        &[ParamSpec::new(f_map()), ParamSpec::new(f_int())],
        true,
        sp(),
    )?;
    b.set_entry(fid);
    let (lbody, lps) = b.create_region(RegionKind::Lambda, &[ParamSpec::new(f_int())])?;
    b.set_region_results(lbody, &[lps[0]])?;
    let fn_ty = EdgeFact::typed(ZirType::Function {
        params: vec![ZirType::Int],
        results: vec![ZirType::Int],
    });
    let (_, id_lam) = b.emit_lambda(root, lbody, 1, 1, &[], fn_ty, sp())?;
    let (rn, rv) = b.emit_prim(root, PrimOp::Reindex, &[ps[0], id_lam], f_map(), sp())?;
    let (_, dyn_k) = b.emit_const(root, ConstVal::Int(Int::from(7)), f_int(), sp())?;
    b.set_region_results(root, &[rv])?;
    let mut before = b.finish();

    let mut id_cert = ZirInjectivityCert {
        catalog_version: ZIR_INJECTIVITY_CATALOG_VERSION,
        entry: ZirCatalogEntry::Identity,
        invertibility: ZirEdgeInvertibility::Bijective,
        requires_collision_atom: false,
        digest: zed_hash::Digest::ZERO,
        detail: ZirWitnessDetail::Identity,
        sub_witnesses: Vec::new(),
    };
    id_cert.digest = alpha_hash_cert(&id_cert, &it);
    before.remaps.push(NodeRemapInfo {
        node: rn,
        op: ZirRemapOp::Reindex {
            move_kind: RemapMoveKind::Repack,
            has_val_fn: false,
        },
        cert: Some(id_cert),
        lineage: LineageTransform::Preserve,
        empty_level_policy: EmptyLevelPolicy::PreserveEmpty,
        may_collide: false,
    });
    before.keypaths.push(ValueKeyPath {
        value: rv,
        source: Some(ps[0]),
        transform: LineageTransform::Preserve,
        keypath: KeyPath::from_steps(vec![KeyStep::DynamicKey(dyn_k)]),
        origin: OriginDescriptor::new(None, sp()),
    });

    let mut deps: FxHashSet<ValueId> = FxHashSet::default();
    collect_metadata_value_deps(&before, &mut deps);
    assert!(deps.contains(&ps[0]) && deps.contains(&dyn_k));

    // Negative controls: orphan RemapInfo and orphan KeyPath fail `validate_module`.
    let mut bad_remap = before.clone();
    bad_remap.remaps.push(NodeRemapInfo {
        node: NodeId(9999),
        op: ZirRemapOp::Inverse,
        cert: None,
        lineage: LineageTransform::Preserve,
        empty_level_policy: EmptyLevelPolicy::PreserveEmpty,
        may_collide: false,
    });
    assert!(validate_module(&bad_remap).is_err());

    let mut bad_kp = before.clone();
    bad_kp.keypaths.push(ValueKeyPath {
        value: ValueId(9999),
        source: Some(ps[0]),
        transform: LineageTransform::Preserve,
        keypath: KeyPath::from_steps(Vec::new()),
        origin: OriginDescriptor::new(None, sp()),
    });
    assert!(validate_module(&bad_kp).is_err());
    Ok(())
}

struct MultiStepFixture {
    before: ZirModule,
    after: ZirModule,
    cert: VerifyCert,
    interner: Interner,
    ctx: LawReplayContext,
}

fn build_monotonic_keypath_chain_fixture(n: usize) -> Result<MultiStepFixture, Box<dyn Error>> {
    let mut it = Interner::new();
    let fname = it.intern("mono_kp_chain");
    let fld = it.intern("elem");

    let mut b0 = ModuleBuilder::new();
    let (f0, r0, p0) = b0.begin_function(fname, &[ParamSpec::new(f_int())], true, sp())?;
    b0.set_entry(f0);
    let mut dead_nids = Vec::with_capacity(n);
    let mut dead_vals = Vec::with_capacity(n);
    for i in 0..n {
        let val = Int::from(i64::try_from(i + 1).unwrap_or(1));
        let (cn, cv) = b0.emit_const(r0, ConstVal::Int(val), f_int(), sp())?;
        dead_nids.push(cn);
        dead_vals.push(cv);
    }
    let (_, ret_v) = b0.emit_prim(r0, PrimOp::Add, &[p0[0], p0[0]], f_int(), sp())?;
    b0.set_region_results(r0, &[ret_v])?;
    let mut before = b0.finish();
    if let Some(&first_v) = dead_vals.first() {
        before.keypaths.push(ValueKeyPath {
            value: first_v,
            source: Some(p0[0]),
            transform: LineageTransform::Preserve,
            keypath: KeyPath::from_steps(vec![KeyStep::Field(fld)]),
            origin: OriginDescriptor::new(None, sp()),
        });
    }

    let mut ba = ModuleBuilder::new();
    let (fa, ra, pa) = ba.begin_function(fname, &[ParamSpec::new(f_int())], true, sp())?;
    ba.set_entry(fa);
    let (_, ret_a) = ba.emit_prim(ra, PrimOp::Add, &[pa[0], pa[0]], f_int(), sp())?;
    ba.set_region_results(ra, &[ret_a])?;
    let after = ba.finish();

    let (h_before, h_after) = (
        alpha_hash_module(&before, &it)?,
        alpha_hash_module(&after, &it)?,
    );
    let step = RewriteStep {
        before: h_before,
        after: h_after,
        matched: dead_nids.iter().map(|nid| nid.0).collect(),
        justification: StepJustification::law_with_sides(AlgebraLawId::DeadPruning, Vec::new()),
    };
    Ok(MultiStepFixture {
        before,
        after,
        cert: VerifyCert {
            initial: h_before,
            final_addr: h_after,
            steps: vec![step],
        },
        interner: it,
        ctx: LawReplayContext::default(),
    })
}

#[test]
fn parity_monotonic_incremental_vs_full_replay_equivalence() -> TestRes {
    let fx = build_monotonic_keypath_chain_fixture(12)?;
    assert_eq!(
        replay_law_cert(&fx.before, &fx.after, &fx.cert, &fx.interner, &fx.ctx)?,
        Grade::Proved
    );
    assert_eq!(
        replay_law_trace(&fx.before, &[&fx.after], &fx.cert, &fx.interner, &fx.ctx)?,
        Grade::Proved
    );
    assert!(fx.after.nodes.len() < fx.before.nodes.len());
    assert!(fx.after.keypaths.is_empty());

    let mut bad_cert = fx.cert.clone();
    bad_cert.final_addr = zed_hash::Digest::ZERO;
    bad_cert.steps[0].after = zed_hash::Digest::ZERO;
    assert!(matches!(
        replay_law_cert(&fx.before, &fx.after, &bad_cert, &fx.interner, &fx.ctx),
        Err(LawReplayError::AfterHashMismatch { .. })
    ));
    Ok(())
}

#[test]
fn pmu_incremental_commit_keypath_pruning_linear_scaling() -> TestRes {
    let rep = check_scaling(
        "inc_commit_keypath_prune_16_to_128",
        16,
        RUNS,
        |n| build_monotonic_keypath_chain_fixture(n).ok(),
        |slot| {
            let Some(fx) = slot.as_ref() else {
                return 0usize;
            };
            let ok =
                replay_law_cert(&fx.before, &fx.after, &fx.cert, &fx.interner, &fx.ctx).is_ok();
            black_box(usize::from(ok))
        },
    )?;
    eprintln!(
        "[lean_inc_commit_pmu] {:?} work={:.2}x bytes={:?}",
        rep.metric, rep.work_ratio, rep.bytes_ratio
    );
    rep.assert_work(WorkExpectation::Linear { min_ratio: 3.0 })?;
    rep.assert_bytes(BytesExpectation::MustAllocate)?;
    assert!(
        rep.work_ratio.is_finite() && rep.work_ratio < HARD_LIMIT_RATIO,
        "work ratio {:.2}x >= {HARD_LIMIT_RATIO:.2}x",
        rep.work_ratio
    );
    Ok(())
}

#[test]
fn pmu_incremental_commit_negative_controls_fail_closed() -> TestRes {
    let quad = check_scaling(
        "inc_commit_neg_quadratic",
        64,
        RUNS,
        |n| n,
        |&n| {
            let mut state = 0x9e37_79b9_7f4a_7c15u64;
            for i in 0..n {
                for j in 0..n {
                    state = state
                        .wrapping_mul(6_364_136_223_846_793_005)
                        .wrapping_add((i ^ j) as u64 | 1);
                }
            }
            black_box(state)
        },
    );
    assert!(matches!(quad, Err(BenchError::WorkLimitExceeded { .. })));

    let alloc_neg = check_scaling(
        "inc_commit_neg_unexpected_alloc",
        64,
        RUNS,
        |n| n,
        |&n| black_box(vec![0u64; n].len()),
    )?;
    assert!(matches!(
        alloc_neg.assert_bytes(BytesExpectation::ExpectZero),
        Err(BenchError::UnexpectedAllocation { .. })
    ));
    Ok(())
}
