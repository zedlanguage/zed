//! Zero-trust Lean 4 (`--trust=0`) gate, real `zed-zir` conformance vectors,
//! and hardware-PMU `1x -> 8x` scaling checks for
//! `verify/lean/ZedVerify/RemapClonePreserve.lean` (Bug #11):
//! (1) every cloned remap primitive (`Reindex`, `Group`, `Discard`, `MapInverse`,
//!     `MapImage`, `Classes`) retains a unique matching `NodeRemapInfo` entry
//!     with preserved bijective/injective/lineage/collision metadata;
//! (2) `validate_module` is preserved under deep region cloning and dead-lambda
//!     tree-shaking compaction;
//! (3) negative counterexamples proving omitting `copy_node_remap_info` breaks
//!     `validate_module` or silently drops remap metadata.

#![forbid(unsafe_code)]

use std::error::Error;
use std::path::{Path, PathBuf};
use std::process::Command;

use zed_benchkit::{
    BenchError, BytesExpectation, CountingAllocator, HARD_LIMIT_RATIO, PREFERRED_RATIO,
    ScalingReport, WorkExpectation, black_box, check_scaling,
};
use zed_ds::Id;
use zed_hash::{Digest, Domain, Hasher};
use zed_intern::Interner;
use zed_num::Int;
use zed_span::Span;
use zed_zir::{
    ConstVal, EdgeFact, EmptyLevelPolicy, IdSpan, LineageTransform, ModuleBuilder, Node, NodeId,
    NodeRemapInfo, ParamSpec, PrimOp, RegionId, RemapMoveKind, TreeShakeRoots, ValueDef, ValueId,
    ValueOrigin, ZIR_INJECTIVITY_CATALOG_VERSION, ZirCatalogEntry, ZirClassesMode,
    ZirEdgeInvertibility, ZirError, ZirInjectivityCert, ZirModule, ZirRemapOp, ZirType,
    ZirWitnessDetail, tree_shake_module, validate_module,
};

#[global_allocator]
static ALLOC: CountingAllocator = CountingAllocator;

type BenchRes = Result<(), Box<dyn Error>>;
type SixRemaps = (ZirModule, RegionId, Vec<(NodeId, Vec<ValueId>)>);
const RUNS: usize = 5;

fn lean_proof_path() -> PathBuf {
    Path::new(env!("CARGO_MANIFEST_DIR"))
        .join("../../verify/lean/ZedVerify/RemapClonePreserve.lean")
}

fn find_lean_binary() -> Option<PathBuf> {
    if Command::new("lean").arg("--version").output().is_ok() {
        return Some(PathBuf::from("lean"));
    }
    let elan = std::env::var_os("ELAN_HOME").map(|e| PathBuf::from(e).join("bin/lean"));
    let home = std::env::var_os("HOME").map(PathBuf::from);
    [
        Some(PathBuf::from("/working_dir/.elan/bin/lean")),
        elan,
        home.as_ref().map(|h| h.join(".elan/bin/lean")),
        home.as_ref().map(|h| h.join(".local/lean436/bin/lean")),
    ]
    .into_iter()
    .flatten()
    .find(|p| p.is_file())
}

fn strip_lean_comments(src: &str) -> String {
    let b = src.as_bytes();
    let (mut out, mut i, mut depth) = (String::with_capacity(src.len()), 0usize, 0usize);
    while i < b.len() {
        if depth == 0 && i + 1 < b.len() && b[i] == b'-' && b[i + 1] == b'-' {
            while i < b.len() && b[i] != b'\n' {
                i += 1;
            }
        } else if i + 1 < b.len() && b[i] == b'/' && b[i + 1] == b'-' {
            depth += 1;
            i += 2;
        } else if depth > 0 && i + 1 < b.len() && b[i] == b'-' && b[i + 1] == b'/' {
            depth -= 1;
            i += 2;
        } else {
            if depth == 0 || b[i] == b'\n' {
                out.push(b[i] as char);
            }
            i += 1;
        }
    }
    out
}

#[test]
fn lean_remap_clone_preserve_zero_trust_gate() {
    let path = lean_proof_path();
    let raw = std::fs::read_to_string(&path).expect("read RemapClonePreserve.lean");
    let stripped = strip_lean_comments(&raw);
    const FORBIDDEN: &[&str] = &[
        "sorry",
        "admit",
        "axiom ",
        "unsafe ",
        "opaque ",
        "native_decide",
        "sorryAx",
        "Lean.ofReduceBool",
        "Lean.trustCompiler",
        "debug.skipKernelTC",
        "partial def",
        "@[implemented_by",
        "@[extern",
    ];
    for tok in FORBIDDEN {
        assert!(!stripped.contains(tok), "forbidden token `{tok}`");
    }

    let theorems: Vec<&str> = stripped
        .lines()
        .filter_map(|l| l.trim().strip_prefix("theorem "))
        .filter_map(|r| r.split_whitespace().next())
        .collect();
    assert!(theorems.len() >= 21, "expected >= 21 theorems");
    for thm in &theorems {
        let needle = format!("#print axioms ZedVerify.RemapClonePreserve.{thm}");
        assert!(
            stripped.contains(&needle),
            "missing axiom guard for `{thm}`"
        );
    }
    assert_eq!(
        stripped.matches("#guard_msgs in").count(),
        theorems.len(),
        "every theorem must have a matching `#guard_msgs in`"
    );

    let lean = find_lean_binary().expect("lean 4 binary must be available for --trust=0 gate");
    let out = Command::new(&lean)
        .args(["--trust=0", "-DwarningAsError=true"])
        .arg(&path)
        .output()
        .expect("invoke lean --trust=0");
    assert!(
        out.status.success(),
        "lean --trust=0 failed:\nstdout: {}\nstderr: {}",
        String::from_utf8_lossy(&out.stdout),
        String::from_utf8_lossy(&out.stderr),
    );
}

// --- Part 2: Real `zed-zir` Conformance & Negative Controls ---

fn identity_cert() -> ZirInjectivityCert {
    let digest: Digest = Hasher::hash_bytes(Domain::Cert, b"lean_remap_clone_preserve:identity");
    ZirInjectivityCert {
        catalog_version: ZIR_INJECTIVITY_CATALOG_VERSION,
        entry: ZirCatalogEntry::Identity,
        invertibility: ZirEdgeInvertibility::Bijective,
        requires_collision_atom: false,
        digest,
        detail: ZirWitnessDetail::Identity,
        sub_witnesses: Vec::new(),
    }
}

fn copy_node_remap_info(module: &mut ZirModule, src_nid: NodeId, new_nid: NodeId) {
    if let Some(mut info) = module.remaps.iter().find(|r| r.node == src_nid).cloned() {
        info.node = new_nid;
        module.remaps.push(info);
    }
}

fn clone_prim_node(
    module: &mut ZirModule,
    src_nid: NodeId,
    dst_region: RegionId,
    inputs: &[ValueId],
    with_remap_copy: bool,
) -> Result<(NodeId, ValueId), Box<dyn Error>> {
    let src_kind = module.nodes.get(src_nid).ok_or("missing src node")?.kind;
    let span = module
        .node_spans
        .get(src_nid.index())
        .copied()
        .unwrap_or_else(Span::synthetic);
    let in_start = u32::try_from(module.value_pool.len())?;
    module.value_pool.extend_from_slice(inputs);
    let in_span = IdSpan::new(in_start, u32::try_from(inputs.len())?);
    let new_nid = module.nodes.push(Node {
        region: dst_region,
        kind: src_kind,
        inputs: in_span,
        outputs: IdSpan::EMPTY,
    });
    module.node_spans.push(span);
    let origin = ValueOrigin::NodeOutput {
        node: new_nid,
        index: 0,
    };
    let out_vid = module.values.push(ValueDef {
        region: dst_region,
        origin,
        name: None,
    });
    module.edge_facts.push(EdgeFact::unknown());
    let out_start = u32::try_from(module.value_pool.len())?;
    module.value_pool.push(out_vid);
    module.nodes.get_mut(new_nid).ok_or("missing node")?.outputs = IdSpan::new(out_start, 1);
    module
        .regions
        .get_mut(dst_region)
        .ok_or("missing region")?
        .nodes
        .push(new_nid);
    if with_remap_copy {
        copy_node_remap_info(module, src_nid, new_nid);
    }
    Ok((new_nid, out_vid))
}

fn build_all_six_remaps_module() -> Result<SixRemaps, ZirError> {
    let mut it = Interner::new();
    let sp = Span::synthetic();
    let mut mb = ModuleBuilder::new();
    let unk = EdgeFact::unknown();
    let int_f = EdgeFact::typed(ZirType::Int);
    let ps = ParamSpec::new(unk.clone());

    let (_, r_dead, p_dead) = mb.begin_function(it.intern("dead_helper"), &[ps], false, sp)?;
    let (dead_inv, dead_v) =
        mb.emit_prim(r_dead, PrimOp::MapInverse, &[p_dead[0]], unk.clone(), sp)?;
    mb.set_region_results(r_dead, &[dead_v])?;
    let (f_main, r_main, _) = mb.begin_function(it.intern("main"), &[], true, sp)?;
    let (_, c1) = mb.emit_const(r_main, ConstVal::Int(Int::from(1)), int_f, sp)?;
    let (_, src_col) = mb.emit_prim(r_main, PrimOp::MapMake, &[c1, c1], unk.clone(), sp)?;
    let (n_reidx, v_reidx) =
        mb.emit_prim(r_main, PrimOp::Reindex, &[src_col, c1], unk.clone(), sp)?;
    let (n_grp, v_grp) = mb.emit_prim(r_main, PrimOp::Group, &[v_reidx, c1], unk.clone(), sp)?;
    let (n_disc, v_disc) = mb.emit_prim(r_main, PrimOp::Discard, &[v_grp, c1], unk.clone(), sp)?;
    let (n_inv, v_inv) = mb.emit_prim(r_main, PrimOp::MapInverse, &[v_disc], unk.clone(), sp)?;
    let (n_img, v_img) = mb.emit_prim(r_main, PrimOp::MapImage, &[v_inv], unk.clone(), sp)?;
    let (n_cls, v_cls) = mb.emit_prim(r_main, PrimOp::Classes, &[v_img], unk.clone(), sp)?;
    mb.emit_return(r_main, &[v_cls], sp)?;
    mb.set_region_results(r_main, &[v_cls])?;
    mb.set_entry(f_main);

    let mut m = mb.finish();
    let reidx_op = ZirRemapOp::Reindex {
        move_kind: RemapMoveKind::Repack,
        has_val_fn: false,
    };
    for (node, op, cert, lineage) in [
        (
            dead_inv,
            ZirRemapOp::Inverse,
            None,
            LineageTransform::Preserve,
        ),
        (
            n_reidx,
            reidx_op,
            Some(identity_cert()),
            LineageTransform::Preserve,
        ),
        (n_grp, ZirRemapOp::Group, None, LineageTransform::Widen),
        (
            n_disc,
            ZirRemapOp::Discard { top_down: false },
            None,
            LineageTransform::Preserve,
        ),
        (n_inv, ZirRemapOp::Inverse, None, LineageTransform::Preserve),
        (n_img, ZirRemapOp::Image, None, LineageTransform::Preserve),
        (
            n_cls,
            ZirRemapOp::Classes(ZirClassesMode::PairSeq),
            None,
            LineageTransform::Widen,
        ),
    ] {
        m.remaps.push(NodeRemapInfo {
            node,
            op,
            cert,
            lineage,
            empty_level_policy: EmptyLevelPolicy::PreserveEmpty,
            may_collide: false,
        });
    }
    let six = vec![
        (n_reidx, vec![src_col, c1]),
        (n_grp, vec![v_reidx, c1]),
        (n_disc, vec![v_grp, c1]),
        (n_inv, vec![v_disc]),
        (n_img, vec![v_inv]),
        (n_cls, vec![v_img]),
    ];
    Ok((m, r_main, six))
}

#[test]
fn zir_remap_clone_tree_shake_conformance_and_negatives() -> BenchRes {
    let (mut m, r_main, six) = build_all_six_remaps_module()?;
    assert!(validate_module(&m).is_ok(), "base module must validate");

    let mut cloned_ids = Vec::with_capacity(six.len());
    for (src_nid, ins) in &six {
        let orig = m.remap_of(*src_nid).ok_or("orig remap")?.clone();
        let (new_nid, _) = clone_prim_node(&mut m, *src_nid, r_main, ins, true)?;
        let cloned = m.remap_of(new_nid).ok_or("cloned remap")?;
        assert_eq!(
            (&cloned.op, &cloned.cert, &cloned.lineage),
            (&orig.op, &orig.cert, &orig.lineage)
        );
        assert_eq!(
            (cloned.empty_level_policy, cloned.may_collide),
            (orig.empty_level_policy, orig.may_collide)
        );
        assert_eq!(cloned.is_fusible_logical_op(), orig.is_fusible_logical_op());
        assert_eq!(cloned.is_layout_bijection(), orig.is_layout_bijection());
        assert_eq!(
            cloned.is_affine_layout_bijection(),
            orig.is_affine_layout_bijection()
        );
        cloned_ids.push(new_nid);
    }
    assert!(validate_module(&m).is_ok(), "cloned module must validate");
    for &cid in &cloned_ids {
        assert_eq!(m.remaps.iter().filter(|r| r.node == cid).count(), 1);
    }

    let (shaken, stats) = tree_shake_module(&m, &TreeShakeRoots::entry_and_exported())?;
    assert!(stats.funcs_removed >= 1);
    assert!(validate_module(&shaken).is_ok());
    assert_eq!(shaken.remaps.len(), 12);

    // Negative controls (Bug #11): omitting `copy_node_remap_info` breaks `validate_module`.
    for (src_nid, ins) in [&six[0], &six[1], &six[2], &six[5]] {
        let mut bad = m.clone();
        let _ = clone_prim_node(&mut bad, *src_nid, r_main, ins, false)?;
        assert!(matches!(
            validate_module(&bad),
            Err(ZirError::InvalidRemap { .. })
        ));
    }
    let mut bad_inv = m.clone();
    let (bad_inv_nid, _) = clone_prim_node(&mut bad_inv, six[3].0, r_main, &six[3].1, false)?;
    assert!(bad_inv.remap_of(bad_inv_nid).is_none());

    let mut dup = m.clone();
    let first = dup.remaps[0].clone();
    dup.remaps.push(first);
    assert!(matches!(
        validate_module(&dup),
        Err(ZirError::InvalidRemap { .. })
    ));
    Ok(())
}

// --- Part 3: Hardware-PMU 1x -> 8x Scaling & Fail-Closed Negative Controls ---

fn build_n_cloned_remaps_module(n: usize) -> ZirModule {
    let Ok((mut m, r_main, six)) = build_all_six_remaps_module() else {
        return ZirModule::default();
    };
    for i in 0..n {
        let (src_nid, ref ins) = six[i % six.len()];
        if clone_prim_node(&mut m, src_nid, r_main, ins, true).is_err() {
            return ZirModule::default();
        }
    }
    assert!(validate_module(&m).is_ok());
    m
}

fn assert_linear_report(label: &str, rep: &ScalingReport) -> BenchRes {
    eprintln!(
        "[bench] {label}: {:?} work={:.2}x ({} -> {}) bytes={:?} ({} -> {})",
        rep.metric,
        rep.work_ratio,
        rep.work_small,
        rep.work_large,
        rep.bytes_ratio,
        rep.bytes_small,
        rep.bytes_large,
    );
    rep.assert_work(WorkExpectation::Linear { min_ratio: 4.0 })?;
    if !rep.work_ratio.is_finite() || rep.work_ratio <= 0.0 || rep.work_ratio >= HARD_LIMIT_RATIO {
        return Err(format!(
            "{label}: work_ratio {:.2}x >= {HARD_LIMIT_RATIO:.2}x",
            rep.work_ratio
        )
        .into());
    }
    if rep.work_ratio > PREFERRED_RATIO {
        eprintln!(
            "[bench] note: {label} work_ratio {:.2}x > preferred",
            rep.work_ratio
        );
    }
    if rep
        .bytes_ratio
        .is_some_and(|br| !br.is_finite() || br >= HARD_LIMIT_RATIO)
    {
        return Err(format!(
            "{label}: bytes_ratio {:?} >= {HARD_LIMIT_RATIO:.2}x",
            rep.bytes_ratio
        )
        .into());
    }
    Ok(())
}

#[test]
fn pmu_remap_validate_and_audit_linear_scaling_with_negatives() -> BenchRes {
    let rep_val = check_scaling(
        "zir_validate_cloned_remaps_256_to_2048",
        256,
        RUNS,
        build_n_cloned_remaps_module,
        |m| black_box(validate_module(m).is_ok()),
    )?;
    rep_val.assert_bytes(BytesExpectation::MustAllocate)?;
    assert_linear_report("zir_validate_cloned_remaps_256_to_2048", &rep_val)?;

    let rep_audit = check_scaling(
        "remap_metadata_predicate_audit_2048_to_16384",
        2_048,
        RUNS,
        |n| {
            let base = build_all_six_remaps_module().map_or_else(|_| Vec::new(), |x| x.0.remaps);
            (0..n)
                .map(|i| {
                    let mut info = base[i % base.len()].clone();
                    info.node = NodeId(u32::try_from(i).unwrap_or(u32::MAX));
                    info
                })
                .collect::<Vec<_>>()
        },
        |remaps| {
            let mut score = 0u64;
            for info in remaps {
                score = score
                    .wrapping_add(u64::from(info.is_fusible_logical_op()))
                    .wrapping_add(u64::from(!info.may_collide) << 1)
                    .wrapping_add(u64::from(info.cert.is_some()) << 2);
            }
            black_box(score)
        },
    )?;
    rep_audit.assert_bytes(BytesExpectation::ExpectZero)?;
    assert_linear_report("remap_metadata_predicate_audit_2048_to_16384", &rep_audit)?;

    let quad = check_scaling(
        "neg_ctrl_quadratic_fails_linear",
        64,
        RUNS,
        |n| n,
        |&n| {
            let mut acc = 0u64;
            for i in 0..n {
                for j in 0..n {
                    acc = acc.wrapping_add((i ^ j) as u64);
                }
            }
            black_box(acc)
        },
    );
    assert!(matches!(quad, Err(BenchError::WorkLimitExceeded { .. })));

    let alloc = check_scaling(
        "neg_ctrl_alloc_fails_expect_zero",
        128,
        RUNS,
        |n| n,
        |&n| black_box((0..n as u64).collect::<Vec<_>>()),
    )?;
    assert!(matches!(
        alloc.assert_bytes(BytesExpectation::ExpectZero),
        Err(BenchError::UnexpectedAllocation { .. })
    ));

    let zero_alloc = check_scaling(
        "neg_ctrl_zero_fails_must_allocate",
        1024,
        RUNS,
        |n| n,
        |&n| {
            let mut s = 0u64;
            for i in 0..n {
                s = s.wrapping_add(i as u64);
            }
            black_box(s)
        },
    )?;
    assert!(
        zero_alloc
            .assert_bytes(BytesExpectation::MustAllocate)
            .is_err()
    );
    Ok(())
}
