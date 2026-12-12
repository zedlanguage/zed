//! Dedicated audit regression tests and negative controls for `zed-stage`
//! (`R9` audit hardening: canonical `FactWaveCache::export_dirty_cone_topology`
//! insertion-order invariance, deterministic `validate_root_spec` minimum-ID
//! error reporting, strictly iterative `SpecEngine` escaped-fn chain and
//! `parse_int_lit`, `O(F + P)` `equiv_domain`, `O(M)` `build_scc_mapping`, and
//! `O(N)` `tree_shake` root construction).

#![forbid(unsafe_code)]

use std::error::Error;

use zed_check::check_module_source;
use zed_check::effects::FactSummary;
use zed_hash::{Digest, Domain, FastHashMap, Hasher};
use zed_intern::Interner;
use zed_num::Int;
use zed_resolve::DefId;
use zed_span::{FileId, Span};
use zed_stage::bta::BtaSeeds;
use zed_stage::fact_wave::{
    EarlyCutoffOutcome, FactWaveCache, FactWaveInput, SpecFactSeed, run_fact_waves,
};
use zed_stage::memo::MixResidualCache;
use zed_stage::mix::{
    EquivConfig, MixConfig, mix_module, verify_mix_equivalence, verify_source_rewrite_equivalence,
};
use zed_stage::reactive::{ReactivePlanError, ReactivityProfile, WaveRootSpec, plan_reactivity};
use zed_stage::rt_compile::{
    CompileCapabilityGrant, InputTaint, RtCompileCache, RtCompileConfig, RtCompileRequest,
    project_rt_compile,
};
use zed_stage::spec::{SpecKey, specialize_unit};
use zed_stage::spec_dedup::{CanonicalSpecHash, CanonicalSpecId};
use zed_stage::tree_shake::{TreeShakeRoots, executable_entry_roots, shake_residual_zir};
use zed_stage::{CompileDag, PureFnTable, StageLimits, compile_unit_interleaved};
use zed_zir::{ConstVal, EdgeFact, ModuleBuilder, NodeId, ParamSpec, PrimOp, ValueId, ZirType};

type TestRes = Result<(), Box<dyn Error>>;

fn mk_seed(id: CanonicalSpecId, def: DefId, tag: u64) -> SpecFactSeed {
    let mut h = Hasher::new(Domain::Zir);
    h.write_u64(tag);
    let d = h.finish();
    SpecFactSeed {
        id,
        source_def: def,
        canonical_hash: CanonicalSpecHash(d),
        local_fact_digest: d,
        local_facts: FactSummary::empty(),
        merged_keys: Vec::new(),
        is_cryptosafe: false,
        clears_taints: false,
        has_pe_barrier: false,
        span: Span::synthetic(),
    }
}

#[test]
fn fact_wave_export_dirty_cone_topology_is_insertion_order_invariant() -> TestRes {
    let interner = Interner::new();
    let ids: Vec<CanonicalSpecId> = (0..12u32).map(CanonicalSpecId::Shared).collect();
    let mut edges = vec![
        (ids[0], ids[1]),
        (ids[1], ids[0]),
        (ids[2], ids[0]),
        (ids[3], ids[1]),
        (ids[4], ids[2]),
        (ids[4], ids[3]),
        (ids[4], ids[5]),
        (ids[5], ids[4]),
    ];
    for i in 6..12 {
        edges.push((ids[i], ids[i - 2]));
        edges.push((ids[i], ids[4]));
    }

    let k0 = SpecKey {
        def: DefId(0),
        args_hash: Digest::ZERO,
    };
    let mut seeds_fwd: Vec<SpecFactSeed> = ids
        .iter()
        .enumerate()
        .map(|(i, &id)| {
            let mut s = mk_seed(id, DefId(i as u32), i as u64 + 1);
            if i == 0 {
                s.merged_keys.push(k0);
            }
            s
        })
        .collect();
    let mut seeds_rev = seeds_fwd.clone();
    seeds_rev.reverse();
    let mut edges_rev = edges.clone();
    edges_rev.reverse();

    let in_fwd = FactWaveInput {
        seeds: std::mem::take(&mut seeds_fwd),
        live_edges: edges,
        upstream_pruned_edges: 0,
        guards: Vec::new(),
    };
    let in_rev = FactWaveInput {
        seeds: seeds_rev,
        live_edges: edges_rev,
        upstream_pruned_edges: 0,
        guards: Vec::new(),
    };
    let rep_fwd = run_fact_waves(&in_fwd, &interner, StageLimits::default())?;
    let rep_rev = run_fact_waves(&in_rev, &interner, StageLimits::default())?;

    let cache_fwd = FactWaveCache::from_wave(&in_fwd, &rep_fwd);
    let cache_rev = FactWaveCache::from_wave(&in_rev, &rep_rev);
    assert!(!cache_fwd.is_empty());
    assert_eq!(cache_fwd.len(), 12);
    assert!(cache_fwd.settled_facts(ids[0]).is_some());
    assert!(cache_fwd.settled_digest(ids[0]).is_some());
    assert!(matches!(
        cache_fwd.check_key_early_cutoff(
            k0,
            in_fwd.seeds[0].canonical_hash,
            in_fwd.seeds[0].local_fact_digest,
        ),
        EarlyCutoffOutcome::ReuseUnchanged(_)
    ));
    let topo_fwd = cache_fwd.export_dirty_cone_topology();
    let topo_rev = cache_rev.export_dirty_cone_topology();
    assert_eq!(topo_fwd, topo_rev);
    assert!(topo_fwd.nodes.len() >= 9);
    assert!(!topo_fwd.edges.is_empty());
    Ok(())
}

#[test]
fn reactive_validate_root_spec_reports_canonical_minimum_invalid_ids() -> TestRes {
    let mut interner = Interner::new();
    let sp = Span::synthetic();
    let int_f = EdgeFact::typed(ZirType::Int);
    let mut b = ModuleBuilder::new();
    let (fid, rid, _) = b.begin_function(interner.intern("m"), &[], true, sp)?;
    b.set_entry(fid);
    let (_, c1) = b.emit_const(rid, ConstVal::Int(Int::from(1)), int_f, sp)?;
    b.set_region_results(rid, &[c1])?;
    let m = b.finish();
    let prof = ReactivityProfile::balanced();

    // Multiple out-of-bounds value IDs inserted in different orders always report min ID (50).
    let mut spec_a = WaveRootSpec::default();
    for id in [99u32, 50, 77] {
        spec_a.init_once_values.insert(ValueId(id));
    }
    let mut spec_b = WaveRootSpec::default();
    for id in [77u32, 99, 50] {
        spec_b.wave_values.insert(ValueId(id));
    }
    let err_a = plan_reactivity(&m, &spec_a, &prof).expect_err("oob value");
    let err_b = plan_reactivity(&m, &spec_b, &prof).expect_err("oob value");
    assert_eq!(err_a, err_b);
    assert_eq!(
        err_a,
        ReactivePlanError::InvalidRootId {
            kind: "value",
            id: 50,
            count: m.values.len(),
        }
    );

    // Zero loop depth reports canonical minimum value ID.
    let mut spec_loop = WaveRootSpec::default();
    spec_loop.loop_induction_values.insert(c1, 0);
    assert_eq!(
        plan_reactivity(&m, &spec_loop, &prof).expect_err("zero depth"),
        ReactivePlanError::InvalidLoopDepth { value: c1.0 }
    );

    // Multiple out-of-bounds node IDs always report minimum node ID (42).
    let mut spec_n1 = WaveRootSpec::default();
    for id in [88u32, 42, 61] {
        spec_n1.secret_nodes.insert(NodeId(id));
    }
    let mut spec_n2 = WaveRootSpec::default();
    for id in [61u32, 88, 42] {
        spec_n2.impure_nodes.insert(NodeId(id));
    }
    let en1 = plan_reactivity(&m, &spec_n1, &prof).expect_err("oob node");
    let en2 = plan_reactivity(&m, &spec_n2, &prof).expect_err("oob node");
    assert_eq!(en1, en2);
    assert_eq!(
        en1,
        ReactivePlanError::InvalidRootId {
            kind: "node",
            id: 42,
            count: m.nodes.len(),
        }
    );
    Ok(())
}

#[test]
fn spec_engine_escaped_fn_chain_and_parse_int_lit_run_iteratively() -> TestRes {
    // 1. Deep chain of escaped function values (iterative worklist, no call-stack overflow).
    let depth = 300usize;
    let mut src = String::with_capacity(depth * 64);
    src.push_str("f_0(x: int) -> int = x + 1;\n");
    for i in 1..depth {
        let prev = i - 1;
        src.push_str(&format!("f_{i}() -> (int) -> int = f_{prev};\n"));
    }
    let last = depth - 1;
    src.push_str(&format!(
        "main() -> int = {{ h = f_{last}(); return h(1); }};\n"
    ));
    let mut interner = Interner::new();
    let (parsed, resolved, typed) = check_module_source(FileId(0), &src, &mut interner);
    assert!(parsed.errors.is_empty() && resolved.errors.is_empty());
    let known_consts = FastHashMap::default();
    let pure_fns = PureFnTable::default();
    let mut dag = CompileDag::new();
    let spec_out = specialize_unit(
        &parsed.arena,
        &parsed.top_decls,
        &resolved,
        &typed,
        &known_consts,
        &pure_fns,
        &interner,
        &mut dag,
    );
    assert!(!spec_out.specs.is_empty() || !spec_out.def_effects.is_empty());

    // 2. Deeply nested unary negation literal in a loop step parses iteratively without overflow.
    let negs = "-".repeat(128);
    let neg_src = format!(
        "@total\ncount_down(n: int[0..100]) -> int = {{\n  x = n;\n  loop while x > 0 {{\n    x' = x - ({negs}1);\n  }};\n  return x;\n}};\n"
    );
    let mut interner2 = Interner::new();
    let _ = compile_unit_interleaved(FileId(0), &neg_src, &mut interner2, StageLimits::default());
    Ok(())
}

#[test]
fn equiv_domain_secret_seed_mapping_and_tree_shake_roots_dedup_linearly() -> TestRes {
    let mut interner = Interner::new();
    let sp = Span::synthetic();
    let int_f = EdgeFact::typed(ZirType::Int);
    let mut b = ModuleBuilder::new();
    let mut seeds = BtaSeeds::default();
    let mut fids = Vec::new();
    for i in 0..64u32 {
        let name = interner.intern(&format!("fn_{i}"));
        let (fid, rid, ps) = b.begin_function(name, &[ParamSpec::new(int_f.clone())], true, sp)?;
        let (_, c1) = b.emit_const(rid, ConstVal::Int(Int::from(1)), int_f.clone(), sp)?;
        let (_, sum) = b.emit_prim(rid, PrimOp::Add, &[ps[0], c1], int_f.clone(), sp)?;
        b.set_region_results(rid, &[sum])?;
        if i == 0 {
            b.set_entry(fid);
        }
        seeds.secret_params.insert((fid, 0));
        seeds.untrusted_params.insert((fid, 0));
        fids.push(fid);
    }
    let zir = b.finish();

    // `executable_entry_roots` deduplicates repeated entries preserving canonical order.
    let mut extras = Vec::new();
    for &f in &fids {
        extras.push(f);
        extras.push(f);
    }
    let TreeShakeRoots::Explicit(roots) = executable_entry_roots(&zir, &extras) else {
        return Err("expected Explicit roots".into());
    };
    assert_eq!(roots, fids);

    // `mix_module` + `verify_mix_equivalence` exercises O(F + P) `project_seeds_to_after`.
    let mut cache = MixResidualCache::default();
    let mixed = mix_module(
        &zir,
        &seeds,
        &mut interner,
        MixConfig::default(),
        &mut cache,
    )?;
    let eq = verify_mix_equivalence(
        &zir,
        &mixed.residual.residual_module,
        None,
        &mut interner,
        EquivConfig::default(),
    )?;
    assert_eq!(eq.proofs.len(), 64);
    assert_ne!(Digest::ZERO, eq.cert_digest);

    // Exercise `shake_residual_zir` and rootless `executable_entry_roots` fallback.
    let (shaken_res, shaken_stats) =
        shake_residual_zir(&mixed.residual, &TreeShakeRoots::Explicit(vec![fids[0]]))?;
    assert_eq!(shaken_res.residual_module.funcs.len(), 1);
    assert_eq!(shaken_stats.funcs_removed, 63);
    let mut b_empty = ModuleBuilder::new();
    let (_, re, _) = b_empty.begin_function(interner.intern("u"), &[], false, sp)?;
    let (_, cu) = b_empty.emit_const(re, ConstVal::Unit, EdgeFact::typed(ZirType::Unit), sp)?;
    b_empty.set_region_results(re, &[cu])?;
    assert_eq!(
        executable_entry_roots(&b_empty.finish(), &[]),
        TreeShakeRoots::EntryAndExported
    );

    // Exercise `project_seeds_to_after` with both retained AND pruned `#secret` / `#untrusted` fns.
    let src_sec_before = "dead_sec(x: int with taint(\"secret\"), y: int with taint(#untrusted)) -> int = x + y;\nf_sec(x: int with taint(\"secret\"), y: int with taint(#untrusted)) -> int = x + y;\n";
    let src_sec_after =
        "f_sec(x: int with taint(\"secret\"), y: int with taint(#untrusted)) -> int = x + y;\n";
    let mut i_sec = Interner::new();
    let cert_sec = verify_source_rewrite_equivalence(
        src_sec_before,
        src_sec_after,
        Some("f_sec"),
        &mut i_sec,
        EquivConfig::default(),
    )?;
    assert_eq!(cert_sec.proofs.len(), 1);

    // Exercise `verify_mix_equivalence` on a 0-param non-alpha-identical function (covers `equiv_domain` 0-param probe).
    let src_0a = "z0() -> int = 1 + 2;\n";
    let src_0b = "z0() -> int = 3;\n";
    let cert_0 = verify_source_rewrite_equivalence(
        src_0a,
        src_0b,
        Some("z0"),
        &mut i_sec,
        EquivConfig::default(),
    )?;
    assert_eq!(cert_0.proofs.len(), 1);

    // Exercise `project_func_level_seeds` with a pruned unexported function carrying
    // `secret_params` & `untrusted_params` (covers `None` arm in `equiv_domain.rs`).
    let mut b_pr = ModuleBuilder::new();
    let (f_keep, rk, pk) = b_pr.begin_function(
        interner.intern("keep_fn"),
        &[ParamSpec::new(int_f.clone())],
        true,
        sp,
    )?;
    b_pr.set_entry(f_keep);
    b_pr.set_region_results(rk, &[pk[0]])?;
    let (f_dead, rd, pd) = b_pr.begin_function(
        interner.intern("dead_sec_fn"),
        &[ParamSpec::new(int_f.clone()), ParamSpec::new(int_f)],
        false,
        sp,
    )?;
    b_pr.set_region_results(rd, &[pd[0]])?;
    let m_pr = b_pr.finish();
    let mut pr_seeds = BtaSeeds::default();
    pr_seeds.secret_params.insert((f_dead, 0));
    pr_seeds.untrusted_params.insert((f_dead, 1));
    let cap = CompileCapabilityGrant::new(1, "audit_test", StageLimits::default());
    let mut rt_cache = RtCompileCache::default();
    let mut mix_cache = MixResidualCache::default();
    let cfg = RtCompileConfig {
        verify_equivalence: true,
        ..RtCompileConfig::default()
    };
    let rt_res = project_rt_compile(
        &RtCompileRequest {
            pre_spec: &m_pr,
            target: Some(f_keep),
            static_inputs: &[],
            source_taint: InputTaint::Clean,
            seeds: &pr_seeds,
            capability: Some(&cap),
            config: cfg,
        },
        &mut rt_cache,
        &mut mix_cache,
        &mut interner,
    );
    assert!(rt_res.is_err());
    Ok(())
}
