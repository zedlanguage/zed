//! Hardware-PMU `1x -> 8x` scaling benchmarks for `zed-verify`
//! (`ZED_BENCH_REQUIRE_PMU=1`):
//! 1. Combined graph size `n` AND single-site step count `s` scaled `1x -> 8x`
//!    simultaneously (`(128, 32) -> (1024, 256)`) for BOTH `replay_law_cert` and
//!    `verify_combined_cert` (`O((n + s) log n)` via `IncrementalReplayState`).
//! 2. True wide-`Theta` carried slots (`k = 64 -> 512`, `Law 13 FixFusion`),
//!    large-`module.keypaths` Law 23 (`n = 256 -> 2048`), and nested horizontal
//!    candidate pairs (`depth = 16 -> 128`, exercising `replay_horiz.rs`).
//! 3. Nested-`Gamma` depth `64 -> 512` purity caching in BOTH `replay_law_cert`
//!    and `verify_fusion_cert` (`O(V + E)`, eliminating `O(d^2)` rescanning).
//! 4. Quadratic negative control proving the PMU scaling check fails on `O(n^2)`.

#![forbid(unsafe_code)]

use std::error::Error;
use std::hint::black_box;

use zed_benchkit::{
    BenchError, BytesExpectation, CountingAllocator, HARD_LIMIT_RATIO, PREFERRED_RATIO,
    ScalingReport, WorkExpectation, check_scaling,
};
use zed_intern::Interner;
use zed_num::Int;
use zed_span::Span;
use zed_verify::{
    AlgebraLawId, BuilderKind, CombinedReplayContext, FuseCheckContext, FusionCert,
    LawReplayContext, PortCommutePolicy, RewriteStep, StepJustification, VerifyCert,
    replay_law_cert, verify_combined_cert, verify_fusion_cert,
};
use zed_zir::hash::{FuncDigestTrie, alpha_hash_funcs, combine_module_digest_with_trie};
use zed_zir::{
    ConstVal, EdgeFact, EmptyLevelPolicy, FuncId, KeyPath, KeyStep, LineageTransform,
    ModuleBuilder, NodeId, NodeRemapInfo, OriginDescriptor, ParamSpec, PortOp, PrimOp, Purity,
    RegionId, RegionKind, RemapMoveKind, ValueId, ValueKeyPath, ZIR_INJECTIVITY_CATALOG_VERSION,
    ZirCatalogEntry, ZirEdgeInvertibility, ZirInjectivityCert, ZirModule, ZirRemapOp, ZirType,
    ZirWitnessDetail, alpha_hash_cert, alpha_hash_func, alpha_hash_module,
};

#[global_allocator]
static ALLOC: CountingAllocator = CountingAllocator;

type BenchRes = Result<(), Box<dyn Error>>;

fn sp() -> Span {
    Span::synthetic()
}
fn f_int() -> EdgeFact {
    EdgeFact::typed(ZirType::Int)
}
fn f_bool() -> EdgeFact {
    EdgeFact::typed(ZirType::Bool)
}
fn f_arr_int() -> EdgeFact {
    EdgeFact::typed(ZirType::Array(Box::new(ZirType::Int)))
}
fn f_map_int() -> EdgeFact {
    EdgeFact::typed(ZirType::Map(Box::new(ZirType::Int), Box::new(ZirType::Int)))
}

fn assert_linear(report: &ScalingReport, bytes: BytesExpectation) -> Result<(), BenchError> {
    println!(
        "{}: {:?} work={}->{} ({:.2}x) bytes={}->{} ({:?})",
        report.name,
        report.metric,
        report.work_small,
        report.work_large,
        report.work_ratio,
        report.bytes_small,
        report.bytes_large,
        report.bytes_ratio
    );
    report.assert_work(WorkExpectation::Linear { min_ratio: 4.0 })?;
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

struct VerifyFixture {
    before: ZirModule,
    after: ZirModule,
    cert: VerifyCert,
    interner: Interner,
}

struct PortVerifyFixture {
    fx: VerifyFixture,
    ctx: LawReplayContext,
}

fn id_cert(interner: &Interner) -> ZirInjectivityCert {
    let mut c = ZirInjectivityCert {
        catalog_version: ZIR_INJECTIVITY_CATALOG_VERSION,
        entry: ZirCatalogEntry::Identity,
        invertibility: ZirEdgeInvertibility::Bijective,
        requires_collision_atom: false,
        digest: zed_hash::Digest::ZERO,
        detail: ZirWitnessDetail::Identity,
        sub_witnesses: Vec::new(),
    };
    c.digest = alpha_hash_cert(&c, interner);
    c
}

fn emit_balanced_reindex_func(
    b: &mut ModuleBuilder,
    fn_sym: zed_intern::SymId,
    n: usize,
    peeled: usize,
) -> Result<Vec<NodeId>, Box<dyn Error>> {
    let (fid, rid, ps) = b.begin_function(fn_sym, &[ParamSpec::new(f_map_int())], true, sp())?;
    b.set_entry(fid);
    let (lr, lp) = b.create_region(RegionKind::Lambda, &[ParamSpec::new(f_int())])?;
    b.set_region_results(lr, &[lp[0]])?;
    let (_, id_lam) = b.emit_lambda(
        rid,
        lr,
        1,
        1,
        &[],
        EdgeFact::typed(ZirType::Function {
            params: vec![ZirType::Int],
            results: vec![ZirType::Int],
        }),
        sp(),
    )?;
    let mut rem_nodes = Vec::with_capacity(n.saturating_sub(peeled));
    let mut level = Vec::with_capacity(n);
    for i in 0..n {
        let map_v = if i < peeled {
            ps[0]
        } else {
            let (rn, rv) =
                b.emit_prim(rid, PrimOp::Reindex, &[ps[0], id_lam], f_map_int(), sp())?;
            rem_nodes.push(rn);
            rv
        };
        let (_, len_v) = b.emit_prim(rid, PrimOp::MapLen, &[map_v], f_int(), sp())?;
        let (_, ci) = b.emit_const(rid, ConstVal::Int(Int::from(i as i64)), f_int(), sp())?;
        let (_, tagged) = b.emit_prim(rid, PrimOp::Add, &[len_v, ci], f_int(), sp())?;
        level.push(tagged);
    }
    while level.len() > 1 {
        let mut next = Vec::with_capacity(level.len().div_ceil(2));
        let mut idx = 0;
        while idx < level.len() {
            if idx + 1 < level.len() {
                let (_, sum) = b.emit_prim(
                    rid,
                    PrimOp::Add,
                    &[level[idx], level[idx + 1]],
                    f_int(),
                    sp(),
                )?;
                next.push(sum);
                idx += 2;
            } else {
                next.push(level[idx]);
                idx += 1;
            }
        }
        level = next;
    }
    b.set_region_results(rid, &[level[0]])?;
    Ok(rem_nodes)
}

fn attach_id_remaps(m: &mut ZirModule, rem_nodes: &[NodeId], cert: &ZirInjectivityCert) {
    for &rn in rem_nodes {
        m.remaps.push(NodeRemapInfo {
            node: rn,
            op: ZirRemapOp::Reindex {
                move_kind: RemapMoveKind::Repack,
                has_val_fn: false,
            },
            cert: Some(cert.clone()),
            lineage: LineageTransform::Preserve,
            empty_level_policy: EmptyLevelPolicy::PreserveEmpty,
            may_collide: false,
        });
    }
}

/// Builds a balanced binary reduction tree over `n` leaf `MapLen(Reindex(m, id))`
/// (with `peeled` leaves already simplified to `MapLen(m)`), returning `(module, remaining_reindex_nodes)`.
fn build_balanced_reindex_tree(
    _interner: &Interner,
    fn_sym: zed_intern::SymId,
    cert: &ZirInjectivityCert,
    n: usize,
    peeled: usize,
) -> Result<(ZirModule, Vec<NodeId>), Box<dyn Error>> {
    let mut b = ModuleBuilder::new();
    let rem_nodes = emit_balanced_reindex_func(&mut b, fn_sym, n, peeled)?;
    let mut m = b.finish();
    attach_id_remaps(&mut m, &rem_nodes, cert);
    Ok((m, rem_nodes))
}

fn emit_unchanged_helpers(
    b: &mut ModuleBuilder,
    helper_syms: &[zed_intern::SymId],
) -> Result<(), Box<dyn Error>> {
    for (idx, &sym) in helper_syms.iter().enumerate() {
        let (_, rid, ps) = b.begin_function(sym, &[ParamSpec::new(f_int())], false, sp())?;
        let (_, c) = b.emit_const(
            rid,
            ConstVal::Int(Int::from((idx + 1) as i64)),
            f_int(),
            sp(),
        )?;
        let (_, sum) = b.emit_prim(rid, PrimOp::Add, &[ps[0], c], f_int(), sp())?;
        b.set_region_results(rid, &[sum])?;
    }
    Ok(())
}

/// Scales BOTH unchanged function count `F = 16 * s` (`512 -> 4096`) AND local
/// Tier-1 rewrite step count `s` (`32 -> 256`) simultaneously (`1x -> 8x`), proving
/// `O(F + s log F)` scaling via `FuncDigestTrie` rather than `O(s * F log F)`.
fn build_multifunc_tier1_fixture(s: usize) -> Result<VerifyFixture, Box<dyn Error>> {
    let extra_funcs = s * 16;
    let mut interner = Interner::new();
    let entry_sym = interner.intern("tier1_entry");
    let helper_syms: Vec<_> = (0..extra_funcs)
        .map(|i| interner.intern(&format!("unchanged_fn_{i}")))
        .collect();
    let cert = id_cert(&interner);

    let (mut b_before, mut b_after) = (ModuleBuilder::new(), ModuleBuilder::new());
    let rem_before = emit_balanced_reindex_func(&mut b_before, entry_sym, s, 0)?;
    emit_unchanged_helpers(&mut b_before, &helper_syms)?;
    let mut before = b_before.finish();
    attach_id_remaps(&mut before, &rem_before, &cert);
    let rem_after = emit_balanced_reindex_func(&mut b_after, entry_sym, s, s)?;
    emit_unchanged_helpers(&mut b_after, &helper_syms)?;
    let mut after = b_after.finish();
    attach_id_remaps(&mut after, &rem_after, &cert);

    let mut trie_entries = Vec::with_capacity(extra_funcs + 1);
    let mut rem = rem_before;
    let digests = alpha_hash_funcs(&before, &interner)?;
    let mut cur_f0_d = *digests.get(FuncId(0)).ok_or("missing f0 digest")?;
    trie_entries.push((true, cur_f0_d));
    for idx in 0..extra_funcs {
        let fid = FuncId((idx + 1) as u32);
        trie_entries.push((false, *digests.get(fid).ok_or("missing helper digest")?));
    }
    let mut trie = FuncDigestTrie::from_entries(trie_entries);
    let init_h = combine_module_digest_with_trie(Some(cur_f0_d), trie.root_digest());
    assert_eq!(init_h, alpha_hash_module(&before, &interner)?);

    let mut cur_h = init_h;
    let mut steps = Vec::with_capacity(s);
    for step_i in 0..s {
        let target = rem[0];
        let (f0_next, next_rem) =
            build_balanced_reindex_tree(&interner, entry_sym, &cert, s, step_i + 1)?;
        let next_f0_d = alpha_hash_func(&f0_next, FuncId(0), &interner)?;
        trie.update(true, cur_f0_d, next_f0_d);
        let next_h = combine_module_digest_with_trie(Some(next_f0_d), trie.root_digest());
        steps.push(RewriteStep {
            before: cur_h,
            after: next_h,
            matched: vec![target.0],
            justification: StepJustification::Law {
                law: AlgebraLawId::IdentityReindex,
                side: None,
            },
        });
        cur_f0_d = next_f0_d;
        cur_h = next_h;
        rem = next_rem;
    }
    assert_eq!(cur_h, alpha_hash_module(&after, &interner)?);
    Ok(VerifyFixture {
        before,
        after,
        cert: VerifyCert {
            initial: init_h,
            final_addr: cur_h,
            steps,
        },
        interner,
    })
}

/// Scales BOTH graph size `n = 4 * s` AND single-site step count `s` simultaneously (`1x -> 8x`).
fn build_combined_n_s_fixture(s: usize) -> Result<VerifyFixture, Box<dyn Error>> {
    let n = s * 4;
    let mut interner = Interner::new();
    let fn_sym = interner.intern("scale_n_s");
    let cert = id_cert(&interner);
    let (before, mut rem) = build_balanced_reindex_tree(&interner, fn_sym, &cert, n, 0)?;
    let init_h = alpha_hash_module(&before, &interner)?;
    let mut cur_h = init_h;
    let mut steps = Vec::with_capacity(s);
    let mut last_m = before.clone();
    for step_i in 0..s {
        let target = rem[0];
        let (next_m, next_rem) =
            build_balanced_reindex_tree(&interner, fn_sym, &cert, n, step_i + 1)?;
        let next_h = alpha_hash_module(&next_m, &interner)?;
        steps.push(RewriteStep {
            before: cur_h,
            after: next_h,
            matched: vec![target.0],
            justification: StepJustification::Law {
                law: AlgebraLawId::IdentityReindex,
                side: None,
            },
        });
        cur_h = next_h;
        rem = next_rem;
        last_m = next_m;
    }
    Ok(VerifyFixture {
        before,
        after: last_m,
        cert: VerifyCert {
            initial: init_h,
            final_addr: cur_h,
            steps,
        },
        interner,
    })
}

fn emit_sum_loop(
    b: &mut ModuleBuilder,
    rid: RegionId,
    src: ValueId,
    k: i64,
) -> Result<(NodeId, ValueId), Box<dyn Error>> {
    let (_, len) = b.emit_prim(rid, PrimOp::ArrayLen, &[src], f_int(), sp())?;
    let (_, z) = b.emit_const(rid, ConstVal::Int(Int::zero()), f_int(), sp())?;
    let (_, has) = b.emit_prim(rid, PrimOp::Lt, &[z, len], f_bool(), sp())?;
    let (_, init) = b.emit_const(rid, ConstVal::Int(Int::zero()), f_int(), sp())?;
    let (eb, _) = b.create_region(RegionKind::GammaBranch, &[])?;
    b.set_region_results(eb, &[init])?;
    let (lb, _) = b.create_region(RegionKind::GammaBranch, &[])?;
    let (tb, tp) = b.create_region(
        RegionKind::ThetaBody,
        &[ParamSpec::new(f_int()), ParamSpec::new(f_int())],
    )?;
    let (_, x) = b.emit_prim(tb, PrimOp::ArrayGet, &[src, tp[0]], f_int(), sp())?;
    let (_, ck) = b.emit_const(tb, ConstVal::Int(Int::from(k)), f_int(), sp())?;
    let (_, y) = b.emit_prim(tb, PrimOp::Mul, &[x, ck], f_int(), sp())?;
    let (_, na) = b.emit_prim(tb, PrimOp::Add, &[tp[1], y], f_int(), sp())?;
    let (_, one) = b.emit_const(tb, ConstVal::Int(Int::one()), f_int(), sp())?;
    let (_, ni) = b.emit_prim(tb, PrimOp::Add, &[tp[0], one], f_int(), sp())?;
    let (_, ct) = b.emit_prim(tb, PrimOp::Lt, &[ni, len], f_bool(), sp())?;
    b.set_region_results(tb, &[ct, ni, na])?;
    let (_, t) = b.emit_theta(lb, tb, &[z, init], &[f_int(), f_int()], sp())?;
    b.set_region_results(lb, &[t[1]])?;
    let (gn, g) = b.emit_gamma(rid, has, &[], &[eb, lb], &[f_int()], sp())?;
    Ok((gn, g[0]))
}

fn emit_fused_two_sum(
    b: &mut ModuleBuilder,
    rid: RegionId,
    src: ValueId,
    k1: i64,
    k2: i64,
) -> Result<(NodeId, ValueId, ValueId), Box<dyn Error>> {
    let (_, init1) = b.emit_const(rid, ConstVal::Int(Int::zero()), f_int(), sp())?;
    let (_, init2) = b.emit_const(rid, ConstVal::Int(Int::zero()), f_int(), sp())?;
    let (_, len) = b.emit_prim(rid, PrimOp::ArrayLen, &[src], f_int(), sp())?;
    let (_, z) = b.emit_const(rid, ConstVal::Int(Int::zero()), f_int(), sp())?;
    let (_, has) = b.emit_prim(rid, PrimOp::Lt, &[z, len], f_bool(), sp())?;
    let (eb, _) = b.create_region(RegionKind::GammaBranch, &[])?;
    b.set_region_results(eb, &[init1, init2])?;
    let (lb, _) = b.create_region(RegionKind::GammaBranch, &[])?;
    let (tb, tp) = b.create_region(
        RegionKind::ThetaBody,
        &[
            ParamSpec::new(f_int()),
            ParamSpec::new(f_int()),
            ParamSpec::new(f_int()),
        ],
    )?;
    let (_, x) = b.emit_prim(tb, PrimOp::ArrayGet, &[src, tp[0]], f_int(), sp())?;
    let (_, ck1) = b.emit_const(tb, ConstVal::Int(Int::from(k1)), f_int(), sp())?;
    let (_, y1) = b.emit_prim(tb, PrimOp::Mul, &[x, ck1], f_int(), sp())?;
    let (_, na1) = b.emit_prim(tb, PrimOp::Add, &[tp[1], y1], f_int(), sp())?;
    let (_, ck2) = b.emit_const(tb, ConstVal::Int(Int::from(k2)), f_int(), sp())?;
    let (_, y2) = b.emit_prim(tb, PrimOp::Mul, &[x, ck2], f_int(), sp())?;
    let (_, na2) = b.emit_prim(tb, PrimOp::Add, &[tp[2], y2], f_int(), sp())?;
    let (_, one) = b.emit_const(tb, ConstVal::Int(Int::one()), f_int(), sp())?;
    let (_, ni) = b.emit_prim(tb, PrimOp::Add, &[tp[0], one], f_int(), sp())?;
    let (_, ct) = b.emit_prim(tb, PrimOp::Lt, &[ni, len], f_bool(), sp())?;
    b.set_region_results(tb, &[ct, ni, na1, na2])?;
    let (tn, t) = b.emit_theta(
        lb,
        tb,
        &[z, init1, init2],
        &[f_int(), f_int(), f_int()],
        sp(),
    )?;
    b.set_region_results(lb, &[t[1], t[2]])?;
    let (_, g) = b.emit_gamma(rid, has, &[], &[eb, lb], &[f_int(), f_int()], sp())?;
    Ok((tn, g[0], g[1]))
}

fn single_step_fixture(
    before: ZirModule,
    after: ZirModule,
    interner: Interner,
    mut matched: Vec<u32>,
    justification: StepJustification,
) -> Result<VerifyFixture, Box<dyn Error>> {
    matched.sort_unstable();
    let (hb, ha) = (
        alpha_hash_module(&before, &interner)?,
        alpha_hash_module(&after, &interner)?,
    );
    Ok(VerifyFixture {
        before,
        after,
        cert: VerifyCert {
            initial: hb,
            final_addr: ha,
            steps: vec![RewriteStep {
                before: hb,
                after: ha,
                matched,
                justification,
            }],
        },
        interner,
    })
}

fn emit_passive_gamma_chain(
    b: &mut ModuleBuilder,
    root: RegionId,
    cond: ValueId,
    depth: usize,
) -> Result<(ValueId, Vec<u32>), Box<dyn Error>> {
    let mut shells: Vec<(RegionId, RegionId, ValueId)> = Vec::with_capacity(depth);
    for _ in 0..depth {
        let (eb, _) = b.create_region(RegionKind::GammaBranch, &[ParamSpec::new(f_bool())])?;
        let (_, c0) = b.emit_const(eb, ConstVal::Int(Int::zero()), f_int(), sp())?;
        b.set_region_results(eb, &[c0])?;
        let (tb, tps) = b.create_region(RegionKind::GammaBranch, &[ParamSpec::new(f_bool())])?;
        shells.push((eb, tb, tps[0]));
    }
    let mut gamma_nodes = Vec::with_capacity(depth);
    let mut top = None;
    for level in (0..depth).rev() {
        let (eb, tb, _) = shells[level];
        let (_, one) = b.emit_const(tb, ConstVal::Int(Int::one()), f_int(), sp())?;
        b.set_region_results(tb, &[one])?;
        let (parent_rid, p_cond) = if level == 0 {
            (root, cond)
        } else {
            (shells[level - 1].1, shells[level - 1].2)
        };
        let (gn, g) = b.emit_gamma(parent_rid, p_cond, &[p_cond], &[eb, tb], &[f_int()], sp())?;
        gamma_nodes.push(gn.0);
        if level == 0 {
            top = Some(g[0]);
        }
    }
    Ok((top.ok_or("empty chain")?, gamma_nodes))
}

/// Nested-`Gamma` depth `64 -> 512` for `replay_law_cert` (`DeadPruning` on all `d` levels).
fn build_nested_gamma_law_fixture(depth: usize) -> Result<VerifyFixture, Box<dyn Error>> {
    let mut interner = Interner::new();
    let f = interner.intern("nested_gamma_law");
    let mut b = ModuleBuilder::new();
    let (fid, root, ps) = b.begin_function(f, &[ParamSpec::new(f_bool())], true, sp())?;
    b.set_entry(fid);
    let (_, gamma_nodes) = emit_passive_gamma_chain(&mut b, root, ps[0], depth)?;
    let (_, ret) = b.emit_const(root, ConstVal::Int(Int::from(42)), f_int(), sp())?;
    b.set_region_results(root, &[ret])?;
    let before = b.finish();

    let mut a = ModuleBuilder::new();
    let (af, ar, _) = a.begin_function(f, &[ParamSpec::new(f_bool())], true, sp())?;
    a.set_entry(af);
    let (_, ret2) = a.emit_const(ar, ConstVal::Int(Int::from(42)), f_int(), sp())?;
    a.set_region_results(ar, &[ret2])?;
    single_step_fixture(
        before,
        a.finish(),
        interner,
        gamma_nodes,
        StepJustification::Law {
            law: AlgebraLawId::DeadPruning,
            side: None,
        },
    )
}

/// Nested-`Gamma` depth `64 -> 512` straddled by horizontal fusion for `verify_fusion_cert`.
fn build_nested_gamma_fuse_fixture(depth: usize) -> Result<VerifyFixture, Box<dyn Error>> {
    let mut interner = Interner::new();
    let f = interner.intern("nested_gamma_fuse");
    let mut b = ModuleBuilder::new();
    let (fid, root, ps) = b.begin_function(
        f,
        &[ParamSpec::new(f_bool()), ParamSpec::new(f_arr_int())],
        true,
        sp(),
    )?;
    b.set_entry(fid);
    let (g1, s1) = emit_sum_loop(&mut b, root, ps[1], 3)?;
    let (mid, _) = emit_passive_gamma_chain(&mut b, root, ps[0], depth)?;
    let (g2, s2) = emit_sum_loop(&mut b, root, ps[1], 5)?;
    let (_, p1) = b.emit_prim(root, PrimOp::Add, &[s1, s2], f_int(), sp())?;
    let (_, p2) = b.emit_prim(root, PrimOp::Add, &[p1, mid], f_int(), sp())?;
    b.set_region_results(root, &[p2])?;
    let before = b.finish();

    let mut a = ModuleBuilder::new();
    let (af, ar, aps) = a.begin_function(
        f,
        &[ParamSpec::new(f_bool()), ParamSpec::new(f_arr_int())],
        true,
        sp(),
    )?;
    a.set_entry(af);
    let (fg_n, fs1, fs2) = emit_fused_two_sum(&mut a, ar, aps[1], 3, 5)?;
    let (mid2, _) = emit_passive_gamma_chain(&mut a, ar, aps[0], depth)?;
    let (_, q1) = a.emit_prim(ar, PrimOp::Add, &[fs1, fs2], f_int(), sp())?;
    let (_, q2) = a.emit_prim(ar, PrimOp::Add, &[q1, mid2], f_int(), sp())?;
    a.set_region_results(ar, &[q2])?;
    single_step_fixture(
        before,
        a.finish(),
        interner,
        vec![g1.0, g2.0],
        StepJustification::Fusion(FusionCert {
            builder: BuilderKind::Merger,
            producers: vec![g1.0],
            consumers: vec![g2.0],
            fused: fg_n.0,
        }),
    )
}

/// True wide-`Theta` carried-slot replay (`k = 64 -> 512` slots in 2 adjacent lockstep loops).
fn build_true_wide_theta_slots_verify_fixture(k: usize) -> Result<VerifyFixture, Box<dyn Error>> {
    let mut interner = Interner::new();
    let f = interner.intern("verify_wide_theta_slots");
    let slot_specs: Vec<ParamSpec> = (0..=k).map(|_| ParamSpec::new(f_int())).collect();
    let out_facts: Vec<EdgeFact> = vec![f_int(); k + 1];

    let mut bb = ModuleBuilder::new();
    let (bf, br, _) = bb.begin_function(f, &[], true, sp())?;
    bb.set_entry(bf);
    let (_, bc0) = bb.emit_const(br, ConstVal::Int(Int::zero()), f_int(), sp())?;
    let init_b = vec![bc0; k + 1];
    let mut t_ids = Vec::with_capacity(2);
    let mut b_outs = Vec::with_capacity(2 * k);
    for loop_idx in 0..2 {
        let (tb, tp) = bb.create_region(RegionKind::ThetaBody, &slot_specs)?;
        let (_, one) = bb.emit_const(tb, ConstVal::Int(Int::one()), f_int(), sp())?;
        let (_, lim) = bb.emit_const(tb, ConstVal::Int(Int::from(6)), f_int(), sp())?;
        let (_, ni) = bb.emit_prim(tb, PrimOp::Add, &[tp[0], one], f_int(), sp())?;
        let rhs = if loop_idx == 0 { tp[0] } else { one };
        let (_, cont) = bb.emit_prim(tb, PrimOp::Lt, &[ni, lim], f_bool(), sp())?;
        let mut res = Vec::with_capacity(k + 2);
        res.push(cont);
        res.push(ni);
        for j in 0..k {
            res.push(
                bb.emit_prim(tb, PrimOp::Add, &[tp[1 + j], rhs], f_int(), sp())?
                    .1,
            );
        }
        bb.set_region_results(tb, &res)?;
        let (tn, outs) = bb.emit_theta(br, tb, &init_b, &out_facts, sp())?;
        t_ids.push(tn.0);
        b_outs.extend_from_slice(&outs[1..]);
    }
    let mut acc_b = bc0;
    for r in b_outs {
        acc_b = bb.emit_prim(br, PrimOp::Add, &[acc_b, r], f_int(), sp())?.1;
    }
    bb.set_region_results(br, &[acc_b])?;
    let before = bb.finish();

    let mut ab = ModuleBuilder::new();
    let (af, ar, _) = ab.begin_function(f, &[], true, sp())?;
    ab.set_entry(af);
    let (_, ac0) = ab.emit_const(ar, ConstVal::Int(Int::zero()), f_int(), sp())?;
    let f_specs: Vec<ParamSpec> = (0..=(2 * k)).map(|_| ParamSpec::new(f_int())).collect();
    let (fb, fp) = ab.create_region(RegionKind::ThetaBody, &f_specs)?;
    let mut f_res = Vec::with_capacity(2 * k + 2);
    for half in 0..2 {
        let (_, one) = ab.emit_const(fb, ConstVal::Int(Int::one()), f_int(), sp())?;
        let (_, lim) = ab.emit_const(fb, ConstVal::Int(Int::from(6)), f_int(), sp())?;
        let (_, ni) = ab.emit_prim(fb, PrimOp::Add, &[fp[0], one], f_int(), sp())?;
        let (_, cont) = ab.emit_prim(fb, PrimOp::Lt, &[ni, lim], f_bool(), sp())?;
        if half == 0 {
            f_res.extend([cont, ni]);
        }
        let (base, rhs) = if half == 0 { (1, fp[0]) } else { (1 + k, one) };
        for j in 0..k {
            f_res.push(
                ab.emit_prim(fb, PrimOp::Add, &[fp[base + j], rhs], f_int(), sp())?
                    .1,
            );
        }
    }
    ab.set_region_results(fb, &f_res)?;
    let (_, f_outs) = ab.emit_theta(
        ar,
        fb,
        &vec![ac0; 2 * k + 1],
        &vec![f_int(); 2 * k + 1],
        sp(),
    )?;
    let mut acc_a = ac0;
    for &r in &f_outs[1..] {
        acc_a = ab.emit_prim(ar, PrimOp::Add, &[acc_a, r], f_int(), sp())?.1;
    }
    ab.set_region_results(ar, &[acc_a])?;
    let after = ab.finish();

    single_step_fixture(
        before,
        after,
        interner,
        t_ids,
        StepJustification::Law {
            law: AlgebraLawId::FixFusion,
            side: None,
        },
    )
}

/// Large-`module.keypaths` Law 23 replay (`n = 256 -> 2048` keypaths, `n / 2` swapped pairs).
fn build_law23_large_keypaths_verify_fixture(
    n: usize,
) -> Result<PortVerifyFixture, Box<dyn Error>> {
    let mut interner = Interner::new();
    let f = interner.intern("verify_law23_keypaths");
    let port_sym = interner.intern("store");
    let root0 = OriginDescriptor::new(Some(interner.intern("root")), sp());
    let st_fact = EdgeFact::typed(ZirType::State(port_sym));
    let st_imp = EdgeFact {
        purity: Purity::Impure,
        ..st_fact.clone()
    };
    let build = |swapped: bool| -> Result<(ZirModule, Vec<u32>), Box<dyn Error>> {
        let mut b = ModuleBuilder::new();
        let (fid, rid, ps) = b.begin_function(
            f,
            &[ParamSpec::new(st_fact.clone()), ParamSpec::new(f_int())],
            true,
            sp(),
        )?;
        b.set_entry(fid);
        let pairs = n / 2;
        let mut keys = Vec::with_capacity(pairs);
        for p in 0..pairs {
            let (_, khi) = b.emit_const(
                rid,
                ConstVal::Int(Int::from((2 * p + 2) as i64)),
                f_int(),
                sp(),
            )?;
            let (_, klo) = b.emit_const(
                rid,
                ConstVal::Int(Int::from((2 * p + 1) as i64)),
                f_int(),
                sp(),
            )?;
            keys.push((khi, klo));
        }
        let mut matched = Vec::with_capacity(pairs * 2);
        let mut state = ps[0];
        for &(khi, klo) in &keys {
            let (first_k, second_k) = if swapped { (klo, khi) } else { (khi, klo) };
            let (p1n, s1) = b.emit_port_call(
                rid,
                port_sym,
                PortOp::Push,
                &[state, first_k],
                std::slice::from_ref(&st_imp),
                sp(),
            )?;
            let (p2n, s2) = b.emit_port_call(
                rid,
                port_sym,
                PortOp::Push,
                &[s1[0], second_k],
                std::slice::from_ref(&st_imp),
                sp(),
            )?;
            matched.push(p1n.0);
            matched.push(p2n.0);
            state = s2[0];
        }
        b.set_region_results(rid, &[state])?;
        let mut m = b.finish();
        for (p, &(khi, klo)) in keys.iter().enumerate() {
            for (v, rank) in [(khi, 2 * p), (klo, 2 * p + 1)] {
                m.keypaths.push(ValueKeyPath {
                    value: v,
                    source: Some(ps[1]),
                    transform: LineageTransform::Preserve,
                    keypath: KeyPath::from_steps(vec![KeyStep::Rank(rank as u64)]),
                    origin: root0,
                });
            }
        }
        Ok((m, matched))
    };
    let (before, matched) = build(false)?;
    let (after, _) = build(true)?;
    let mut ctx = LawReplayContext::strict();
    ctx.port_commutativity
        .insert(port_sym, PortCommutePolicy::Keypath);
    Ok(PortVerifyFixture {
        fx: single_step_fixture(
            before,
            after,
            interner,
            matched,
            StepJustification::Law {
                law: AlgebraLawId::PortCommutationBarrier,
                side: None,
            },
        )?,
        ctx,
    })
}

/// Nested horizontal candidate pairs across `depth` (`16 -> 128`) nested `Gamma` shells
/// exercising `replay_horiz.rs` (`ModuleHorizSummary`) at every nesting level.
fn build_nested_horiz_pairs_verify_fixture(depth: usize) -> Result<VerifyFixture, Box<dyn Error>> {
    let mut interner = Interner::new();
    let f = interner.intern("verify_nested_horiz_pairs");
    type HorizOut = (ZirModule, Vec<u32>, Vec<u32>, u32);
    let build = |fused: bool| -> Result<HorizOut, Box<dyn Error>> {
        let mut b = ModuleBuilder::new();
        let (fid, root, ps) = b.begin_function(
            f,
            &[ParamSpec::new(f_bool()), ParamSpec::new(f_arr_int())],
            true,
            sp(),
        )?;
        b.set_entry(fid);
        let mut shells = Vec::with_capacity(depth);
        for _ in 0..depth {
            let (eb, _) = b.create_region(
                RegionKind::GammaBranch,
                &[ParamSpec::new(f_bool()), ParamSpec::new(f_arr_int())],
            )?;
            let (_, c0) = b.emit_const(eb, ConstVal::Int(Int::zero()), f_int(), sp())?;
            b.set_region_results(eb, &[c0])?;
            let (tb, tps) = b.create_region(
                RegionKind::GammaBranch,
                &[ParamSpec::new(f_bool()), ParamSpec::new(f_arr_int())],
            )?;
            shells.push((eb, tb, tps));
        }
        let (mut prods, mut cons, mut last_fused) =
            (Vec::with_capacity(depth), Vec::with_capacity(depth), 0u32);
        let mut inner_res: Option<ValueId> = None;
        for level in (0..depth).rev() {
            let (_, tb, ref tps) = shells[level];
            let (k1, k2) = ((level as i64) + 1, (level as i64) + 2);
            let (s1, s2) = if fused {
                let (tn, fs1, fs2) = emit_fused_two_sum(&mut b, tb, tps[1], k1, k2)?;
                last_fused = tn.0;
                (fs1, fs2)
            } else {
                let (g1, v1) = emit_sum_loop(&mut b, tb, tps[1], k1)?;
                let (g2, v2) = emit_sum_loop(&mut b, tb, tps[1], k2)?;
                prods.push(g1.0);
                cons.push(g2.0);
                (v1, v2)
            };
            let (_, pair_sum) = b.emit_prim(tb, PrimOp::Add, &[s1, s2], f_int(), sp())?;
            let out = if let Some(cv) = inner_res {
                b.emit_prim(tb, PrimOp::Add, &[pair_sum, cv], f_int(), sp())?
                    .1
            } else {
                pair_sum
            };
            b.set_region_results(tb, &[out])?;
            let (parent_rid, p_cond, p_arr) = if level == 0 {
                (root, ps[0], ps[1])
            } else {
                (
                    shells[level - 1].1,
                    shells[level - 1].2[0],
                    shells[level - 1].2[1],
                )
            };
            let (eb_l, tb_l, _) = shells[level];
            let (_, g) = b.emit_gamma(
                parent_rid,
                p_cond,
                &[p_cond, p_arr],
                &[eb_l, tb_l],
                &[f_int()],
                sp(),
            )?;
            inner_res = Some(g[0]);
        }
        b.set_region_results(root, &[inner_res.ok_or("empty depth")?])?;
        Ok((b.finish(), prods, cons, last_fused))
    };
    let (before, prods, cons, _) = build(false)?;
    let (after, _, _, fused_tn) = build(true)?;
    let matched: Vec<u32> = prods.iter().chain(cons.iter()).copied().collect();
    single_step_fixture(
        before,
        after,
        interner,
        matched,
        StepJustification::Fusion(FusionCert {
            builder: BuilderKind::Merger,
            producers: prods,
            consumers: cons,
            fused: fused_tn,
        }),
    )
}

fn run_law_scaling(
    name: &'static str,
    small_n: usize,
    build: fn(usize) -> Result<VerifyFixture, Box<dyn Error>>,
) -> BenchRes {
    let rep = check_scaling(
        name,
        small_n,
        3,
        |n| build(n).unwrap_or_else(|_| std::process::abort()),
        |fx| {
            let r = replay_law_cert(
                &fx.before,
                &fx.after,
                &fx.cert,
                &fx.interner,
                &LawReplayContext::strict(),
            );
            assert!(r.is_ok(), "{name} replay_law_cert failed: {r:?}");
            black_box(r)
        },
    )?;
    assert_linear(&rep, BytesExpectation::MustAllocate)?;
    Ok(())
}

fn run_fuse_scaling(
    name: &'static str,
    small_n: usize,
    build: fn(usize) -> Result<VerifyFixture, Box<dyn Error>>,
) -> BenchRes {
    let rep = check_scaling(
        name,
        small_n,
        3,
        |n| build(n).unwrap_or_else(|_| std::process::abort()),
        |fx| {
            let r = verify_fusion_cert(
                &fx.before,
                &fx.after,
                &fx.cert,
                &fx.interner,
                &FuseCheckContext::strict(),
            );
            assert!(r.is_ok(), "{name} verify_fusion_cert failed: {r:?}");
            black_box(r)
        },
    )?;
    assert_linear(&rep, BytesExpectation::MustAllocate)?;
    Ok(())
}

#[test]
fn zed_verify_r3_hardware_pmu_scaling_1x_to_8x() -> BenchRes {
    // 1. Combined graph size n AND step count s scaled 1x -> 8x simultaneously:
    //    (n, s) = (128, 32) -> (1024, 256) for BOTH replay_law_cert & verify_combined_cert!
    run_law_scaling(
        "verify_replay_law_cert_combined_n_s_1x_to_8x",
        32,
        build_combined_n_s_fixture,
    )?;

    let rep_comb_ns = check_scaling(
        "verify_combined_cert_combined_n_s_1x_to_8x",
        32,
        3,
        |s| build_combined_n_s_fixture(s).unwrap_or_else(|_| std::process::abort()),
        |fx| {
            let r = verify_combined_cert(
                &fx.before,
                &fx.after,
                &fx.cert,
                &fx.interner,
                &CombinedReplayContext::strict(),
            );
            assert!(r.is_ok(), "verify_combined_cert failed: {r:?}");
            black_box(r)
        },
    )?;
    assert_linear(&rep_comb_ns, BytesExpectation::MustAllocate)?;

    // 1b. Multi-function Tier-1 Merkle scaling: (512 funcs, 32 steps) -> (4096 funcs, 256 steps).
    run_law_scaling(
        "verify_replay_law_cert_multifunc_tier1_512_to_4096",
        32,
        build_multifunc_tier1_fixture,
    )?;

    // 1c. True wide-Theta carried slots (k = 64 -> 512 slots in 2 adjacent lockstep loops).
    run_law_scaling(
        "verify_true_wide_theta_slots_64_to_512_fix_fusion",
        64,
        build_true_wide_theta_slots_verify_fixture,
    )?;

    // 1d. Large-module.keypaths Law 23 replay (n = 256 -> 2048 keypaths).
    let rep_keypaths = check_scaling(
        "verify_law23_large_keypaths_256_to_2048",
        256,
        3,
        |n| build_law23_large_keypaths_verify_fixture(n).unwrap_or_else(|_| std::process::abort()),
        |pfx| {
            let r = replay_law_cert(
                &pfx.fx.before,
                &pfx.fx.after,
                &pfx.fx.cert,
                &pfx.fx.interner,
                &pfx.ctx,
            );
            assert!(r.is_ok(), "Law 23 keypaths replay_law_cert failed: {r:?}");
            black_box(r)
        },
    )?;
    assert_linear(&rep_keypaths, BytesExpectation::MustAllocate)?;

    // 1e. Nested horizontal candidate pairs across 16 -> 128 nested Gamma shells (`replay_horiz.rs`).
    run_fuse_scaling(
        "verify_nested_horiz_pairs_16_to_128",
        16,
        build_nested_horiz_pairs_verify_fixture,
    )?;

    // 2. Nested-Gamma depth 64 -> 512 in replay_law_cert AND verify_fusion_cert.
    run_law_scaling(
        "verify_nested_gamma_depth_64_to_512_law_replay",
        64,
        build_nested_gamma_law_fixture,
    )?;
    run_fuse_scaling(
        "verify_nested_gamma_depth_64_to_512_fuse_check",
        64,
        build_nested_gamma_fuse_fixture,
    )?;

    // 3. Explicit quadratic negative control proving the PMU scaling check rejects O(n^2).
    let neg_res = check_scaling(
        "verify_r3_quadratic_negative_control",
        128,
        3,
        |n| n,
        |&n| {
            let mut acc = 0u64;
            for i in 0..n {
                for j in 0..n {
                    acc = acc.wrapping_add(black_box(i.wrapping_mul(j)) as u64);
                }
            }
            black_box(acc)
        },
    );
    assert!(
        matches!(neg_res, Err(BenchError::WorkLimitExceeded { .. })),
        "quadratic negative control must be rejected by PMU scaling check (got {neg_res:?})"
    );
    Ok(())
}
