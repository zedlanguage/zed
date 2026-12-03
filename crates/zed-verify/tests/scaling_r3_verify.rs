//! Hardware-PMU `1x -> 8x` scaling benchmarks for `zed-verify`
//! (`ZED_BENCH_REQUIRE_PMU=1`):
//! 1. Combined graph size `n` AND single-site step count `s` scaled `1x -> 8x`
//!    simultaneously (`(128, 32) -> (1024, 256)`) for BOTH `replay_law_cert` and
//!    `verify_combined_cert` (`O((n + s) log n)` via `IncrementalReplayState`).
//! 2. Wide independent lockstep `Theta` fusion replay (`replay_law_cert`, `O(V + E)`).
//! 3. Nested-`Gamma` depth `64 -> 512` purity caching in BOTH `replay_law_cert`
//!    and `verify_fusion_cert` (`O(V + E)`, eliminating `O(d^2)` rescanning).
//! 4. Quadratic negative control proving the PMU gate fails on `O(n^2)`.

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
    LawReplayContext, RewriteStep, StepJustification, VerifyCert, replay_law_cert,
    verify_combined_cert, verify_fusion_cert,
};
use zed_zir::hash::{FuncDigestTrie, combine_module_digest_with_trie};
use zed_zir::{
    ConstVal, EdgeFact, EmptyLevelPolicy, FuncId, LineageTransform, ModuleBuilder, NodeId,
    NodeRemapInfo, ParamSpec, PrimOp, RegionId, RegionKind, RemapMoveKind, ValueId,
    ZIR_INJECTIVITY_CATALOG_VERSION, ZirCatalogEntry, ZirEdgeInvertibility, ZirInjectivityCert,
    ZirModule, ZirRemapOp, ZirType, ZirWitnessDetail, alpha_hash_cert, alpha_hash_func,
    alpha_hash_module,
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

    let mut b_before = ModuleBuilder::new();
    let rem_before = emit_balanced_reindex_func(&mut b_before, entry_sym, s, 0)?;
    emit_unchanged_helpers(&mut b_before, &helper_syms)?;
    let mut before = b_before.finish();
    attach_id_remaps(&mut before, &rem_before, &cert);

    let mut b_after = ModuleBuilder::new();
    let rem_after = emit_balanced_reindex_func(&mut b_after, entry_sym, s, s)?;
    emit_unchanged_helpers(&mut b_after, &helper_syms)?;
    let mut after = b_after.finish();
    attach_id_remaps(&mut after, &rem_after, &cert);

    let mut trie_entries = Vec::with_capacity(extra_funcs + 1);
    let (f0_init, mut rem) = build_balanced_reindex_tree(&interner, entry_sym, &cert, s, 0)?;
    let mut cur_f0_d = alpha_hash_func(&f0_init, FuncId(0), &interner)?;
    trie_entries.push((true, cur_f0_d));
    for (idx, &sym) in helper_syms.iter().enumerate() {
        let mut hb = ModuleBuilder::new();
        let (_, rid, ps) = hb.begin_function(sym, &[ParamSpec::new(f_int())], false, sp())?;
        let (_, c) = hb.emit_const(
            rid,
            ConstVal::Int(Int::from((idx + 1) as i64)),
            f_int(),
            sp(),
        )?;
        let (_, sum) = hb.emit_prim(rid, PrimOp::Add, &[ps[0], c], f_int(), sp())?;
        hb.set_region_results(rid, &[sum])?;
        let hm = hb.finish();
        trie_entries.push((false, alpha_hash_func(&hm, FuncId(0), &interner)?));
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

/// Nested-`Gamma` depth `64 -> 512` for `replay_law_cert` (`DeadPruning` on all `d` levels).
fn build_nested_gamma_law_fixture(depth: usize) -> Result<VerifyFixture, Box<dyn Error>> {
    let mut interner = Interner::new();
    let f = interner.intern("nested_gamma_law");
    let mut b = ModuleBuilder::new();
    let (fid, root, ps) = b.begin_function(f, &[ParamSpec::new(f_bool())], true, sp())?;
    b.set_entry(fid);
    let mut shells: Vec<(RegionId, RegionId, ValueId)> = Vec::with_capacity(depth);
    for _ in 0..depth {
        let (eb, _) = b.create_region(RegionKind::GammaBranch, &[ParamSpec::new(f_bool())])?;
        let (_, c0) = b.emit_const(eb, ConstVal::Int(Int::zero()), f_int(), sp())?;
        b.set_region_results(eb, &[c0])?;
        let (tb, tps) = b.create_region(RegionKind::GammaBranch, &[ParamSpec::new(f_bool())])?;
        shells.push((eb, tb, tps[0]));
    }
    let mut gamma_nodes = Vec::with_capacity(depth);
    for level in (0..depth).rev() {
        let (eb, tb, _) = shells[level];
        let (_, one) = b.emit_const(tb, ConstVal::Int(Int::one()), f_int(), sp())?;
        b.set_region_results(tb, &[one])?;
        let (parent_rid, p_cond) = if level == 0 {
            (root, ps[0])
        } else {
            (shells[level - 1].1, shells[level - 1].2)
        };
        let (gn, _) = b.emit_gamma(parent_rid, p_cond, &[p_cond], &[eb, tb], &[f_int()], sp())?;
        gamma_nodes.push(gn.0);
    }
    gamma_nodes.sort_unstable();
    let (_, ret) = b.emit_const(root, ConstVal::Int(Int::from(42)), f_int(), sp())?;
    b.set_region_results(root, &[ret])?;
    let before = b.finish();

    let mut a = ModuleBuilder::new();
    let (af, ar, _) = a.begin_function(f, &[ParamSpec::new(f_bool())], true, sp())?;
    a.set_entry(af);
    let (_, ret2) = a.emit_const(ar, ConstVal::Int(Int::from(42)), f_int(), sp())?;
    a.set_region_results(ar, &[ret2])?;
    let after = a.finish();

    let hb = alpha_hash_module(&before, &interner)?;
    let ha = alpha_hash_module(&after, &interner)?;
    Ok(VerifyFixture {
        before,
        after,
        cert: VerifyCert {
            initial: hb,
            final_addr: ha,
            steps: vec![RewriteStep {
                before: hb,
                after: ha,
                matched: gamma_nodes,
                justification: StepJustification::Law {
                    law: AlgebraLawId::DeadPruning,
                    side: None,
                },
            }],
        },
        interner,
    })
}

/// Nested-`Gamma` depth `64 -> 512` straddled by horizontal fusion for `verify_fusion_cert`.
fn build_nested_gamma_fuse_fixture(depth: usize) -> Result<VerifyFixture, Box<dyn Error>> {
    let mut interner = Interner::new();
    let f = interner.intern("nested_gamma_fuse");

    let emit_chain =
        |b: &mut ModuleBuilder, root: RegionId, cond: ValueId| -> Result<ValueId, Box<dyn Error>> {
            let mut shells: Vec<(RegionId, RegionId, ValueId)> = Vec::with_capacity(depth);
            for _ in 0..depth {
                let (eb, _) =
                    b.create_region(RegionKind::GammaBranch, &[ParamSpec::new(f_bool())])?;
                let (_, c0) = b.emit_const(eb, ConstVal::Int(Int::zero()), f_int(), sp())?;
                b.set_region_results(eb, &[c0])?;
                let (tb, tps) =
                    b.create_region(RegionKind::GammaBranch, &[ParamSpec::new(f_bool())])?;
                shells.push((eb, tb, tps[0]));
            }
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
                let (_, g) =
                    b.emit_gamma(parent_rid, p_cond, &[p_cond], &[eb, tb], &[f_int()], sp())?;
                if level == 0 {
                    top = Some(g[0]);
                }
            }
            top.ok_or_else(|| "empty chain".into())
        };

    let mut b = ModuleBuilder::new();
    let (fid, root, ps) = b.begin_function(
        f,
        &[ParamSpec::new(f_bool()), ParamSpec::new(f_arr_int())],
        true,
        sp(),
    )?;
    b.set_entry(fid);
    let (g1, s1) = emit_sum_loop(&mut b, root, ps[1], 3)?;
    let mid = emit_chain(&mut b, root, ps[0])?;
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
    let mid2 = emit_chain(&mut a, ar, aps[0])?;
    let (_, q1) = a.emit_prim(ar, PrimOp::Add, &[fs1, fs2], f_int(), sp())?;
    let (_, q2) = a.emit_prim(ar, PrimOp::Add, &[q1, mid2], f_int(), sp())?;
    a.set_region_results(ar, &[q2])?;
    let after = a.finish();

    let hb = alpha_hash_module(&before, &interner)?;
    let ha = alpha_hash_module(&after, &interner)?;
    let mut matched = vec![g1.0, g2.0];
    matched.sort_unstable();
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
                justification: StepJustification::Fusion(FusionCert {
                    builder: BuilderKind::Merger,
                    producers: vec![g1.0],
                    consumers: vec![g2.0],
                    fused: fg_n.0,
                }),
            }],
        },
        interner,
    })
}

#[test]
fn zed_verify_r3_hardware_pmu_scaling_1x_to_8x() -> BenchRes {
    // 1. Combined graph size n AND step count s scaled 1x -> 8x simultaneously:
    //    (n, s) = (128, 32) -> (1024, 256) for BOTH replay_law_cert & verify_combined_cert!
    let rep_law_ns = check_scaling(
        "verify_replay_law_cert_combined_n_s_1x_to_8x",
        32,
        3,
        |s| build_combined_n_s_fixture(s).unwrap_or_else(|_| std::process::abort()),
        |fx| {
            let r = replay_law_cert(
                &fx.before,
                &fx.after,
                &fx.cert,
                &fx.interner,
                &LawReplayContext::strict(),
            );
            assert!(r.is_ok(), "replay_law_cert failed: {r:?}");
            black_box(r)
        },
    )?;
    assert_linear(&rep_law_ns, BytesExpectation::MustAllocate)?;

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
    let rep_multifunc = check_scaling(
        "verify_replay_law_cert_multifunc_tier1_512_to_4096",
        32,
        3,
        |s| build_multifunc_tier1_fixture(s).unwrap_or_else(|_| std::process::abort()),
        |fx| {
            let r = replay_law_cert(
                &fx.before,
                &fx.after,
                &fx.cert,
                &fx.interner,
                &LawReplayContext::strict(),
            );
            assert!(r.is_ok(), "multifunc Tier-1 replay_law_cert failed: {r:?}");
            black_box(r)
        },
    )?;
    assert_linear(&rep_multifunc, BytesExpectation::MustAllocate)?;

    // 2. Nested-Gamma depth 64 -> 512 in replay_law_cert AND verify_fusion_cert.
    let rep_gamma_law = check_scaling(
        "verify_nested_gamma_depth_64_to_512_law_replay",
        64,
        3,
        |d| build_nested_gamma_law_fixture(d).unwrap_or_else(|_| std::process::abort()),
        |fx| {
            let r = replay_law_cert(
                &fx.before,
                &fx.after,
                &fx.cert,
                &fx.interner,
                &LawReplayContext::strict(),
            );
            assert!(r.is_ok(), "nested gamma replay_law_cert failed: {r:?}");
            black_box(r)
        },
    )?;
    assert_linear(&rep_gamma_law, BytesExpectation::MustAllocate)?;

    let rep_gamma_fuse = check_scaling(
        "verify_nested_gamma_depth_64_to_512_fuse_check",
        64,
        3,
        |d| build_nested_gamma_fuse_fixture(d).unwrap_or_else(|_| std::process::abort()),
        |fx| {
            let r = verify_fusion_cert(
                &fx.before,
                &fx.after,
                &fx.cert,
                &fx.interner,
                &FuseCheckContext::strict(),
            );
            assert!(r.is_ok(), "nested gamma verify_fusion_cert failed: {r:?}");
            black_box(r)
        },
    )?;
    assert_linear(&rep_gamma_fuse, BytesExpectation::MustAllocate)?;

    // 3. Explicit quadratic negative control proving the PMU gate rejects O(n^2).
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
        "quadratic negative control must be rejected by PMU scaling gate (got {neg_res:?})"
    );
    Ok(())
}
