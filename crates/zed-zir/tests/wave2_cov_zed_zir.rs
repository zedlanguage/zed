//! Wave 2 coverage tests for `zed-zir` (`ad_splice_kind.rs`, `ad_splice.rs`,
//! `ir.rs`, `linalg_ad_meta.rs`, `attached_plans.rs`, `ad_vjp/theta.rs`).

use zed_intern::Interner;
use zed_num::{CanonF64, Int};
use zed_span::Span;
use zed_zir::ad_splice::{
    compact_module_funcs, extract_func_subgraph, splice_func_from_module,
    splice_func_from_module_with_externs, splice_func_no_compact,
};
use zed_zir::ad_vjp::{VjpConfig, vjp_function};
use zed_zir::hash::alpha_hash_module;
use zed_zir::keypath::{KeyPath, KeyStep, LineageTransform, OriginDescriptor, ValueKeyPath};
use zed_zir::layout::{LayoutDim, LayoutSwizzle, SwizzleSpec, ZirLayout};
use zed_zir::linalg_ad_meta::{
    ZirAdKind, ZirAdSite, ZirLinalgOp, ZirLinalgTag, ZirStructuredKind, ad_helper_sym_seed,
};
use zed_zir::par_bool::ParBoolOp;
use zed_zir::par_fork::{
    DagChunkMeta, DagInputSource, DagScheduleEmitSpec, ForkMode, JoinMode, ParForkEmitSpec,
    WorkQuantum,
};
use zed_zir::patch::{
    DynamicPatchSpec, PatchDomainPrune, PatchOpKind, PatchPlan, PatchTargetKind, SplicePlan,
};
use zed_zir::stream_ir::StreamPlan;
use zed_zir::theta::{ThetaKeyOnlySplit, ThetaLoopKind, ThetaLoopPlan, ThetaStepCountSpec};
use zed_zir::tree_shake::{TreeShakeRoots, tree_shake_module};
use zed_zir::{
    AliasClass, ApplyTarget, COLL_PATCH_FLAG_MAY_UPDATE, ConstId, ConstVal, EdgeFact, ElseArm,
    FrameWindowPlan, FuncId, IdSpan, IntrinsicId, ModuleBuilder, NodeId, NodeKind, ParamSpec,
    PrimOp, RegionId, RegionKind, ValueId, ZirModule, ZirType, coll_patch_may_update,
    collect_metadata_value_deps, copy_attached_plans, copy_attached_plans_into_builder,
    validate_module,
};

type TestRes = Result<(), Box<dyn std::error::Error>>;

struct RichSpliceFixture {
    module: ZirModule,
    root_fid: FuncId,
    ext_fid: FuncId,
    extra_fid: FuncId,
    dag_fid: FuncId,
    const_nid: NodeId,
}

fn sp() -> Span {
    Span::synthetic()
}

fn int_fact() -> EdgeFact {
    EdgeFact::typed(ZirType::Int)
}

fn f64_fact() -> EdgeFact {
    EdgeFact::typed(ZirType::F64)
}

fn bool_fact() -> EdgeFact {
    EdgeFact::typed(ZirType::Bool)
}

fn build_rich_splice_source(
    interner: &mut Interner,
) -> Result<RichSpliceFixture, Box<dyn std::error::Error>> {
    let mut b = ModuleBuilder::new();
    let s_ext = interner.intern("ext_fn");
    let s_help = interner.intern("helper_fn");
    let s_extra = interner.intern("extra_fn");
    let s_root = interner.intern("root_fn");
    let s_dag = interner.intern("dag_fn");
    let s_atom = interner.intern("notFound");

    // ext_fn(x: int) -> int
    let (ext_rid, ext_ps) = b.create_region(RegionKind::Function, &[ParamSpec::new(int_fact())])?;
    b.set_region_results(ext_rid, &[ext_ps[0]])?;
    let ext_fid = b.add_function(s_ext, ext_rid, false, sp())?;

    // extra_fn(x: int) -> int (referenced by helper_fn)
    let (extra_rid, extra_ps) =
        b.create_region(RegionKind::Function, &[ParamSpec::new(int_fact())])?;
    b.set_region_results(extra_rid, &[extra_ps[0]])?;
    let extra_fid = b.add_function(s_extra, extra_rid, false, sp())?;

    // helper_fn(x: int) -> int (calls extra_fn, uses Const)
    let (help_rid, help_ps) =
        b.create_region(RegionKind::Function, &[ParamSpec::new(int_fact())])?;
    let (_, c1) = b.emit_const(help_rid, ConstVal::Int(Int::from(7)), int_fact(), sp())?;
    let (_, call_extra) = b.emit_apply(
        help_rid,
        ApplyTarget::Direct(extra_fid),
        &[help_ps[0]],
        &[int_fact()],
        sp(),
    )?;
    let (_, sum) = b.emit_prim(
        help_rid,
        PrimOp::Add,
        &[c1, call_extra[0]],
        int_fact(),
        sp(),
    )?;
    b.set_region_results(help_rid, &[sum])?;
    let help_fid = b.add_function(s_help, help_rid, false, sp())?;

    // root_fn(x: int) -> int containing: Const (reused), Apply Direct (help & ext), Lambda, Theta,
    // Gamma, ParBool, ParFork, ElseHandle (with arm + default_arm), AliasClass::Region(in & out)
    let mut p_fact = int_fact();
    p_fact.alias = AliasClass::Region(help_rid);
    let (root_rid, root_ps) = b.create_region(RegionKind::Function, &[ParamSpec::new(p_fact)])?;
    let (const_nid, c_a) = b.emit_const(root_rid, ConstVal::Int(Int::from(1)), int_fact(), sp())?;
    // Reuse same ConstId via NodeKind::Const
    let (_, c_dup) = b.emit_node(
        root_rid,
        NodeKind::Const(ConstId(0)),
        &[],
        &[int_fact()],
        sp(),
    )?;

    let (_, r_help) = b.emit_apply(
        root_rid,
        ApplyTarget::Direct(help_fid),
        &[root_ps[0]],
        &[int_fact()],
        sp(),
    )?;
    let (_, r_ext) = b.emit_apply(
        root_rid,
        ApplyTarget::Direct(ext_fid),
        &[r_help[0]],
        &[int_fact()],
        sp(),
    )?;

    // Lambda
    let (lam_rid, lam_ps) = b.create_region(RegionKind::Lambda, &[ParamSpec::new(int_fact())])?;
    b.set_region_results(lam_rid, &[lam_ps[0]])?;
    let lam_fact = EdgeFact::typed(ZirType::Function {
        params: vec![ZirType::Int],
        results: vec![ZirType::Int],
    });
    let (_, _lam_v) = b.emit_lambda(root_rid, lam_rid, 1, 1, &[], lam_fact, sp())?;

    // Theta
    let (th_rid, th_ps) = b.create_region(RegionKind::ThetaBody, &[ParamSpec::new(int_fact())])?;
    let (_, c_false) = b.emit_const(th_rid, ConstVal::Bool(false), bool_fact(), sp())?;
    b.set_region_results(th_rid, &[c_false, th_ps[0]])?;
    let (_, th_outs) = b.emit_theta(root_rid, th_rid, &[r_ext[0]], &[int_fact()], sp())?;

    // Gamma
    let (gb0, gb0_ps) = b.create_region(RegionKind::GammaBranch, &[ParamSpec::new(int_fact())])?;
    b.set_region_results(gb0, &[gb0_ps[0]])?;
    let (gb1, gb1_ps) = b.create_region(RegionKind::GammaBranch, &[ParamSpec::new(int_fact())])?;
    b.set_region_results(gb1, &[gb1_ps[0]])?;
    let (_, pred) = b.emit_const(root_rid, ConstVal::Bool(true), bool_fact(), sp())?;
    let (_, g_outs) = b.emit_gamma(
        root_rid,
        pred,
        &[th_outs[0]],
        &[gb0, gb1],
        &[int_fact()],
        sp(),
    )?;

    // ParBool
    let (pb0, _) = b.create_region(RegionKind::ParBoolBranch, &[])?;
    let (_, pb0_t) = b.emit_const(pb0, ConstVal::Bool(true), bool_fact(), sp())?;
    b.set_region_results(pb0, &[pb0_t])?;
    let (pb1, _) = b.create_region(RegionKind::ParBoolBranch, &[])?;
    let (_, pb1_t) = b.emit_const(pb1, ConstVal::Bool(true), bool_fact(), sp())?;
    b.set_region_results(pb1, &[pb1_t])?;
    let (_, _pb_out) = b.emit_par_bool(
        root_rid,
        ParBoolOp::And,
        false,
        &[],
        &[pb0, pb1],
        bool_fact(),
        sp(),
    )?;

    // ParFork
    let (pf0, pf0_ps) =
        b.create_region(RegionKind::ParForkBranch, &[ParamSpec::new(int_fact())])?;
    b.set_region_results(pf0, &[pf0_ps[0]])?;
    let (pf1, pf1_ps) =
        b.create_region(RegionKind::ParForkBranch, &[ParamSpec::new(int_fact())])?;
    b.set_region_results(pf1, &[pf1_ps[0]])?;
    let (_, pf_outs) = b.emit_par_fork(
        root_rid,
        ParForkEmitSpec {
            join_mode: JoinMode::All,
            fork_mode: ForkMode::Inline,
            spec_arm_mask: 0,
            guard: None,
            forwarded_inputs: &[g_outs[0]],
            branches: &[pf0, pf1],
            branch_quanta: vec![
                WorkQuantum::constant(1, 1, 0),
                WorkQuantum::constant(1, 1, 0),
            ],
            out_facts: &[int_fact(), int_fact()],
            spec_mem_headroom_pct: 0,
            cryptosafe: false,
        },
        sp(),
    )?;

    // ElseHandle with arm + default_arm
    let (eb, eb_ps) = b.create_region(RegionKind::ElseBody, &[ParamSpec::new(int_fact())])?;
    b.set_region_results(eb, &[eb_ps[0]])?;
    let (ea, ea_ps) = b.create_region(RegionKind::ElseHandler, &[ParamSpec::new(int_fact())])?;
    b.set_region_results(ea, &[ea_ps[0]])?;
    let (ed, ed_ps) = b.create_region(RegionKind::ElseHandler, &[ParamSpec::new(int_fact())])?;
    b.set_region_results(ed, &[ed_ps[0]])?;
    let mut out_f = int_fact();
    out_f.alias = AliasClass::Region(RegionId(9999)); // out-of-subgraph alias -> Unknown!
    let (_, eh_outs) = b.emit_else_handle(
        root_rid,
        eb,
        &[ElseArm {
            atom: s_atom,
            handler: ea,
        }],
        Some(ed),
        &[pf_outs[0]],
        &[out_f],
        sp(),
    )?;
    let (_, fin) = b.emit_prim(root_rid, PrimOp::Add, &[eh_outs[0], c_a], int_fact(), sp())?;
    let (_, fin2) = b.emit_prim(root_rid, PrimOp::Add, &[fin, c_dup[0]], int_fact(), sp())?;
    b.set_region_results(root_rid, &[fin2])?;
    let root_fid = b.add_function(s_root, root_rid, true, sp())?;
    b.set_entry(root_fid);

    // dag_fn with DagSchedule (should fail splicing with InvalidAttachedPlan!)
    let (dag_rid, dag_ps) = b.create_region(RegionKind::Function, &[ParamSpec::new(int_fact())])?;
    let (dc0, dc0_ps) = b.create_region(RegionKind::DagChunk, &[ParamSpec::new(int_fact())])?;
    b.set_region_results(dc0, &[dc0_ps[0]])?;
    let (dc1, dc1_ps) = b.create_region(RegionKind::DagChunk, &[ParamSpec::new(int_fact())])?;
    b.set_region_results(dc1, &[dc1_ps[0]])?;
    let (_, d_outs) = b.emit_dag_schedule(
        dag_rid,
        DagScheduleEmitSpec {
            fork_mode: ForkMode::Inline,
            guard: None,
            outer_inputs: &[dag_ps[0]],
            chunks: vec![
                DagChunkMeta {
                    region: dc0,
                    quantum: WorkQuantum::constant(1, 1, 0),
                    heft_rank: 1,
                    lpt_rank: 1,
                    heft_lane: 0,
                    input_sources: vec![DagInputSource::OuterInput(0)],
                    result_count: 1,
                },
                DagChunkMeta {
                    region: dc1,
                    quantum: WorkQuantum::constant(1, 1, 0),
                    heft_rank: 1,
                    lpt_rank: 1,
                    heft_lane: 1,
                    input_sources: vec![DagInputSource::OuterInput(0)],
                    result_count: 1,
                },
            ],
            edges: vec![],
            output_sources: vec![(0, 0)],
            out_facts: &[int_fact()],
        },
        sp(),
    )?;
    b.set_region_results(dag_rid, &[d_outs[0]])?;
    let dag_fid = b.add_function(s_dag, dag_rid, false, sp())?;

    Ok(RichSpliceFixture {
        module: b.finish(),
        root_fid,
        ext_fid,
        extra_fid,
        dag_fid,
        const_nid,
    })
}

#[test]
fn ad_splice_and_splice_kind_full_paths_and_errors() -> TestRes {
    let mut interner = Interner::new();
    let RichSpliceFixture {
        module: src,
        root_fid,
        ext_fid,
        extra_fid,
        dag_fid,
        const_nid,
    } = build_rich_splice_source(&mut interner)?;

    // 1. extract_func_subgraph (with & without extra_roots + out-of-bounds error)
    let (ex1, ex_root) = extract_func_subgraph(&src, root_fid, &[extra_fid])?;
    assert_eq!(ex1.entry, Some(ex_root));
    assert!(!ex1.nodes.is_empty());
    let (ex2, _) = extract_func_subgraph(&src, ext_fid, &[])?;
    assert_eq!(ex2.funcs.len(), 1);
    validate_module(&ex2)?;
    assert!(extract_func_subgraph(&src, FuncId(999), &[]).is_err());

    // 2. splice_func_from_module & splice_func_from_module_with_externs & splice_func_no_compact
    let mut dst_b = ModuleBuilder::new();
    let s_target = interner.intern("dst_root");
    let s_host_ext = interner.intern("host_ext");
    let (dr, dp) = dst_b.create_region(RegionKind::Function, &[ParamSpec::new(int_fact())])?;
    dst_b.set_region_results(dr, &[dp[0]])?;
    let dst_fid = dst_b.add_function(s_target, dr, true, sp())?;
    let (er, ep) = dst_b.create_region(RegionKind::Function, &[ParamSpec::new(int_fact())])?;
    dst_b.set_region_results(er, &[ep[0]])?;
    let host_ext_fid = dst_b.add_function(s_host_ext, er, false, sp())?;
    dst_b.set_entry(dst_fid);
    let mut dst = dst_b.finish();

    splice_func_from_module_with_externs(
        &mut dst,
        dst_fid,
        &src,
        root_fid,
        &[(ext_fid, host_ext_fid)],
    )?;
    // Re-splice without externs (hits ad_helper_sym_seed with existing synthetic helpers!)
    let mut dst2 = dst.clone();
    splice_func_from_module(&mut dst2, dst_fid, &src, root_fid)?;
    assert!(dst2.funcs.len() >= dst.funcs.len());

    // 3. DagSchedule rejection in map_spliced_kind + OOB target/source func
    assert!(splice_func_no_compact(&mut dst, dst_fid, &src, dag_fid, &[]).is_err());
    assert!(splice_func_no_compact(&mut dst, FuncId(999), &src, root_fid, &[]).is_err());
    assert!(splice_func_no_compact(&mut dst, dst_fid, &src, FuncId(999), &[]).is_err());

    // 4. Error paths on corrupted source modules (OOB region, node, value, const, pool spans)
    let ext_body = src.funcs.get(ext_fid).ok_or("ext")?.body;
    let mut bad_reg = src.clone();
    bad_reg.funcs.get_mut(ext_fid).ok_or("ext")?.body = RegionId(999);
    assert!(extract_func_subgraph(&bad_reg, ext_fid, &[]).is_err());

    let mut bad_node = src.clone();
    bad_node
        .regions
        .get_mut(ext_body)
        .ok_or("reg")?
        .nodes
        .push(NodeId(999));
    assert!(extract_func_subgraph(&bad_node, ext_fid, &[]).is_err());

    let mut bad_val = src.clone();
    bad_val
        .regions
        .get_mut(ext_body)
        .ok_or("reg")?
        .params
        .push(ValueId(999));
    assert!(extract_func_subgraph(&bad_val, ext_fid, &[]).is_err());

    let mut bad_const = src.clone();
    bad_const.nodes.get_mut(const_nid).ok_or("cn")?.kind = NodeKind::Const(ConstId(999));
    assert!(extract_func_subgraph(&bad_const, root_fid, &[]).is_err());

    let mut bad_rpool = src.clone();
    bad_rpool.region_pool.clear();
    assert!(extract_func_subgraph(&bad_rpool, root_fid, &[]).is_err());

    let mut bad_epool = src.clone();
    bad_epool.else_arm_pool.clear();
    assert!(extract_func_subgraph(&bad_epool, root_fid, &[]).is_err());

    // Duplicate region reference in Gamma ([gb0, gb0]) -> hits !seen_regions.insert(rid) in ad_splice.rs:238!
    let mut dup_b = ModuleBuilder::new();
    let (dr2, dp2) = dup_b.create_region(RegionKind::Function, &[ParamSpec::new(int_fact())])?;
    let (gdup, gdup_p) =
        dup_b.create_region(RegionKind::GammaBranch, &[ParamSpec::new(int_fact())])?;
    dup_b.set_region_results(gdup, &[gdup_p[0]])?;
    let (_, gpred) = dup_b.emit_const(dr2, ConstVal::Bool(true), bool_fact(), sp())?;
    let (gnid, gouts) =
        dup_b.emit_gamma(dr2, gpred, &[dp2[0]], &[gdup, gdup], &[int_fact()], sp())?;
    dup_b.set_region_results(dr2, &[gouts[0]])?;
    let dfid = dup_b.add_function(interner.intern("dup_gamma"), dr2, true, sp())?;
    let dup_m = dup_b.finish();
    let (dup_ex, _) = extract_func_subgraph(&dup_m, dfid, &[])?;
    assert_eq!(dup_ex.funcs.len(), 1);

    // Unmapped ValueId in node inputs & outputs -> hits copy_mapped_pool oob closure (ad_splice_kind.rs:20)
    // and ad_splice.rs:405 / 411!
    let mut bad_in = dup_m.clone();
    let in_start = bad_in.nodes.get(gnid).ok_or("gn")?.inputs.start as usize;
    bad_in.value_pool[in_start] = ValueId(999);
    assert!(extract_func_subgraph(&bad_in, dfid, &[]).is_err());

    let mut bad_out = dup_m.clone();
    let out_start = bad_out.nodes.get(gnid).ok_or("gn")?.outputs.start as usize;
    bad_out.value_pool[out_start] = ValueId(999);
    assert!(extract_func_subgraph(&bad_out, dfid, &[]).is_err());

    // Direct call to out-of-bounds FuncId -> hits ad_splice.rs:229!
    let mut bad_call = dup_m;
    bad_call.nodes.get_mut(gnid).ok_or("gn")?.kind = NodeKind::Apply {
        target: ApplyTarget::Direct(FuncId(999)),
    };
    assert!(extract_func_subgraph(&bad_call, dfid, &[]).is_err());

    compact_module_funcs(&mut dst)?;
    Ok(())
}

#[test]
fn ir_linalg_ad_meta_and_attached_plans_full_coverage() -> TestRes {
    let mut interner = Interner::new();
    let s_dim = interner.intern("dimensionMismatch");
    let s_sing = interner.intern("singularMatrix");
    let s_f = interner.intern("f");
    let s_g = interner.intern("g");

    let mut b = ModuleBuilder::new();
    let (r0, p0) = b.create_region(RegionKind::Function, &[ParamSpec::new(int_fact())])?;
    let (_, c_clear) = b.emit_const(r0, ConstVal::Int(Int::from(0)), int_fact(), sp())?;
    let (_, c_set) = b.emit_const(
        r0,
        ConstVal::Int(Int::from(i64::from(COLL_PATCH_FLAG_MAY_UPDATE))),
        int_fact(),
        sp(),
    )?;
    let (_, add_v) = b.emit_prim(r0, PrimOp::Add, &[p0[0], c_clear], int_fact(), sp())?;
    b.set_region_results(r0, &[add_v])?;
    let f0 = b.add_function(s_f, r0, true, sp())?;
    b.set_entry(f0);

    let (r1, p1) = b.create_region(RegionKind::Function, &[ParamSpec::new(int_fact())])?;
    b.set_region_results(r1, &[p1[0]])?;
    let f1 = b.add_function(s_g, r1, true, sp())?;

    // Dead function so tree_shake_module performs real compaction -> hits remap_linalg_ad_metadata!
    let (r_dead, p_dead) = b.create_region(RegionKind::Function, &[ParamSpec::new(int_fact())])?;
    b.set_region_results(r_dead, &[p_dead[0]])?;
    let f_dead = b.add_function(interner.intern("dead_fn"), r_dead, false, sp())?;

    // ir.rs gaps: record_memoized (x2 for dedup), record_intrinsic, keypaths, IdSpan
    b.record_memoized(f0);
    b.record_memoized(f0);
    b.record_intrinsic(f0, IntrinsicId::BitPopcount);
    b.attach_keypath(ValueKeyPath {
        value: add_v,
        source: Some(c_clear),
        transform: LineageTransform::Preserve,
        keypath: KeyPath::root().child(KeyStep::DynamicKey(p0[0])),
        origin: OriginDescriptor::new(Some(s_f), sp()),
    })?;

    // linalg_ad_meta.rs: ALL 11 ZirLinalgOp variants + ALL 4 ZirStructuredKind + ALL 7 ZirAdKind + swizzle + layout!
    let sw = LayoutSwizzle::from_spec(SwizzleSpec::new(2, 0, 2, 4)?)?;
    let lay = ZirLayout::row_major(
        &[
            LayoutDim::Static(Int::from(4)),
            LayoutDim::Static(Int::from(4)),
        ],
        &[None, None],
    )?
    .with_swizzle(sw.clone());
    let linalg_ops = vec![
        ZirLinalgOp::MatmulDense {
            m: Some(4),
            k: Some(4),
            n: Some(4),
            swizzle: Some(sw),
        },
        ZirLinalgOp::MatmulBatched {
            batch: Some(2),
            m: Some(3),
            k: Some(4),
            n: Some(5),
        },
        ZirLinalgOp::MatmulStructured {
            kind: ZirStructuredKind::Diagonal,
            n: Some(4),
            rhs_cols: Some(2),
        },
        ZirLinalgOp::MatmulStructured {
            kind: ZirStructuredKind::UpperTriangular,
            n: None,
            rhs_cols: None,
        },
        ZirLinalgOp::MatmulStructured {
            kind: ZirStructuredKind::LowerTriangular,
            n: Some(3),
            rhs_cols: None,
        },
        ZirLinalgOp::MatmulStructured {
            kind: ZirStructuredKind::Symmetric,
            n: Some(3),
            rhs_cols: Some(3),
        },
        ZirLinalgOp::MatvecDense {
            m: Some(4),
            k: Some(4),
        },
        ZirLinalgOp::MatvecStructured {
            kind: ZirStructuredKind::Symmetric,
            n: Some(4),
        },
        ZirLinalgOp::Dot { k: Some(8) },
        ZirLinalgOp::Outer {
            m: Some(3),
            n: Some(4),
        },
        ZirLinalgOp::Cross3,
        ZirLinalgOp::Cross7,
        ZirLinalgOp::Solve,
        ZirLinalgOp::Inv,
    ];
    for (i, op) in linalg_ops.into_iter().enumerate() {
        b.record_linalg_tag(ZirLinalgTag {
            func: if i % 2 == 0 { f0 } else { f1 },
            op,
            layout: if i == 0 { Some(lay.clone()) } else { None },
            dim_mismatch_atom: s_dim,
            singular_atom: s_sing,
        });
    }
    let ad_kinds = [
        ZirAdKind::Jvp,
        ZirAdKind::Vjp,
        ZirAdKind::Grad,
        ZirAdKind::Hvp,
        ZirAdKind::SymDiff,
        ZirAdKind::SymSimplify,
        ZirAdKind::SymExpand,
    ];
    for (i, kind) in ad_kinds.into_iter().enumerate() {
        b.record_ad_site(ZirAdSite {
            func: f1,
            primal_func: if i == 6 { f_dead } else { f0 },
            kind,
            axis: i,
            use_reals: i % 2 == 0,
            kinks_zero: i % 2 == 1,
            checkpoints: (i == 0).then_some(4),
            steps: (i == 0).then_some(16),
            lowered: i != 0,
        });
    }

    // attached_plans.rs: attach all 5 plan types (with static + dynamic specs!)
    b.attach_theta_plan(ThetaLoopPlan::new(
        ThetaLoopKind::GenLoop,
        vec![],
        vec![],
        vec![],
        vec![],
        ThetaStepCountSpec::ExactConst(4),
        None,
        ThetaKeyOnlySplit {
            enabled: false,
            key_only_slots: vec![],
            cryptosafe_padded_bound: None,
        },
        false,
        None,
        sp(),
        &interner,
    ));
    b.attach_frame_plan(FrameWindowPlan::new(
        vec![],
        ThetaStepCountSpec::ExactConst(4),
        None,
        false,
        vec![],
        sp(),
        &interner,
    )?);
    b.attach_stream_plan(StreamPlan {
        stages: vec![],
        outputs: vec![],
    });
    let dyn_spec_full = DynamicPatchSpec {
        delta_src: p0[0],
        update_lambda: Some(f1),
        base_version_edge: Some(c_clear),
        post_version_edge: Some(add_v),
        max_dynamic_edits: Some(16),
        may_contain_insert: true,
        may_contain_delete: true,
        may_contain_update: true,
        keys_statically_in_domain: false,
    };
    let dyn_spec_bare = DynamicPatchSpec {
        delta_src: p0[0],
        update_lambda: None,
        base_version_edge: None,
        post_version_edge: None,
        max_dynamic_edits: None,
        may_contain_insert: false,
        may_contain_delete: false,
        may_contain_update: false,
        keys_statically_in_domain: true,
    };
    let dyn_prune_map = PatchDomainPrune {
        may_emit_exists: true,
        may_emit_missing: true,
        may_emit_oob: false,
    };
    let dyn_prune_arr = PatchDomainPrune {
        may_emit_exists: false,
        may_emit_missing: false,
        may_emit_oob: true,
    };
    let static_patch = PatchPlan::new(
        PatchOpKind::Patch,
        PatchTargetKind::Map,
        ZirType::Int,
        ZirType::Int,
        None,
        PatchDomainPrune::pruned_all(),
        vec![],
        None,
        sp(),
        &interner,
    );
    let dyn_patch_base = PatchPlan::new(
        PatchOpKind::Patch,
        PatchTargetKind::Map,
        ZirType::Int,
        ZirType::Int,
        None,
        dyn_prune_map,
        vec![],
        None,
        sp(),
        &interner,
    );
    b.attach_patch_plan(static_patch);
    b.attach_patch_plan(
        dyn_patch_base
            .clone()
            .with_dynamic_delta(dyn_spec_full, &interner),
    );
    b.attach_patch_plan(dyn_patch_base.with_dynamic_delta(dyn_spec_bare, &interner));

    let static_splice = SplicePlan::new(
        PatchTargetKind::RankArray,
        ZirType::Int,
        ZirType::Int,
        Some(8),
        PatchDomainPrune::pruned_all(),
        vec![],
        None,
        sp(),
        &interner,
    );
    let dyn_splice_base = SplicePlan::new(
        PatchTargetKind::RankArray,
        ZirType::Int,
        ZirType::Int,
        Some(8),
        dyn_prune_arr,
        vec![],
        None,
        sp(),
        &interner,
    );
    b.attach_splice_plan(static_splice);
    b.attach_splice_plan(
        dyn_splice_base
            .clone()
            .with_dynamic_delta(dyn_spec_full, &interner),
    );
    b.attach_splice_plan(dyn_splice_base.with_dynamic_delta(dyn_spec_bare, &interner));

    let mut m = b.finish();
    assert!(m.keypath_of(add_v).is_some());
    assert_eq!(m.intrinsic_of(f0), Some(IntrinsicId::BitPopcount));
    assert!(m.linalg_tag_of(f0).is_some());
    assert!(m.has_pending_ad_sites());
    assert!(m.is_memoized_func(f0));
    assert!(IdSpan::new(10, 5).checked_range(12).is_none());
    assert!(IdSpan::EMPTY.is_empty());
    assert_eq!(IdSpan::new(0, 3).len(), 3);

    // coll_patch_may_update all branches!
    assert!(coll_patch_may_update(&m, &[p0[0], p0[0]]));
    assert!(coll_patch_may_update(&m, &[p0[0], p0[0], p0[0]]));
    assert!(!coll_patch_may_update(&m, &[p0[0], p0[0], c_clear]));
    assert!(coll_patch_may_update(&m, &[p0[0], p0[0], c_set]));
    assert!(coll_patch_may_update(&m, &[p0[0], p0[0], add_v]));

    // collect_metadata_value_deps + copy_attached_plans + copy_attached_plans_into_builder
    let mut deps = Vec::new();
    collect_metadata_value_deps(&m, &mut deps);
    assert!(!deps.is_empty());

    let mut dst_m = ZirModule::new();
    copy_attached_plans(&m, &mut dst_m, Some, Some);
    assert_eq!(dst_m.patch_plans.len(), 3);
    assert_eq!(dst_m.splice_plans.len(), 3);
    // Remap returning None drops dynamic specs cleanly!
    let mut dst_drop = ZirModule::new();
    copy_attached_plans(&m, &mut dst_drop, |_| None, |_| None);
    assert_eq!(dst_drop.patch_plans.len(), 1);
    let mut dst_drop_fn = ZirModule::new();
    copy_attached_plans(&m, &mut dst_drop_fn, Some, |_| None);
    assert_eq!(dst_drop_fn.patch_plans.len(), 2);

    let mut b2 = ModuleBuilder::new();
    copy_attached_plans_into_builder(&m, &mut b2, Some, Some);
    b2.copy_linalg_ad_metadata(&m, &[f0, f1]);
    b2.copy_linalg_ad_metadata(&m, &[f0, f1]); // dedup hit!

    // alpha_hash_module + validate_module + tree_shake_module
    validate_module(&m)?;
    let _dig = alpha_hash_module(&m, &interner)?;
    let (shaken, _) = tree_shake_module(&m, &TreeShakeRoots::Explicit(vec![f0, f1]))?;
    assert!(shaken.is_memoized_func(FuncId(0)));
    assert!(!shaken.linalg_tags.is_empty());
    assert!(!shaken.ad_sites.is_empty());
    let _ = ad_helper_sym_seed(&m);

    // Invalid FuncOutOfBounds in validate_linalg_ad_metadata
    m.linalg_tags.push(ZirLinalgTag {
        func: FuncId(999),
        op: ZirLinalgOp::Inv,
        layout: None,
        dim_mismatch_atom: s_dim,
        singular_atom: s_sing,
    });
    assert!(validate_module(&m).is_err());
    m.linalg_tags.pop();
    m.ad_sites.push(ZirAdSite {
        func: FuncId(999),
        primal_func: f0,
        kind: ZirAdKind::Grad,
        axis: 0,
        use_reals: false,
        kinks_zero: false,
        checkpoints: None,
        steps: None,
        lowered: true,
    });
    assert!(validate_module(&m).is_err());
    Ok(())
}

#[test]
fn ad_vjp_theta_discrete_fn_type_and_malformed_body() -> TestRes {
    let mut interner = Interner::new();
    let s_nd = interner.intern("notDifferentiable");
    let s_fn = interner.intern("discrete_fn_theta");

    // Discrete Theta carrying ONLY `int` state (so `any_diff == false` -> enters `fwd_theta_discrete`)
    // whose body creates a `(f64) -> f64` Lambda so `region_needs_vjp_fn_types == true`!
    // -> executes `translate_theta_discrete_fwd` (lines 198, 205-209, 228, 243-258 of ad_vjp/theta.rs)!
    let fn_ty = ZirType::Function {
        params: vec![ZirType::F64],
        results: vec![ZirType::F64],
    };
    let fn_fact = EdgeFact::typed(fn_ty);

    let mut b = ModuleBuilder::new();
    let (body_r, params) = b.create_region(
        RegionKind::Function,
        &[ParamSpec::new(f64_fact()), ParamSpec::new(int_fact())],
    )?;
    let (th_r, th_ps) = b.create_region(RegionKind::ThetaBody, &[ParamSpec::new(int_fact())])?;
    let (lam_r, lam_ps) = b.create_region(RegionKind::Lambda, &[ParamSpec::new(f64_fact())])?;
    b.set_region_results(lam_r, &[lam_ps[0]])?;
    let (_, lam_v) = b.emit_lambda(th_r, lam_r, 1, 1, &[], fn_fact, sp())?;
    let (_, c_one) = b.emit_const(th_r, ConstVal::F64(CanonF64::new(1.0)), f64_fact(), sp())?;
    let (_, _applied) = b.emit_apply(
        th_r,
        ApplyTarget::Indirect,
        &[lam_v, c_one],
        &[f64_fact()],
        sp(),
    )?;
    let (_, c_false) = b.emit_const(th_r, ConstVal::Bool(false), bool_fact(), sp())?;
    b.set_region_results(th_r, &[c_false, th_ps[0]])?;
    let (_, th_outs) = b.emit_theta(body_r, th_r, &[params[1]], &[int_fact()], sp())?;
    let (_, _unused_n) = b.emit_prim(
        body_r,
        PrimOp::Add,
        &[th_outs[0], th_outs[0]],
        int_fact(),
        sp(),
    )?;
    let (_, sq) = b.emit_prim(
        body_r,
        PrimOp::Mul,
        &[params[0], params[0]],
        f64_fact(),
        sp(),
    )?;
    b.set_region_results(body_r, &[sq])?;
    let fid = b.add_function(s_fn, body_r, true, sp())?;
    b.set_entry(fid);
    let m = b.finish();
    validate_module(&m)?;
    let vjp_res = vjp_function(&m, fid, &VjpConfig::strict_ieee(s_nd))?;
    validate_module(&vjp_res.module)?;

    // Malformed differentiable Theta with 0 results -> hits `Theta body missing continue predicate`!
    let mut bm = ModuleBuilder::new();
    let (mr, mp) = bm.create_region(RegionKind::Function, &[ParamSpec::new(f64_fact())])?;
    let (tr, _tp) = bm.create_region(RegionKind::ThetaBody, &[ParamSpec::new(f64_fact())])?;
    // Leave `tr` results empty!
    let (_, touts) = bm.emit_theta(mr, tr, &[mp[0]], &[f64_fact()], sp())?;
    bm.set_region_results(mr, &[touts[0]])?;
    let mfid = bm.add_function(interner.intern("bad_theta"), mr, true, sp())?;
    let bad_m = bm.finish();
    assert!(vjp_function(&bad_m, mfid, &VjpConfig::strict_ieee(s_nd)).is_err());
    Ok(())
}
