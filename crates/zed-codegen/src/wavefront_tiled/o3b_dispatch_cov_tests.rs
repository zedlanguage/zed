//! Targeted unit tests sealing `>= 95.0%` R/F/L coverage on
//! `wavefront_tiled/{dispatch,extract,family_ir}.rs` and `ssa_vec_backends.rs`.

#![forbid(unsafe_code)]

use zed_hash::Digest;
use zed_intern::Interner;
use zed_num::Int;
use zed_rt::{RtContext, plan_wavefront_hyperplane};
use zed_span::{SourceMap, Span};
use zed_zir::{
    ConstVal, DdgEdgeRank, EdgeFact, ModuleBuilder, ModuleRcPlan, ParamSpec, PrimOp, RegionKind,
    ValueDdgRank, ValueId, VersionRank, ZirModule, ZirType, plan_module_rc,
};

use crate::proof_opts::analyze_module_opts;
use crate::ssa_vec_backends::BackendKernelBundle;
use crate::wavefront_tiled::extract::extract_wavefront_2d_families;
use crate::wavefront_tiled::unswitch::WavefrontTileInputSpec;
use crate::wavefront_tiled::{WavefrontDispatchPolicy, WavefrontTiled2DPlan};
use crate::{
    AtomTable, BodyBinOp, BodyInst, JitConfig, JitModule, LoopBodyKind, LoopBodyProgram, OptLevel,
    compute_loop_body_digest,
};

const STACK_LIMIT: u32 = 1 << 16;

fn elab(tag: &str, src: &str) -> (Interner, ZirModule, ModuleRcPlan) {
    let mut sm = SourceMap::new();
    let fid = sm
        .add_file(format!("{tag}.zed"), src.to_owned())
        .expect("add");
    let mut it = Interner::new();
    let (p, r, t) = zed_check::check_module_source(fid, src, &mut it);
    assert!(
        p.errors.is_empty() && !r.has_errors() && !t.has_errors(),
        "{tag}: check failed: p={:?} r={} t={}",
        p.errors,
        r.has_errors(),
        t.has_errors()
    );
    let u = zed_check::elaborate_unit_checked(&p.arena, &p.top_decls, &r, &t, &it).expect("elab");
    (it, u.module, u.rc_plan)
}

fn eval_jit_int(
    zir: &ZirModule,
    rc: &ModuleRcPlan,
    it: &mut Interner,
    pe: bool,
    bundle: Option<&BackendKernelBundle>,
) -> i64 {
    let cfg = JitConfig {
        opt_level: if pe { OptLevel::Speed } else { OptLevel::Fast },
        enable_proof_opts: pe,
        atoms: AtomTable::from_interner(it),
    };
    let jit = match bundle {
        Some(b) => JitModule::compile_with_backends(zir, rc, cfg, b).expect("jit+bundle"),
        None => JitModule::compile(zir, rc, cfg).expect("jit"),
    };
    let mut ctx = RtContext::new(STACK_LIMIT);
    let w = jit.call_entry_owned(&mut ctx).expect("run");
    let v = w.as_raw_word().as_int().expect("int");
    ctx.heap.release(w).expect("release");
    assert_eq!(ctx.heap.live_objects(), 0);
    v
}

fn build_zero_based_wf_zir() -> (Interner, ZirModule, ModuleRcPlan) {
    let sp = Span::synthetic();
    let mut it = Interner::new();
    let mut b = ModuleBuilder::new();
    let int_f = EdgeFact::typed(ZirType::Int);
    let bool_f = EdgeFact::typed(ZirType::Bool);
    let arr_f = EdgeFact::typed(ZirType::Array(Box::new(ZirType::Int)));
    let (p_i, p_a) = (ParamSpec::new(int_f.clone()), ParamSpec::new(arr_f.clone()));

    let (fid, root, _) = b
        .begin_function(it.intern("main"), &[], true, sp)
        .expect("fn");
    b.set_entry(fid);
    let (_, c0) = b
        .emit_const(root, ConstVal::Int(Int::from(0)), int_f.clone(), sp)
        .expect("c0");
    let (_, c1) = b
        .emit_const(root, ConstVal::Int(Int::from(1)), int_f.clone(), sp)
        .expect("c1");
    let (_, c2) = b
        .emit_const(root, ConstVal::Int(Int::from(2)), int_f.clone(), sp)
        .expect("c2");
    let (_, c4) = b
        .emit_const(root, ConstVal::Int(Int::from(4)), int_f.clone(), sp)
        .expect("c4");
    let (_, row0) = b
        .emit_prim(
            root,
            PrimOp::ArrayMake,
            &[c0, c0, c0, c0, c0],
            arr_f.clone(),
            sp,
        )
        .expect("row0");
    let (_, cur0) = b
        .emit_prim(
            root,
            PrimOp::ArrayMake,
            &[c0, c0, c0, c0, c0],
            arr_f.clone(),
            sp,
        )
        .expect("cur0");

    let (ob, ops) = b
        .create_region(
            RegionKind::ThetaBody,
            &[p_i.clone(), p_a.clone(), p_a.clone()],
        )
        .expect("ob");
    let (ib, ips) = b
        .create_region(RegionKind::ThetaBody, &[p_i.clone(), p_a.clone()])
        .expect("ib");

    // Inner gamma: if j == 0 { i + 2 } else { prev[j] + 1 }
    let (_, j_eq0) = b
        .emit_prim(ib, PrimOp::Eq, &[ips[0], c0], bool_f.clone(), sp)
        .expect("jeq0");
    let (gt_j, _) = b.create_region(RegionKind::GammaBranch, &[]).expect("gtj");
    let (_, col0_v) = b
        .emit_prim(gt_j, PrimOp::Add, &[ops[0], c2], int_f.clone(), sp)
        .expect("c0v");
    b.set_region_results(gt_j, &[col0_v]).expect("gtjr");
    let (gf_j, _) = b.create_region(RegionKind::GammaBranch, &[]).expect("gfj");
    let (_, up_v) = b
        .emit_prim(gf_j, PrimOp::ArrayGet, &[ops[1], ips[0]], int_f.clone(), sp)
        .expect("up");
    let (_, cell_v) = b
        .emit_prim(gf_j, PrimOp::Add, &[up_v, c1], int_f.clone(), sp)
        .expect("cell");
    b.set_region_results(gf_j, &[cell_v]).expect("gfjr");

    // Outer gamma: if i == 0 { j + 2 } else { inner_gamma }
    let (_, i_eq0) = b
        .emit_prim(ib, PrimOp::Eq, &[ops[0], c0], bool_f.clone(), sp)
        .expect("ieq0");
    let (gt_i, _) = b.create_region(RegionKind::GammaBranch, &[]).expect("gti");
    let (_, row0_v) = b
        .emit_prim(gt_i, PrimOp::Add, &[ips[0], c2], int_f.clone(), sp)
        .expect("r0v");
    b.set_region_results(gt_i, &[row0_v]).expect("gtir");
    let (gf_i, _) = b.create_region(RegionKind::GammaBranch, &[]).expect("gfi");
    let (_, gj_outs) = b
        .emit_gamma(
            gf_i,
            j_eq0,
            &[],
            &[gf_j, gt_j],
            std::slice::from_ref(&int_f),
            sp,
        )
        .expect("gj");
    b.set_region_results(gf_i, &[gj_outs[0]]).expect("gfir");
    let (_, gi_outs) = b
        .emit_gamma(
            ib,
            i_eq0,
            &[],
            &[gf_i, gt_i],
            std::slice::from_ref(&int_f),
            sp,
        )
        .expect("gi");

    let (_, pj_next) = b
        .emit_prim(ib, PrimOp::Add, &[ips[0], c1], int_f.clone(), sp)
        .expect("jn");
    let (_, cj_v) = b
        .emit_prim(ib, PrimOp::Le, &[pj_next, c4], bool_f.clone(), sp)
        .expect("cj");
    let (_, set_v) = b
        .emit_prim(
            ib,
            PrimOp::ArraySet,
            &[ips[1], ips[0], gi_outs[0]],
            arr_f.clone(),
            sp,
        )
        .expect("set");
    b.set_region_results(ib, &[cj_v, pj_next, set_v])
        .expect("ibr");

    let (_, pi_next) = b
        .emit_prim(ob, PrimOp::Add, &[ops[0], c1], int_f.clone(), sp)
        .expect("in");
    let (_, ci_v) = b
        .emit_prim(ob, PrimOp::Le, &[pi_next, c4], bool_f.clone(), sp)
        .expect("ci");
    let (_, in_outs) = b
        .emit_theta(ob, ib, &[c0, ops[2]], &[int_f.clone(), arr_f.clone()], sp)
        .expect("in_th");
    b.set_region_results(ob, &[ci_v, pi_next, in_outs[1], ops[1]])
        .expect("obr");

    let (_, o_outs) = b
        .emit_theta(
            root,
            ob,
            &[c0, row0, cur0],
            &[int_f.clone(), arr_f.clone(), arr_f],
            sp,
        )
        .expect("o_th");
    let (_, res) = b
        .emit_prim(root, PrimOp::ArrayGet, &[o_outs[1], c4], int_f, sp)
        .expect("res");
    b.set_region_results(root, &[res]).expect("rr");

    let mut zir = b.finish();
    for idx in 0..zir.values.len() {
        zir.ddg_ranks.push(ValueDdgRank {
            value: ValueId(idx as u32),
            version_rank: VersionRank::new(0, idx as u64),
            edge_rank: DdgEdgeRank::Tier3Hyperplane { schedule_id: 1 },
            source: None,
        });
    }
    let rc = plan_module_rc(&zir).expect("rc");
    (it, zir, rc)
}

const BYTES_LAST_COL_SRC: &str = r#"
local lev_bytes_last_col(
  a: Bytes,
  b: Bytes,
  m: int[0..=1000],
  n: int[0..=1000],
  bonus: int[0..=5],
) -> int {
  d[i in 1..=m][j in 1..=n] = {
    base = min(
      min(d[i - 1][j] + 1, d[i][j - 1] + 1),
      d[i - 1][j - 1]
        + (if (a[i - 1] else #outOfBounds -> 0) == (b[j - 1] else #outOfBounds -> 0) then bonus else 1),
    );
    if i <= 1 || j <= 1 then base + 1 else base
  }
    with d[0][j in 0..=n] = j,
    d[i in 1..=m][0] = i;
  (d[m][n] else #notFound -> 0) + (d[1][n] else #notFound -> 0)
}
main() -> int {
  a = Bytes(65, 67, 71, 84, 65, 67, 71, 84);
  b = Bytes(67, 71, 84, 65, 67, 71, 84, 65);
  lev_bytes_last_col(a, b, 8, 8, 0)
}
"#;

#[test]
fn dispatch_zero_based_row0_guard_and_extras_parity() {
    let (mut it, zir, rc) = build_zero_based_wf_zir();
    let opt = analyze_module_opts(&zir, &rc, true);
    let fams = extract_wavefront_2d_families(&zir, &opt);
    assert_eq!(fams.len(), 1, "expected 1 zero-based wavefront family");
    assert!(fams[0].row0_body.is_some());
    let fast = eval_jit_int(&zir, &rc, &mut it, false, None);
    let speed = eval_jit_int(&zir, &rc, &mut it, true, None);
    assert_eq!(fast, speed);
    assert_eq!(speed, 10);
    assert_eq!(WavefrontTileInputSpec::default().extra_count, 0);
}

#[test]
fn dispatch_bytes_u8_and_needs_last_col_parity() {
    let (mut it, zir, rc) = elab("wf_bytes_last_col_cov", BYTES_LAST_COL_SRC);
    let opt = analyze_module_opts(&zir, &rc, true);
    let fams = extract_wavefront_2d_families(&zir, &opt);
    assert_eq!(fams.len(), 1, "expected 1 bytes+last_col wavefront family");
    assert!(fams[0].needs_last_col);
    let fast = eval_jit_int(&zir, &rc, &mut it, false, None);
    let speed = eval_jit_int(&zir, &rc, &mut it, true, None);
    assert_eq!(fast, speed);
}

#[test]
fn dispatch_explicit_bundle_plan_and_error_propagation() {
    let (mut it, zir, _rc) = elab("wf_bundle_cov", "main() -> int { 7 }");
    let rc = plan_module_rc(&zir).expect("rc");
    let mut insts: Vec<BodyInst> = (0..7).map(BodyInst::Param).collect();
    insts.push(BodyInst::Bin(BodyBinOp::Add, 2, 3));
    let digest =
        compute_loop_body_digest(LoopBodyKind::Wavefront2D, 7, &insts, 7, false, Digest::ZERO);
    let body = LoopBodyProgram {
        kind: LoopBodyKind::Wavefront2D,
        param_count: 7,
        insts,
        result_slot: 7,
        has_guard_fail: false,
        module_alpha_digest: Digest::ZERO,
        digest,
    };
    let schedule = plan_wavefront_hyperplane(&[1, 1], &[&[1, 0], &[0, 1], &[1, 1]]).expect("hp");
    let good_plan = WavefrontTiled2DPlan {
        symbol: "zed_wf_explicit_cov".to_owned(),
        schedule,
        body: Some(body),
        policy: WavefrontDispatchPolicy::default(),
        static_dims: None,
    };
    let mut good = BackendKernelBundle::default();
    good.wavefront_tiled_plans.push(good_plan.clone());
    assert_eq!(eval_jit_int(&zir, &rc, &mut it, true, Some(&good)), 7);

    let mut bad = BackendKernelBundle::default();
    let mut bad_plan = good_plan;
    if let Some(ref mut b) = bad_plan.body {
        b.result_slot = 999;
    }
    bad.wavefront_tiled_plans.push(bad_plan);
    let cfg = JitConfig {
        opt_level: OptLevel::Speed,
        enable_proof_opts: true,
        atoms: AtomTable::from_interner(&mut it),
    };
    assert!(JitModule::compile_with_backends(&zir, &rc, cfg, &bad).is_err());
}

#[test]
fn unswitch_preserves_live_guard_and_elides_dead_boundary_guard() {
    use crate::loop_gen_body::BodyBinOp;
    use crate::wavefront_tiled::unswitch_wavefront_2d_interior_body;

    // Params: 0=ca, 1=cb, 2=up, 3=left, 4=diag, 5=r, 6=c.
    // Includes a dead boundary guard (r <= 1 -> fail_on_true) AND a live interior guard (ca == 99).
    let insts = vec![
        BodyInst::Param(0),                 // 0: ca
        BodyInst::Param(4),                 // 1: diag
        BodyInst::Param(5),                 // 2: r
        BodyInst::ConstInt(1),              // 3: 1
        BodyInst::ConstInt(99),             // 4: 99
        BodyInst::Bin(BodyBinOp::Le, 2, 3), // 5: r <= 1 (always false on interior r >= 2)
        BodyInst::GuardFail {
            cond: 5,
            fail_on_true: true,
            atom_id: 11,
        }, // 6: dead on interior
        BodyInst::Bin(BodyBinOp::Eq, 0, 4), // 7: ca == 99 (live on interior!)
        BodyInst::GuardFail {
            cond: 7,
            fail_on_true: true,
            atom_id: 22,
        }, // 8: MUST survive unswitching
        BodyInst::Bin(BodyBinOp::Add, 1, 3), // 9: diag + 1
    ];
    let digest =
        compute_loop_body_digest(LoopBodyKind::Wavefront2D, 7, &insts, 9, true, Digest::ZERO);
    let body = LoopBodyProgram {
        kind: LoopBodyKind::Wavefront2D,
        param_count: 7,
        insts,
        result_slot: 9,
        has_guard_fail: true,
        module_alpha_digest: Digest::ZERO,
        digest,
    };
    let plan = unswitch_wavefront_2d_interior_body(&body);
    let int_body = plan.interior_body.expect("dead boundary guard elided");
    assert!(int_body.has_guard_fail, "live interior GuardFail erased");
    let live_atoms: Vec<u32> = int_body
        .insts
        .iter()
        .filter_map(|i| match *i {
            BodyInst::GuardFail { atom_id, .. } => Some(atom_id),
            _ => None,
        })
        .collect();
    assert_eq!(live_atoms, vec![22]);
    assert!(int_body.validate_structural().is_ok());

    // Dead-guard-only body (no Select elimination, only boundary GuardFail elision).
    let insts2 = vec![
        BodyInst::Param(4),
        BodyInst::Param(5),
        BodyInst::ConstInt(1),
        BodyInst::Bin(BodyBinOp::Ge, 1, 2), // r >= 1 (always true on interior)
        BodyInst::GuardFail {
            cond: 3,
            fail_on_true: false,
            atom_id: 33,
        },
        BodyInst::Bin(BodyBinOp::Add, 0, 2),
    ];
    let d2 = compute_loop_body_digest(LoopBodyKind::Wavefront2D, 7, &insts2, 5, true, Digest::ZERO);
    let body2 = LoopBodyProgram {
        kind: LoopBodyKind::Wavefront2D,
        param_count: 7,
        insts: insts2,
        result_slot: 5,
        has_guard_fail: true,
        module_alpha_digest: Digest::ZERO,
        digest: d2,
    };
    let plan2 = unswitch_wavefront_2d_interior_body(&body2);
    let int2 = plan2.interior_body.expect("boundary guard elided");
    assert!(!int2.has_guard_fail);
}
