//! Lightweight `O(V + E)` per-function optimization summary extraction (`A2`).
//!
//! Computes deterministic per-function [`OptStats`] (Perceus reuse sites,
//! contified lambdas, self-tail-calls lowered, elided bounds checks, and
//! unboxed scalars) without invoking Cranelift machine-code emission.

use zed_intern::SymId;
use zed_span::Span;
use zed_zir::{ModuleRcPlan, NodeKind, RegionId, ZirModule};

use crate::CodegenError;
use crate::abi_map::ValRepr;
use crate::proof_opts::{ModuleOptPlan, OptStats, analyze_module_opts};
use crate::tail_call::tail_borrow::TailBorrowPlan;
use crate::tail_call::{analyze_func_tail_calls_with_plan, prepare_module_for_codegen};

/// Per-function optimization summary paired with its declaration span (`A2`).
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct FuncOptSummary {
    /// Interned top-level function name.
    pub name: SymId,
    /// Function declaration source span.
    pub span: Span,
    /// Per-function optimization counters.
    pub stats: OptStats,
}

/// Computes module-wide and per-function optimization counters in pure `O(V + E)`
/// time without invoking Cranelift machine-code emission (used by `A2` remarks).
pub fn summarize_func_opt_stats(
    zir: &ZirModule,
    rc: &ModuleRcPlan,
    enable_proof_opts: bool,
) -> Result<(OptStats, Vec<FuncOptSummary>), CodegenError> {
    let prepared = prepare_module_for_codegen(zir, rc)?;
    let p_zir = prepared.zir();
    let p_rc = prepared.rc();
    let mut opt_plan = analyze_module_opts(p_zir, p_rc, enable_proof_opts);
    opt_plan.stats.contified_lambdas = prepared.contify_stats().lambdas_contified;

    let tail_borrow = TailBorrowPlan::build(p_zir, p_rc);
    let mut funcs = Vec::with_capacity(p_zir.funcs.len());
    let mut total_tails = 0usize;
    for (fid, fdef) in p_zir.funcs.iter_enumerated() {
        let tail_plan = analyze_func_tail_calls_with_plan(
            p_zir,
            p_rc,
            &opt_plan,
            &tail_borrow,
            None,
            fid,
            fdef.body,
        );
        let tails = tail_plan.tail_call_count();
        total_tails += tails;
        let mut stats = collect_func_region_stats(p_zir, &opt_plan, fdef.body, tails);
        stats.contified_lambdas = prepared.contified_for_func(fid);
        funcs.push(FuncOptSummary {
            name: fdef.name,
            span: fdef.span,
            stats,
        });
    }
    opt_plan.stats.tail_calls_lowered = total_tails;
    Ok((opt_plan.stats, funcs))
}

pub(crate) fn collect_func_region_stats(
    zir: &ZirModule,
    opt: &ModuleOptPlan,
    root: RegionId,
    tail_calls_lowered: usize,
) -> OptStats {
    let mut stats = OptStats {
        tail_calls_lowered,
        ..OptStats::default()
    };
    let mut visited = vec![false; zir.regions.len()];
    let mut stack = vec![root];
    while let Some(rid) = stack.pop() {
        if visited.get(rid.0 as usize).copied().unwrap_or(true) {
            continue;
        }
        visited[rid.0 as usize] = true;
        if let Some(region) = zir.regions.get(rid) {
            for &vid in &region.params {
                stats.unboxed_scalars += usize::from(opt.repr(vid) != ValRepr::BoxedWord);
            }
            for &nid in &region.nodes {
                let info = opt.node(nid);
                stats.reuse_sites += usize::from(info.reuse_from.is_some());
                stats.elided_bounds_checks += usize::from(info.elide_bounds);
                stats.elided_div_zero_checks += usize::from(info.elide_div_zero);
                stats.elided_overflow_checks += usize::from(info.elide_overflow);
                stats.const_folded += usize::from(info.const_fold.is_some());
                stats.eliminated_branches += usize::from(info.static_gamma_branch.is_some());
                stats.dce_eliminated += usize::from(info.is_dead);
                stats.lvn_eliminated += usize::from(info.cse_alias.is_some());
                for &vid in zir.node_outputs(nid).unwrap_or(&[]) {
                    stats.unboxed_scalars += usize::from(opt.repr(vid) != ValRepr::BoxedWord);
                }
                if let Some(node) = zir.nodes.get(nid) {
                    push_child_regions(zir, node.kind, &mut stack);
                }
            }
        }
    }
    stats
}

fn push_child_regions(zir: &ZirModule, kind: NodeKind, stack: &mut Vec<RegionId>) {
    match kind {
        NodeKind::Gamma { branches }
        | NodeKind::ParBool { branches, .. }
        | NodeKind::ParFork { branches, .. }
        | NodeKind::DagSchedule {
            chunks: branches, ..
        } => {
            stack.extend_from_slice(zir.gamma_branches(branches).unwrap_or(&[]));
        }
        NodeKind::Theta { body } | NodeKind::Lambda { body, .. } => stack.push(body),
        NodeKind::ElseHandle {
            body,
            arms,
            default_arm,
        } => {
            stack.push(body);
            for arm in zir.else_arms(arms).unwrap_or(&[]) {
                stack.push(arm.handler);
            }
            stack.extend(default_arm);
        }
        _ => {}
    }
}

#[cfg(test)]
mod c3_internal_cov_tests {
    use zed_intern::Interner;
    use zed_span::Span;
    use zed_zir::{
        ConstVal, DomainSummary, EdgeFact, IntrinsicId, ModuleBuilder, ModuleRcPlan, ParamSpec,
        PrimOp, RegionId, RegionKind, TargetArch, ZirType,
    };

    #[test]
    fn c3_internal_opt_dwarf_and_extractor_edges() {
        let mut intr = Interner::new();
        let sp = Span::synthetic();
        let rc_empty = ModuleRcPlan::default();
        let pi = EdgeFact::typed(ZirType::Int).with_domain(DomainSummary::bottom());

        // proof_fold: bottom int domain fits machine word without i128 bounds
        let mut b = ModuleBuilder::new();
        let (f0, r0, ps) = b
            .begin_function(
                intr.intern("pf_bot"),
                &[ParamSpec::new(pi.clone())],
                true,
                sp,
            )
            .unwrap();
        let (_, c1) = b
            .emit_const(r0, ConstVal::Int(1i64.into()), pi.clone(), sp)
            .unwrap();
        let (_, sum) = b
            .emit_prim(r0, PrimOp::Add, &[ps[0], c1], pi.clone(), sp)
            .unwrap();
        b.set_region_results(r0, &[sum]).unwrap();
        b.set_entry(f0);
        let z = b.finish();
        let opt = crate::analyze_module_opts(&z, &rc_empty, true);
        assert!(opt.enabled);

        // loop_gen_body_extract: overflow const, bad region, bad node, 0-result region
        let mut bl = ModuleBuilder::new();
        let (f_ov, r_ov, _) = bl.begin_function(intr.intern("ov"), &[], true, sp).unwrap();
        let big: zed_num::Int = (1i128 << 100).into();
        let (_, c_ov) = bl
            .emit_const(r_ov, ConstVal::Int(big), pi.clone(), sp)
            .unwrap();
        bl.set_region_results(r_ov, &[c_ov]).unwrap();
        let (r_empty, _) = bl.create_region(RegionKind::GammaBranch, &[]).unwrap();
        bl.set_region_results(r_empty, &[]).unwrap();
        bl.set_entry(f_ov);
        let mut zl = bl.finish();
        let optl = crate::analyze_module_opts(&zl, &rc_empty, true);
        let mut ex = crate::loop_gen_body_extract::BodyExtractor::new(
            &zl, &optl, &rc_empty, true, false, 0, 2,
        );
        assert!(ex.lower_single_region(r_ov, true).is_err());
        assert!(ex.lower_single_region(r_empty, false).is_err());
        assert!(ex.lower_region_nodes(RegionId(99), false).is_err());
        zl.regions
            .get_mut(r_ov)
            .unwrap()
            .nodes
            .push(zed_zir::NodeId(999));
        let mut ex2 = crate::loop_gen_body_extract::BodyExtractor::new(
            &zl, &optl, &rc_empty, false, false, 0, 2,
        );
        assert!(ex2.lower_region_nodes(r_ov, false).is_err());

        // loop_gen_body_extract: Neg (362), Atom (342), StrLen (371), Gamma mismatch (262), Apply (325)
        let mut bu = ModuleBuilder::new();
        let pi_u = EdgeFact::typed(ZirType::Int).with_domain(DomainSummary::from_interval(
            zed_zir::IntInterval {
                lo: Some((-10i64).into()),
                hi: Some(10i64.into()),
            },
        ));
        let bfu = EdgeFact::typed(ZirType::Bool);
        let (f_un, r_un, _) = bu.begin_function(intr.intern("un"), &[], true, sp).unwrap();
        let (_, cu) = bu
            .emit_const(r_un, ConstVal::Int(3i64.into()), pi_u.clone(), sp)
            .unwrap();
        let (_, nu) = bu
            .emit_prim(r_un, PrimOp::Neg, &[cu], pi_u.clone(), sp)
            .unwrap();
        bu.set_region_results(r_un, &[nu]).unwrap();
        let (r_at, _) = bu.create_region(RegionKind::GammaBranch, &[]).unwrap();
        let (_, cat) = bu
            .emit_const(
                r_at,
                ConstVal::Atom(intr.intern("a")),
                EdgeFact::unknown(),
                sp,
            )
            .unwrap();
        bu.set_region_results(r_at, &[cat]).unwrap();
        let (r_sl, _) = bu.create_region(RegionKind::GammaBranch, &[]).unwrap();
        let (_, csl) = bu
            .emit_const(r_sl, ConstVal::Int(1i64.into()), pi_u.clone(), sp)
            .unwrap();
        let (_, nsl) = bu
            .emit_prim(r_sl, PrimOp::StrLen, &[csl], pi_u.clone(), sp)
            .unwrap();
        bu.set_region_results(r_sl, &[nsl]).unwrap();
        let (r_mm, _) = bu.create_region(RegionKind::GammaBranch, &[]).unwrap();
        let (_, mc) = bu
            .emit_const(r_mm, ConstVal::Bool(true), bfu.clone(), sp)
            .unwrap();
        let (mt, _) = bu.create_region(RegionKind::GammaBranch, &[]).unwrap();
        let (_, mtv) = bu
            .emit_const(mt, ConstVal::Int(1i64.into()), pi_u.clone(), sp)
            .unwrap();
        bu.set_region_results(mt, &[mtv]).unwrap();
        let (me, _) = bu.create_region(RegionKind::GammaBranch, &[]).unwrap();
        let (_, mev) = bu
            .emit_const(me, ConstVal::Bool(false), bfu.clone(), sp)
            .unwrap();
        bu.set_region_results(me, &[mev]).unwrap();
        let (_, mg) = bu
            .emit_gamma(r_mm, mc, &[], &[me, mt], std::slice::from_ref(&pi_u), sp)
            .unwrap();
        bu.set_region_results(r_mm, &[mg[0]]).unwrap();
        let (r_ap, _) = bu.create_region(RegionKind::GammaBranch, &[]).unwrap();
        let (_, apv) = bu
            .emit_apply(
                r_ap,
                zed_zir::ApplyTarget::Direct(f_un),
                &[],
                std::slice::from_ref(&pi_u),
                sp,
            )
            .unwrap();
        bu.set_region_results(r_ap, &[apv[0]]).unwrap();
        bu.set_entry(f_un);
        let zu = bu.finish();
        let optu = crate::analyze_module_opts(&zu, &rc_empty, true);
        let mut exu = crate::loop_gen_body_extract::BodyExtractor::new(
            &zu, &optu, &rc_empty, false, false, 0, 2,
        );
        assert!(exu.lower_single_region(r_un, false).is_ok());
        assert!(exu.lower_single_region(r_at, false).is_err());
        assert!(exu.lower_single_region(r_sl, false).is_err());
        assert!(exu.lower_single_region(r_mm, false).is_err());
        assert!(exu.lower_single_region(r_ap, false).is_err());

        // dwarf5: ElfDwarfWriter OOB write_at & offset/addend overflow
        {
            use gimli::write::{Address, Writer as _};
            let mut w = crate::dwarf5::ElfDwarfWriter::new();
            assert!(w.write_at(16, &[1, 2]).is_err());
            assert!(
                w.write_offset(usize::MAX, gimli::SectionId::DebugInfo, 4)
                    .is_err()
            );
            assert!(
                w.write_offset_at(0, usize::MAX, gimli::SectionId::DebugInfo, 4)
                    .is_err()
            );
            let _ = w.write_address(Address::Constant(7), 8);
        }

        // intrinsics + wavefront_affine + mlir target coverage
        for arch in [
            TargetArch::X86_64,
            TargetArch::Aarch64,
            TargetArch::ArmSoftfp,
            TargetArch::Wasm32,
            TargetArch::Riscv64,
        ] {
            for &id in IntrinsicId::ALL {
                for mask in [0u64, u64::MAX] {
                    let _ =
                        crate::intrinsics::target_intrinsic_lowering(arch, mask, id).is_native();
                }
            }
        }
        for tk in [
            crate::strategy::TargetKind::X86_64Avx2,
            crate::strategy::TargetKind::X86_64Avx512,
            crate::strategy::TargetKind::Arm64Neon,
            crate::strategy::TargetKind::WasmSimd128,
            crate::strategy::TargetKind::WasmScalar,
        ] {
            let _ = crate::affine_simd_for_target(tk);
            let _ = crate::AffineWavefrontDispatchPolicy::for_target(tk, false, 2);
        }
        assert_eq!(crate::AffineStripElem::I64X2.lanes(), 2);
        assert_eq!(crate::AffineStripElem::I32X4.lanes(), 4);
        let _ = crate::mlir::MlirCompileConfig::default();
        let _ = crate::mlir::MlirCompileConfig::speed();
    }

    #[test]
    fn c3_internal_loop_exec_proof_fold_extract_edges() {
        use crate::loop_gen_body_extract::BodyExtractor;
        use crate::loop_gen_body_ssa::BodyValType;
        use crate::loop_gen_exec::{check_scalar_bin_op, check_scalar_un_op};
        use crate::proof_fold::value_i128_bounds_shallow;
        use crate::proof_opts::NodeOptInfo;
        use crate::{BodyBinOp, BodyUnOp};
        use zed_ds::Id as _;
        use zed_intern::Interner;
        use zed_span::Span;
        use zed_zir::{
            ConstVal, DomainSummary, EdgeFact, IntInterval, ModuleBuilder, ModuleRcPlan, NodeRcOps,
            ParamSpec, PrimOp, RcOp, RegionKind, RegionRcPlan, ZirType,
        };

        // 1. loop_gen_exec: check_scalar_un_op & check_scalar_bin_op error arms
        assert!(check_scalar_un_op(BodyUnOp::Not, BodyValType::Int, None, true).is_err());
        assert!(check_scalar_un_op(BodyUnOp::Neg, BodyValType::Bool, None, true).is_err());
        let no = NodeOptInfo::default();
        assert!(
            check_scalar_bin_op(
                &[],
                BodyBinOp::Shl,
                0,
                BodyValType::Int,
                BodyValType::Int,
                Some((0, 4)),
                None,
                no,
                true
            )
            .is_err()
        );
        assert!(
            check_scalar_bin_op(
                &[],
                BodyBinOp::Shl,
                0,
                BodyValType::Int,
                BodyValType::Int,
                Some((0, 4)),
                Some((0, 63)),
                no,
                true
            )
            .is_err()
        );
        assert!(
            check_scalar_bin_op(
                &[],
                BodyBinOp::Shr,
                0,
                BodyValType::Int,
                BodyValType::Int,
                Some((0, 4)),
                Some((0, 64)),
                no,
                true
            )
            .is_err()
        );

        // 2. proof_fold::value_i128_bounds_shallow
        let sp = Span::synthetic();
        let mut intr = Interner::new();
        let int_f = EdgeFact::typed(ZirType::Int);
        let bnd_f =
            EdgeFact::typed(ZirType::Int).with_domain(DomainSummary::from_interval(IntInterval {
                lo: Some(1i64.into()),
                hi: Some(5i64.into()),
            }));
        let mut b = ModuleBuilder::new();
        let (_, r0, ps) = b
            .begin_function(intr.intern("pf"), &[ParamSpec::new(bnd_f)], true, sp)
            .unwrap();
        let (_, c2) = b
            .emit_const(r0, ConstVal::Int(2i64.into()), int_f.clone(), sp)
            .unwrap();
        let (_, add_v) = b
            .emit_prim(r0, PrimOp::Add, &[ps[0], c2], int_f.clone(), sp)
            .unwrap();
        let (_, sub_v) = b
            .emit_prim(r0, PrimOp::Sub, &[add_v, c2], int_f.clone(), sp)
            .unwrap();
        let (_, mul_v) = b
            .emit_prim(r0, PrimOp::Mul, &[sub_v, c2], int_f.clone(), sp)
            .unwrap();
        let (_, div_v) = b
            .emit_prim(r0, PrimOp::Div, &[mul_v, c2], int_f.clone(), sp)
            .unwrap();
        b.set_region_results(r0, &[div_v]).unwrap();
        let z = b.finish();
        let forced = vec![false; z.values.len()];
        let mut aliases = vec![None; z.values.len()];
        aliases[ps[0].index()] = Some(c2);
        assert!(value_i128_bounds_shallow(&z, &forced, &aliases, mul_v, 9).is_none());
        let _ = value_i128_bounds_shallow(&z, &forced, &aliases, c2, 0);
        let _ = value_i128_bounds_shallow(&z, &forced, &aliases, mul_v, 0);
        assert!(value_i128_bounds_shallow(&z, &forced, &aliases, div_v, 0).is_none());
        assert!(value_i128_bounds_shallow(&z, &forced, &aliases, ps[0], 0).is_some());

        // 3. loop_gen_body_extract error paths
        let mut b2 = ModuleBuilder::new();
        let (_, root2, rps) = b2
            .begin_function(
                intr.intern("ex"),
                &[ParamSpec::new(int_f.clone())],
                true,
                sp,
            )
            .unwrap();
        let (tb1, tps1) = b2
            .create_region(RegionKind::ThetaBody, &[ParamSpec::new(int_f.clone())])
            .unwrap();
        let (n_un, v_un) = b2
            .emit_prim(tb1, PrimOp::Neg, &[], int_f.clone(), sp)
            .unwrap();
        b2.set_region_results(tb1, &[v_un]).unwrap();
        let (tb2, tps2) = b2
            .create_region(RegionKind::ThetaBody, &[ParamSpec::new(int_f.clone())])
            .unwrap();
        let (_, v_bin) = b2
            .emit_prim(tb2, PrimOp::Add, &[tps2[0]], int_f.clone(), sp)
            .unwrap();
        b2.set_region_results(tb2, &[v_bin]).unwrap();
        let (tb3, _) = b2.create_region(RegionKind::ThetaBody, &[]).unwrap();
        let (_, v_ext) = b2
            .emit_prim(tb3, PrimOp::Neg, &[rps[0]], int_f, sp)
            .unwrap();
        b2.set_region_results(tb3, &[v_ext]).unwrap();
        b2.set_region_results(root2, &[rps[0]]).unwrap();
        let z2 = b2.finish();
        let mut rc2 = ModuleRcPlan::default();
        let opt2 = crate::analyze_module_opts(&z2, &rc2, true);
        let mut ex = BodyExtractor::new(&z2, &opt2, &rc2, false, false, 0, 2);
        assert!(ex.lower_single_region(tb1, false).is_err());
        assert!(ex.lower_single_region(tb2, false).is_err());
        assert!(ex.lower_single_region(tb3, false).is_err());
        rc2.node_ops.insert(
            n_un,
            NodeRcOps {
                pre: vec![RcOp::Drop(tps1[0])],
                ..NodeRcOps::default()
            },
        );
        let mut ex_n = BodyExtractor::new(&z2, &opt2, &rc2, true, false, 0, 2);
        assert!(ex_n.lower_single_region(tb1, false).is_err());
        rc2.regions.insert(
            tb1,
            RegionRcPlan {
                region: tb1,
                param_modes: Vec::new(),
                node_order: Vec::new(),
                entry_ops: vec![RcOp::Drop(tps1[0])],
                exit_ops: Vec::new(),
            },
        );
        let mut ex_r = BodyExtractor::new(&z2, &opt2, &rc2, true, false, 0, 2);
        assert!(ex_r.lower_single_region(tb1, false).is_err());
    }
}
