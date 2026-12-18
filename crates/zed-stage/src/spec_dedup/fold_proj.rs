//! Same-region aggregate (`TupleMake`/`RecordMake`) projection folding for
//! [`CandidateFolder`].
//!
//! Eliminates `TupleGet(idx)` on known `TupleMake` values and `RecordGet(sym)`
//! on known `RecordMake` values during specialization candidate folding,
//! exposing constant fields for downstream folding and allowing distinct
//! specializations with identical projected results to deduplicate onto a
//! single canonical function.

#![forbid(unsafe_code)]

use zed_span::Span;
use zed_zir::{ConstVal, PrimOp, RegionId, ValueId};

use crate::spec_dedup::fold::CandidateFolder;

impl CandidateFolder<'_> {
    /// Records the source operands of a `TupleMake` or `RecordMake` node in
    /// `dst_region` so subsequent projections in the same region (or constant
    /// projections anywhere) can bypass the aggregate directly.
    pub(crate) fn record_aggregate_def(
        &mut self,
        dst_region: RegionId,
        op: PrimOp,
        old_ins: &[ValueId],
        old_outs: &[ValueId],
    ) {
        let Some(&agg_out) = old_outs.first() else {
            return;
        };
        match op {
            PrimOp::TupleMake => {
                self.tuple_elems
                    .insert(agg_out, (dst_region, old_ins.to_vec()));
            }
            PrimOp::RecordMake if old_ins.len().is_multiple_of(2) => {
                let mut fields = Vec::with_capacity(old_ins.len() / 2);
                for pair in old_ins.as_chunks::<2>().0 {
                    if let Some(ConstVal::Atom(sym)) = self.lookup_const(pair[0]) {
                        fields.push((*sym, pair[1]));
                    } else {
                        return;
                    }
                }
                self.record_fields.insert(agg_out, (dst_region, fields));
            }
            _ => {}
        }
    }

    /// Attempts to fold `TupleGet(idx)` or `RecordGet(sym)` directly to the
    /// projected element's lazy constant or same-region mapped [`ValueId`].
    ///
    /// Returns `true` when folded (no ZIR node emitted).
    pub(crate) fn try_fold_projection(
        &mut self,
        dst_region: RegionId,
        op: PrimOp,
        old_ins: &[ValueId],
        old_outs: &[ValueId],
        span: Span,
    ) -> bool {
        let (Some(&agg_in), Some(&proj_out)) = (old_ins.first(), old_outs.first()) else {
            return false;
        };
        let target = match op {
            PrimOp::TupleGet(idx) => self
                .tuple_elems
                .get(&agg_in)
                .and_then(|(def_r, elems)| elems.get(idx as usize).map(|&v| (*def_r, v))),
            PrimOp::RecordGet(sym) => {
                self.record_fields.get(&agg_in).and_then(|(def_r, fields)| {
                    fields
                        .iter()
                        .rev()
                        .find(|(k, _)| *k == sym)
                        .map(|&(_, v)| (*def_r, v))
                })
            }
            _ => None,
        };
        let Some((def_region, elem_old)) = target else {
            return false;
        };
        if let Some(lc) = self.lazy_consts.get(&elem_old).cloned() {
            if lc.from_param {
                self.active_clone_simplified = true;
            }
            self.record_lazy_const_tagged(proj_out, lc.val, dst_region, span, lc.from_param);
            return true;
        }
        if def_region == dst_region
            && let Some(mapped) = self.get_val(elem_old)
        {
            self.active_clone_simplified = true;
            self.set_val(proj_out, mapped);
            return true;
        }
        false
    }
}

#[cfg(test)]
mod tests {
    use std::error::Error;
    use zed_zir::{Purity, RegionId, ValueId, ZirCExport};

    use zed_check::effects::{ExternalEffects, FactSummary};
    use zed_hash::{Digest, FastHashMap};
    use zed_intern::Interner;
    use zed_num::Int;
    use zed_span::{FileId, Span};
    use zed_zir::{
        ConstVal, EdgeFact, FuncId, IntrinsicId, ModuleBuilder, ModuleRcPlan, NodeId, NodeKind,
        ParamSpec, PrimOp, RegionKind, ZirModule, ZirType, validate_module,
    };

    use crate::tree_shake::identity_tree_shake_stats;
    use crate::{
        CompileNodeId, ResidualZir, SpecArg, SpecDeadBranches, SpecDedupInput, SpecId, SpecOutcome,
        SpecializedUnit, StageLimits, compile_unit_interleaved, compute_spec_key,
        deduplicate_specializations,
    };

    type TestRes = Result<(), Box<dyn Error>>;

    fn ok_or<T>(r: Result<T, zed_zir::ZirError>, fallback: T) -> T {
        r.unwrap_or(fallback)
    }

    fn build_proj_test_module(interner: &mut Interner) -> (ZirModule, FuncId) {
        let mut b = ModuleBuilder::new();
        let sp = Span::synthetic();
        let int_f = EdgeFact::typed(ZirType::Int);
        let atom_f = EdgeFact::typed(ZirType::Atom(None));
        let dyn_f = EdgeFact::unknown();
        let sym_a = interner.intern("a");
        let sym_b = interner.intern("b");
        let sym_missing = interner.intern("missing");
        let z = (zed_zir::NodeId(0), zed_zir::ValueId(0));

        let (fid, root, params) = ok_or(
            b.begin_function(
                interner.intern("proj"),
                &[ParamSpec::new(int_f.clone()), ParamSpec::new(int_f.clone())],
                true,
                sp,
            ),
            (FuncId(0), zed_zir::RegionId(0), Vec::new()),
        );
        let (p_c, p_x) = (params[0], params[1]);
        let (_, tup) = ok_or(
            b.emit_prim(root, PrimOp::TupleMake, &[p_c, p_x], dyn_f.clone(), sp),
            z,
        );
        let (_, t0) = ok_or(
            b.emit_prim(root, PrimOp::TupleGet(0), &[tup], int_f.clone(), sp),
            z,
        );
        let (_, t1) = ok_or(
            b.emit_prim(root, PrimOp::TupleGet(1), &[tup], int_f.clone(), sp),
            z,
        );

        let (_, ka) = ok_or(
            b.emit_const(root, ConstVal::Atom(sym_a), atom_f.clone(), sp),
            z,
        );
        let (_, kb) = ok_or(b.emit_const(root, ConstVal::Atom(sym_b), atom_f, sp), z);
        let (_, rec) = ok_or(
            b.emit_prim(
                root,
                PrimOp::RecordMake,
                &[ka, p_c, kb, p_x],
                dyn_f.clone(),
                sp,
            ),
            z,
        );
        let (_, r_a) = ok_or(
            b.emit_prim(root, PrimOp::RecordGet(sym_a), &[rec], int_f.clone(), sp),
            z,
        );
        let (_, r_b) = ok_or(
            b.emit_prim(root, PrimOp::RecordGet(sym_b), &[rec], int_f.clone(), sp),
            z,
        );

        // Non-atom record key fallback & missing key fallback
        let (_, bad_rec) = ok_or(
            b.emit_prim(root, PrimOp::RecordMake, &[p_x, p_c], dyn_f.clone(), sp),
            z,
        );
        let _ = b.emit_prim(
            root,
            PrimOp::RecordGet(sym_missing),
            &[bad_rec],
            dyn_f.clone(),
            sp,
        );

        // Cross-region non-const projection safety (must NOT fold across regions)
        let (br0, bp0) = ok_or(
            b.create_region(RegionKind::GammaBranch, &[ParamSpec::new(dyn_f.clone())]),
            (zed_zir::RegionId(0), Vec::new()),
        );
        let (_, sub_proj) = ok_or(
            b.emit_prim(br0, PrimOp::TupleGet(1), &[bp0[0]], int_f.clone(), sp),
            z,
        );
        let _ = b.set_region_results(br0, &[sub_proj]);
        let (br1, bp1) = ok_or(
            b.create_region(RegionKind::GammaBranch, &[ParamSpec::new(dyn_f)]),
            (zed_zir::RegionId(0), Vec::new()),
        );
        let (_, sub_proj1) = ok_or(
            b.emit_prim(br1, PrimOp::TupleGet(0), &[bp1[0]], int_f.clone(), sp),
            z,
        );
        let _ = b.set_region_results(br1, &[sub_proj1]);
        let (_, pred) = ok_or(
            b.emit_prim(
                root,
                PrimOp::Gt,
                &[p_x, t0],
                EdgeFact::typed(ZirType::Bool),
                sp,
            ),
            z,
        );
        let (_, g_outs) = ok_or(
            b.emit_gamma(
                root,
                pred,
                &[tup],
                &[br0, br1],
                std::slice::from_ref(&int_f),
                sp,
            ),
            (zed_zir::NodeId(0), Vec::new()),
        );

        let (_, s1) = ok_or(
            b.emit_prim(root, PrimOp::Add, &[t0, t1], int_f.clone(), sp),
            z,
        );
        let (_, s2) = ok_or(
            b.emit_prim(root, PrimOp::Add, &[r_a, r_b], int_f.clone(), sp),
            z,
        );
        let (_, s3) = ok_or(
            b.emit_prim(root, PrimOp::Add, &[s1, s2], int_f.clone(), sp),
            z,
        );
        let (_, sum) = ok_or(
            b.emit_prim(root, PrimOp::Add, &[s3, g_outs[0]], int_f.clone(), sp),
            z,
        );
        let (nv0, rv0) = ((NodeId(0), ValueId(0)), (RegionId(0), vec![ValueId(0)]));
        let (_, gcond) = ok_or(
            b.emit_const(
                root,
                ConstVal::Bool(false),
                EdgeFact::typed(ZirType::Bool),
                sp,
            ),
            nv0,
        );
        let mut imp_f = int_f.clone();
        imp_f.purity = Purity::Impure;
        let (_, imp_c) = ok_or(
            b.emit_const(root, ConstVal::Int(Int::from(0)), imp_f, sp),
            nv0,
        );
        let (_, lz_c) = ok_or(
            b.emit_const(root, ConstVal::Int(Int::from(0)), int_f.clone(), sp),
            nv0,
        );
        let ps = [ParamSpec::new(int_f.clone()), ParamSpec::new(int_f.clone())];
        let (rt, pt) = ok_or(b.create_region(RegionKind::GammaBranch, &ps), rv0.clone());
        let (_, lp1) = ok_or(b.emit_load_param(rt, 1, int_f.clone(), sp), nv0);
        let (_, tsum) = ok_or(
            b.emit_prim(rt, PrimOp::Add, &[pt[0], lp1], int_f.clone(), sp),
            nv0,
        );
        let _ = b.set_region_results(rt, &[tsum]);
        let (re, _) = ok_or(b.create_region(RegionKind::GammaBranch, &ps), rv0);
        let (_, cz) = ok_or(
            b.emit_const(re, ConstVal::Int(Int::from(0)), int_f.clone(), sp),
            nv0,
        );
        let _ = b.set_region_results(re, &[cz]);
        let (_, gv) = ok_or(
            b.emit_gamma(
                root,
                gcond,
                &[sum, lz_c],
                &[rt, re],
                std::slice::from_ref(&int_f),
                sp,
            ),
            (NodeId(0), vec![ValueId(0)]),
        );
        let (_, fin) = ok_or(
            b.emit_prim(root, PrimOp::Add, &[gv[0], imp_c], int_f.clone(), sp),
            nv0,
        );
        let _ = b.set_region_results(root, &[fin]);
        let (f_meta, r_meta, _) = ok_or(
            b.begin_function(interner.intern("meta_fn"), &[], false, sp),
            (FuncId(0), RegionId(0), Vec::new()),
        );
        let (_, cm) = ok_or(
            b.emit_const(r_meta, ConstVal::Int(Int::from(1)), int_f, sp),
            nv0,
        );
        let _ = b.set_region_results(r_meta, &[cm]);
        b.record_c_export(ZirCExport {
            func: f_meta,
            c_symbol: "m".to_owned(),
            zed_name: "meta_fn".to_owned(),
            arena_mode: false,
        });
        b.record_intrinsic(f_meta, IntrinsicId::BitPopcount);
        b.record_cryptosafe(f_meta);
        b.record_memoized(f_meta);
        b.record_memoized(fid);
        b.set_entry(fid);
        (b.finish(), fid)
    }

    #[test]
    fn folds_tuple_and_record_projections_in_spec_dedup() -> TestRes {
        let mut interner = Interner::new();
        let src = "proj(c: int, x: int) -> int = c + x;\nmain() -> int = proj(10, 5);\n";
        let staged =
            compile_unit_interleaved(FileId(0), src, &mut interner, StageLimits::default())?;
        let (module, fid) = build_proj_test_module(&mut interner);
        validate_module(&module)?;

        let proj_def = staged
            .resolved
            .defs
            .iter_enumerated()
            .find_map(|(d, info)| (interner.resolve(info.name) == Some("proj")).then_some(d))
            .ok_or("missing proj def")?;

        let mut func_ids = zed_ds::DenseMap::new();
        func_ids.insert(proj_def, fid);

        let k1 = compute_spec_key(
            proj_def,
            &[
                SpecArg::Const(ConstVal::Int(Int::from(7))),
                SpecArg::Dynamic,
            ],
            &interner,
        );
        let k2 = compute_spec_key(
            proj_def,
            &[
                SpecArg::Const(ConstVal::Int(Int::from(7))),
                SpecArg::Dynamic,
            ],
            &interner,
        );
        let spec = SpecializedUnit {
            specs: vec![
                SpecOutcome {
                    id: SpecId::Clone(0),
                    def: proj_def,
                    key: k1,
                    dag_node: CompileNodeId(0),
                    projected_args: vec![
                        SpecArg::Const(ConstVal::Int(Int::from(7))),
                        SpecArg::Dynamic,
                    ],
                    dead_branches: SpecDeadBranches::default(),
                    live_callees: Vec::new(),
                    effects: ExternalEffects::PURE,
                    facts: FactSummary::empty(),
                    widened_params: Vec::new(),
                    knot_tied: false,
                },
                SpecOutcome {
                    id: SpecId::Clone(1),
                    def: proj_def,
                    key: k2,
                    dag_node: CompileNodeId(1),
                    projected_args: vec![
                        SpecArg::Const(ConstVal::Int(Int::from(7))),
                        SpecArg::Dynamic,
                    ],
                    dead_branches: SpecDeadBranches::default(),
                    live_callees: Vec::new(),
                    effects: ExternalEffects::PURE,
                    facts: FactSummary::empty(),
                    widened_params: Vec::new(),
                    knot_tied: false,
                },
            ],
            ..SpecializedUnit::default()
        };

        let base_residual = ResidualZir {
            pre_spec_hash: Digest::ZERO,
            residual_module: module.clone(),
            residual_rc_plan: ModuleRcPlan::default(),
            side_table: Default::default(),
            folded_values: 0,
            pruned_branches: 0,
            tree_shake_stats: identity_tree_shake_stats(&module),
        };
        let input = SpecDedupInput {
            pre_spec: &module,
            func_ids: &func_ids,
            base_residual: &base_residual,
            spec: &spec,
            ast: &staged.parsed.arena,
            top_decls: &staged.parsed.top_decls,
            resolved: &staged.resolved,
            typed: &staged.typed,
            settled_fn_consts: &FastHashMap::default(),
            extra_impure: &[],
        };
        let (res, dedup) =
            deduplicate_specializations(&input, StageLimits::default(), &mut interner)?;
        validate_module(&res.residual_module)?;
        assert_eq!(dedup.table.shared_entries.len(), 1);
        let has_record_get_a = res.residual_module.nodes.values().any(|n| {
            matches!(
                n.kind,
                NodeKind::Prim(PrimOp::RecordGet(s)) if interner.resolve(s) == Some("a")
            )
        });
        assert!(!has_record_get_a, "folded RecordGet(a) must be eliminated");
        let mut bad = module.clone();
        if let Some(rr) = bad.funcs.get(fid).map(|f| f.body)
            && let Some(reg) = bad.regions.get_mut(rr)
        {
            reg.nodes.push(NodeId(999));
        }
        let bad_in = SpecDedupInput {
            pre_spec: &bad,
            ..input
        };
        assert!(
            deduplicate_specializations(&bad_in, StageLimits::default(), &mut interner).is_err()
        );
        Ok(())
    }
}
