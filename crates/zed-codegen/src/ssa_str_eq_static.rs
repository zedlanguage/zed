//! Zero-allocation static string literal equality lowering and dead-materialization
//! elision for comparison-only `ConstVal::Str` literals (`zed_jit_str_eq_static`).
//!
//! When optimization is enabled and a `ConstVal::Str` node outside `@cryptosafe`
//! regions is used exclusively as an operand to `PrimOp::Eq` or `PrimOp::Ne`
//! (ignoring Perceus `RcOp::Dup`/`RcOp::Drop` and excluding `TryReuse`/residual
//! reuse and atomic-shared values), its heap `RopeLeaf` materialization is elided
//! completely and the comparison lowers directly to `zed_jit_str_eq_static` over
//! a `.rodata` slice (or compile-time constant folds `"a" == "b"`).

#![forbid(unsafe_code)]

use cranelift_codegen::ir::{InstBuilder, types};
use cranelift_module::Module;
use zed_hash::{FastHashMap, FastHashSet};
use zed_zir::{
    ConstId, ConstVal, ModuleRcPlan, NodeId, NodeKind, PrimOp, RcOp, ValueId, ZirModule,
};

use crate::CodegenError;
use crate::abi_map::{SsaVal, ValRepr, box_to_word, convert_repr};
use crate::proof_opts::ModuleOptPlan;
use crate::ssa_flat_mut::CtRcScopeIndex;
use crate::ssa_lower::FuncLowerCtx;
use crate::ssa_share::ShareLowerIndex;

/// Module-wide plan of static string literal values eligible for
/// `zed_jit_str_eq_static` lowering and dead-materialization elision.
#[derive(Clone, Debug, Default)]
pub(crate) struct StaticStrEqPlan {
    literals: FastHashMap<ValueId, ConstId>,
    elided: FastHashSet<ValueId>,
}

impl StaticStrEqPlan {
    /// Analyzes `zir`, `rc`, and `opt` to locate non-`@cryptosafe` `ConstVal::Str`
    /// values and identify those whose only uses are `PrimOp::Eq`/`PrimOp::Ne`.
    #[must_use]
    pub(crate) fn build(
        zir: &ZirModule,
        rc: &ModuleRcPlan,
        opt: &ModuleOptPlan,
        share: &ShareLowerIndex,
        ct_rc: &CtRcScopeIndex,
    ) -> Self {
        if !opt.enabled {
            return Self::default();
        }
        let mut literals = FastHashMap::default();
        for (nid, node) in zir.nodes.iter_enumerated() {
            if opt.node(nid).is_dead || ct_rc.is_cryptosafe_switch(node.region) {
                continue;
            }
            if let NodeKind::Const(cid) = node.kind
                && matches!(zir.consts.get(cid), Some(ConstVal::Str(_)))
                && let Some(&[vid]) = zir.node_outputs(nid)
            {
                literals.insert(vid, cid);
            }
        }
        if literals.is_empty() {
            return Self::default();
        }
        let mut has_eq_use = FastHashSet::default();
        let mut disqualified = FastHashSet::default();
        for &vid in literals.keys() {
            if share.is_atomic(zir, vid) {
                disqualified.insert(vid);
            }
        }
        for (_, region) in zir.regions.iter_enumerated() {
            for &res in &region.results {
                if literals.contains_key(&res) {
                    disqualified.insert(res);
                }
            }
        }
        for (nid, node) in zir.nodes.iter_enumerated() {
            let inputs = zir.node_inputs(nid).unwrap_or(&[]);
            let is_valid_eq = matches!(node.kind, NodeKind::Prim(PrimOp::Eq | PrimOp::Ne))
                && inputs.len() == 2
                && !ct_rc.is_cryptosafe_switch(node.region);
            for &inp in inputs {
                if !literals.contains_key(&inp) {
                    continue;
                }
                if is_valid_eq {
                    has_eq_use.insert(inp);
                } else {
                    disqualified.insert(inp);
                }
            }
        }
        disqualify_rc_reuse(zir, rc, &literals, &mut disqualified);
        let elided = literals
            .keys()
            .copied()
            .filter(|v| has_eq_use.contains(v) && !disqualified.contains(v))
            .collect();
        Self { literals, elided }
    }

    /// Returns `true` if `vid` is a comparison-only `ConstVal::Str` whose
    /// runtime materialization and RC ops should be elided.
    #[must_use]
    pub(crate) fn is_elided(&self, vid: ValueId) -> bool {
        self.elided.contains(&vid)
    }

    /// Returns the static UTF-8 string slice for `vid` when eligible for
    /// `zed_jit_str_eq_static` comparison.
    #[must_use]
    pub(crate) fn literal_of<'a>(&self, zir: &'a ZirModule, vid: ValueId) -> Option<&'a str> {
        let &cid = self.literals.get(&vid)?;
        match zir.consts.get(cid) {
            Some(ConstVal::Str(s)) => Some(s.as_str()),
            _ => None,
        }
    }

    /// Returns `true` when no static string literal candidates exist in this module.
    #[must_use]
    pub(crate) fn is_empty(&self) -> bool {
        self.literals.is_empty()
    }
}

fn disqualify_rc_reuse(
    zir: &ZirModule,
    rc: &ModuleRcPlan,
    literals: &FastHashMap<ValueId, ConstId>,
    disqualified: &mut FastHashSet<ValueId>,
) {
    let mut scan = |ops: &[RcOp]| {
        for &op in ops {
            if let RcOp::TryReuse { from: v, .. }
            | RcOp::DropResidual { agg: v, .. }
            | RcOp::DismantleTake { agg: v, .. } = op
                && literals.contains_key(&v)
            {
                disqualified.insert(v);
            }
        }
    };
    for (rid, _) in zir.regions.iter_enumerated() {
        if let Some(rops) = rc.region(rid) {
            scan(&rops.entry_ops);
            scan(&rops.exit_ops);
        }
    }
    for (nid, _) in zir.nodes.iter_enumerated() {
        if let Some(nops) = rc.node(nid) {
            scan(&nops.pre);
            scan(&nops.post);
        }
    }
}

/// Lowers `PrimOp::Eq` / `PrimOp::Ne` against a static string literal to
/// `zed_jit_str_eq_static` (or compile-time constant folds `"lit1" == "lit2"`).
///
/// Returns `Ok(None)` when optimization is disabled, inside `@cryptosafe`, or
/// neither operand is a planned static string literal.
pub(crate) fn try_emit_static_str_eq<M: Module>(
    fl: &mut FuncLowerCtx<'_, '_, M>,
    nid: NodeId,
    op: PrimOp,
    inputs: &[ValueId],
    out_repr: ValRepr,
) -> Result<Option<SsaVal>, CodegenError> {
    if !matches!(op, PrimOp::Eq | PrimOp::Ne)
        || inputs.len() != 2
        || fl.mctx.ext.static_str_eq.is_empty()
        || crate::coll_ops::is_cryptosafe_func(fl)
        || fl
            .mctx
            .zir
            .nodes
            .get(nid)
            .is_some_and(|n| fl.mctx.ct_rc_scopes.is_cryptosafe_switch(n.region))
    {
        return Ok(None);
    }
    let lhs_lit = fl.mctx.ext.static_str_eq.literal_of(fl.mctx.zir, inputs[0]);
    let rhs_lit = fl.mctx.ext.static_str_eq.literal_of(fl.mctx.zir, inputs[1]);
    let (dyn_vid, lit_bytes) = match (lhs_lit, rhs_lit) {
        (Some(a), Some(b)) => {
            let matches = if op == PrimOp::Eq { a == b } else { a != b };
            let raw = SsaVal::Bool(fl.builder.ins().iconst(types::I8, i64::from(matches)));
            return Ok(Some(convert_repr(&mut fl.builder, raw, out_repr)));
        }
        (Some(lit), None) => (inputs[1], lit.as_bytes().to_vec()),
        (None, Some(lit)) => (inputs[0], lit.as_bytes().to_vec()),
        (None, None) => return Ok(None),
    };
    let dyn_val = fl.val(dyn_vid);
    let (wt, wp) = box_to_word(&mut fl.builder, dyn_val);
    let (ptr, len) = fl.intern_blob_val(&lit_bytes)?;
    let atoms_ptr = fl.atoms_ptr_val();
    let callee = fl
        .mctx
        .clif
        .declare_func_in_func(fl.mctx.rt.str_ops.eq_static, fl.builder.func);
    let call = fl
        .builder
        .ins()
        .call(callee, &[fl.ctx_val, atoms_ptr, wt, wp, ptr, len]);
    let (res_tag, res_pay) = {
        let res = fl.builder.inst_results(call);
        (res[0], res[1])
    };
    let out = if op == PrimOp::Eq && out_repr == ValRepr::BoxedWord {
        SsaVal::Word(res_tag, res_pay)
    } else {
        let eq_i8 = fl.builder.ins().ireduce(types::I8, res_pay);
        let bool_i8 = if op == PrimOp::Ne {
            fl.builder.ins().bxor_imm_u(eq_i8, 1)
        } else {
            eq_i8
        };
        convert_repr(&mut fl.builder, SsaVal::Bool(bool_i8), out_repr)
    };
    Ok(Some(out))
}

#[cfg(test)]
mod tests {
    use zed_intern::Interner;
    use zed_span::Span;
    use zed_zir::{
        ConstVal, EdgeFact, ModuleBuilder, ParamSpec, PrimOp, RcOp, ShareRoots, ZirType,
        plan_module_rc,
    };

    use super::StaticStrEqPlan;
    use crate::proof_opts::analyze_module_opts;
    use crate::ssa_flat_mut::CtRcScopeIndex;
    use crate::ssa_share::ShareLowerIndex;
    use crate::{AtomTable, OptLevel, dump_module_clif};

    fn build_str_eq_module(
        op: PrimOp,
        lit_on_lhs: bool,
        shared_return: bool,
        cryptosafe: bool,
        boxed_out: bool,
    ) -> Result<zed_zir::ZirModule, Box<dyn std::error::Error>> {
        let (sp, mut it) = (Span::synthetic(), Interner::new());
        let name = it.intern("check_target");
        let str_fact = EdgeFact::typed(ZirType::Str);
        let out_fact = if boxed_out {
            EdgeFact::unknown()
        } else {
            EdgeFact::typed(ZirType::Bool)
        };
        let mut mb = ModuleBuilder::new();
        let params = [ParamSpec::new(str_fact.clone())];
        let (fid, rid, pvals) = mb.begin_function(name, &params, true, sp)?;
        if cryptosafe {
            mb.record_cryptosafe(fid);
        }
        let s = pvals[0];
        let (_, lit) = mb.emit_const(
            rid,
            ConstVal::Str("x86_64-unknown-linux-gnu".to_owned()),
            str_fact,
            sp,
        )?;
        let args = if lit_on_lhs { [lit, s] } else { [s, lit] };
        let (_, eq_out) = mb.emit_prim(rid, op, &args, out_fact, sp)?;
        let ret = if shared_return { lit } else { eq_out };
        mb.set_region_results(rid, &[ret])?;
        Ok(mb.finish())
    }

    #[test]
    fn clif_elides_comparison_only_literal_and_respects_shared_and_cryptosafe()
    -> Result<(), Box<dyn std::error::Error>> {
        let mut ok = true;
        for (op, lhs, boxed) in [
            (PrimOp::Eq, false, false),
            (PrimOp::Eq, true, false),
            (PrimOp::Eq, false, true),
            (PrimOp::Ne, false, false),
            (PrimOp::Ne, true, false),
        ] {
            let zir = build_str_eq_module(op, lhs, false, false, boxed)?;
            let rc = plan_module_rc(&zir)?;
            let clif = dump_module_clif(&zir, &rc, AtomTable::default(), OptLevel::Speed, true)?;
            let clif_off =
                dump_module_clif(&zir, &rc, AtomTable::default(), OptLevel::Fast, false)?;
            ok &= clif.contains("(i64, i64, i64, i64, i64, i64) -> i64, i64")
                && !clif.contains("(i64, i64, i64, i64) -> i64, i64")
                && clif.matches("= call fn").count() == 1
                && clif_off.contains("(i64, i64, i64, i64) -> i64, i64")
                && clif_off.matches("= call fn").count() >= 2;
        }
        let shared = build_str_eq_module(PrimOp::Eq, false, true, false, false)?;
        let clif_shared = dump_module_clif(
            &shared,
            &plan_module_rc(&shared)?,
            AtomTable::default(),
            OptLevel::Speed,
            true,
        )?;
        let cs = build_str_eq_module(PrimOp::Eq, false, false, true, false)?;
        let clif_cs = dump_module_clif(
            &cs,
            &plan_module_rc(&cs)?,
            AtomTable::default(),
            OptLevel::Speed,
            true,
        )?;
        ok &= clif_shared.contains("(i64, i64, i64, i64) -> i64, i64")
            && clif_cs.contains("(i64, i64, i64, i64) -> i64, i64")
            && clif_cs.matches("= call fn").count() >= 2;
        assert!(ok);
        Ok(())
    }

    #[test]
    fn literal_literal_eq_and_ne_fold_at_compile_time() -> Result<(), Box<dyn std::error::Error>> {
        let (sp, mut it) = (Span::synthetic(), Interner::new());
        let name = it.intern("fold_lits");
        let str_fact = EdgeFact::typed(ZirType::Str);
        let bool_fact = EdgeFact::typed(ZirType::Bool);
        let mut ok = true;
        for op in [PrimOp::Eq, PrimOp::Ne] {
            let mut mb = ModuleBuilder::new();
            let (_, rid, _) = mb.begin_function(name, &[], true, sp)?;
            let (_, a) = mb.emit_const(
                rid,
                ConstVal::Str("x86_64-unknown-linux-gnu".to_owned()),
                str_fact.clone(),
                sp,
            )?;
            let (_, b) = mb.emit_const(
                rid,
                ConstVal::Str("aarch64-unknown-linux-gnu".to_owned()),
                str_fact.clone(),
                sp,
            )?;
            let (_, eq_out) = mb.emit_prim(rid, op, &[a, b], bool_fact.clone(), sp)?;
            mb.set_region_results(rid, &[eq_out])?;
            let zir = mb.finish();
            let rc = plan_module_rc(&zir)?;
            let clif = dump_module_clif(&zir, &rc, AtomTable::default(), OptLevel::Speed, true)?;
            ok &= clif.matches("= call fn").count() == 0;
        }
        assert!(ok);
        Ok(())
    }

    #[test]
    fn rc_reuse_atomic_and_str_ops_edges() -> Result<(), Box<dyn std::error::Error>> {
        let zir = build_str_eq_module(PrimOp::Eq, false, false, false, false)?;
        let mut rc = plan_module_rc(&zir)?;
        let opt = analyze_module_opts(&zir, &rc, true);
        let share = ShareLowerIndex::build(&zir, None, false)?;
        let ct = CtRcScopeIndex::build(&zir);
        let plan_ok = StaticStrEqPlan::build(&zir, &rc, &opt, &share, &ct);
        let lit_vid = *plan_ok.literals.keys().next().ok_or("missing lit")?;

        // Non-string constant lookup returns None on mismatched module.
        let (sp, mut it) = (Span::synthetic(), Interner::new());
        let mut mb_int = ModuleBuilder::new();
        let (_, rid_i, pvals_i) = mb_int.begin_function(
            it.intern("str_misc"),
            &[
                ParamSpec::new(EdgeFact::typed(ZirType::Str)),
                ParamSpec::new(EdgeFact::typed(ZirType::Int)),
            ],
            true,
            sp,
        )?;
        let (_, c_int) = mb_int.emit_const(
            rid_i,
            ConstVal::Int(zed_num::Int::from(1_i64)),
            EdgeFact::typed(ZirType::Int),
            sp,
        )?;
        let (_, sliced) = mb_int.emit_prim(
            rid_i,
            PrimOp::StrSlice,
            &[pvals_i[0], c_int, pvals_i[1]],
            EdgeFact::typed(ZirType::Str),
            sp,
        )?;
        let (_, nfkc) = mb_int.emit_prim(
            rid_i,
            PrimOp::StrNfkc,
            &[sliced],
            EdgeFact::typed(ZirType::Str),
            sp,
        )?;
        let (_, nfkd) = mb_int.emit_prim(
            rid_i,
            PrimOp::StrNfkd,
            &[nfkc],
            EdgeFact::typed(ZirType::Str),
            sp,
        )?;
        mb_int.set_region_results(rid_i, &[nfkd])?;
        let zir_misc = mb_int.finish();
        let clif_misc = dump_module_clif(
            &zir_misc,
            &plan_module_rc(&zir_misc)?,
            AtomTable::default(),
            OptLevel::Speed,
            true,
        )?;

        // Atomic-shared literal is disqualified.
        let mut roots = ShareRoots::default();
        roots.shared_values.insert(lit_vid);
        let share_atomic = ShareLowerIndex::build(&zir, Some(&roots), false)?;
        let plan_atomic = StaticStrEqPlan::build(&zir, &rc, &opt, &share_atomic, &ct);

        // TryReuse RC op disqualifies elision.
        let root_rid = zir.funcs.iter_enumerated().next().ok_or("no func")?.1.body;
        let target_node = zir.nodes.iter_enumerated().next().ok_or("no node")?.0;
        let rops = rc.regions.get_mut(root_rid).ok_or("no region rc")?;
        rops.exit_ops.push(RcOp::TryReuse {
            from: lit_vid,
            target_node,
        });
        let plan_blocked = StaticStrEqPlan::build(&zir, &rc, &opt, &share, &ct);

        assert!(
            plan_ok.is_elided(lit_vid)
                && plan_ok.literal_of(&zir_misc, lit_vid).is_none()
                && !plan_atomic.is_elided(lit_vid)
                && !plan_blocked.is_elided(lit_vid)
                && clif_misc.matches("= call fn").count() >= 3
        );
        Ok(())
    }
}
