//! Constant-arm analysis, branchless `select` (CMOV) lowering for small
//! `1..=4`-arm switches, and zero-relocation `.rodata` lookup-table (`LUT`)
//! preparation for dense pure-constant switches.

#![forbid(unsafe_code)]

use std::collections::BTreeMap;
use std::collections::btree_map::Entry;

use cranelift_module::Module;
use zed_num::CANON_F32_NAN_BITS;
use zed_rt::{CANON_NAN_BITS, tag};
use zed_zir::{ConstVal, NodeKind, RcOp, RegionId, ValueId, ValueOrigin};

use crate::abi_map::ValRepr;
use crate::match_plan::SwitchPlan;
use crate::proof_opts::ConstScalar;
use crate::ssa_lower::FuncLowerCtx;

use super::lut_pack::{build_lut_table, build_select_table};
use super::{MAX_BR_TABLE_SPAN, MIN_BR_TABLE_CASES};

const MAX_SELECT_CASES: usize = 4;

#[derive(Clone, Debug, PartialEq, Eq)]
pub(super) enum LutConst {
    Unit,
    Bool(bool),
    Int(i64),
    F32Bits(u32),
    F64Bits(u64),
    Atom(u32),
    Str(String),
}

impl LutConst {
    pub(super) fn as_str(&self) -> Option<&str> {
        match self {
            Self::Str(s) => Some(s.as_str()),
            _ => None,
        }
    }
}

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub(super) enum ScalarLutKind {
    Int,
    Bool,
    Atom,
    F32,
    F64,
}

pub(super) enum LutTable {
    SelectScalar {
        kind: ScalarLutKind,
        cases: Vec<(i64, u64)>,
        default_bits: u64,
    },
    SelectWord {
        cases: Vec<(i64, u64, u64)>,
        default_tag: u64,
        default_payload: u64,
    },
    Scalar8 {
        kind: ScalarLutKind,
        table: Vec<u8>,
        default_bits: u64,
    },
    BoxedWord16 {
        table: Vec<u8>,
        default_tag: u64,
        default_payload: u64,
    },
    Utf8Str {
        table: Vec<u8>,
        blob: Vec<u8>,
        default_desc: u64,
    },
}

pub(super) struct PreparedLut {
    pub(super) lo: i64,
    pub(super) span: usize,
    pub(super) pre_rc: Vec<RcOp>,
    pub(super) post_rc: Vec<RcOp>,
    pub(super) table: LutTable,
}

const fn canon_f32(f: f32) -> u32 {
    if f.is_nan() {
        CANON_F32_NAN_BITS
    } else {
        f.to_bits()
    }
}

const fn canon_f64(f: f64) -> u64 {
    if f.is_nan() {
        CANON_NAN_BITS
    } else {
        f.to_bits()
    }
}

fn const_val_to_lut(cv: &ConstVal) -> Option<LutConst> {
    match cv {
        ConstVal::Unit => Some(LutConst::Unit),
        ConstVal::Bool(b) => Some(LutConst::Bool(*b)),
        ConstVal::Int(n) => n.to_i64().map(LutConst::Int),
        ConstVal::F32(f) => Some(LutConst::F32Bits(canon_f32(f.get()))),
        ConstVal::F64(f) => Some(LutConst::F64Bits(canon_f64(f.get()))),
        ConstVal::Atom(sym) => Some(LutConst::Atom(sym.0)),
        ConstVal::Str(s) => Some(LutConst::Str(s.clone())),
        ConstVal::Bytes(_) | ConstVal::Rat(_) => None,
    }
}

const fn const_scalar_to_lut(cs: ConstScalar) -> Option<LutConst> {
    match cs {
        ConstScalar::Bool(b) => Some(LutConst::Bool(b)),
        ConstScalar::Int(k) => Some(LutConst::Int(k)),
        ConstScalar::F32Bits(b) => Some(LutConst::F32Bits(canon_f32(f32::from_bits(b)))),
        ConstScalar::F64Bits(b) => Some(LutConst::F64Bits(canon_f64(f64::from_bits(b)))),
        ConstScalar::Unit => None,
    }
}

pub(super) fn lut_const_to_word(c: &LutConst) -> Option<(u64, u64)> {
    match *c {
        LutConst::Unit => Some((tag::UNIT, 0)),
        LutConst::Bool(b) => Some((tag::BOOL, u64::from(b))),
        LutConst::Int(k) => Some((tag::INT, k as u64)),
        LutConst::Atom(a) => Some((tag::ATOM, u64::from(a))),
        LutConst::F64Bits(b) => Some((tag::F64, b)),
        LutConst::F32Bits(b) => Some((tag::F64, canon_f64(f64::from(f32::from_bits(b))))),
        LutConst::Str(_) => None,
    }
}

pub(super) fn scalar_kind_and_bits(c: &LutConst) -> Option<(ScalarLutKind, u64)> {
    match *c {
        LutConst::Int(k) => Some((ScalarLutKind::Int, k as u64)),
        LutConst::Bool(b) => Some((ScalarLutKind::Bool, u64::from(b))),
        LutConst::Atom(a) => Some((ScalarLutKind::Atom, u64::from(a))),
        LutConst::F32Bits(b) => Some((ScalarLutKind::F32, u64::from(b))),
        LutConst::F64Bits(b) => Some((ScalarLutKind::F64, b)),
        LutConst::Unit | LutConst::Str(_) => None,
    }
}

fn remap_env_vid(env_aliases: &[(ValueId, ValueId)], v: ValueId) -> ValueId {
    env_aliases
        .iter()
        .find_map(|&(p, outer)| (p == v).then_some(outer))
        .unwrap_or(v)
}

fn remap_arm_vid(
    reg_params: &[ValueId],
    fwd_vids: &[ValueId],
    env_aliases: &[(ValueId, ValueId)],
    v: ValueId,
) -> Option<ValueId> {
    if let Some(pos) = reg_params.iter().position(|&p| p == v) {
        return fwd_vids.get(pos).map(|&fv| remap_env_vid(env_aliases, fv));
    }
    Some(remap_env_vid(env_aliases, v))
}

fn collect_outer_rc_ops(
    zir: &zed_zir::ZirModule,
    scope: (RegionId, ValueId),
    remap: (&[ValueId], &[ValueId], &[(ValueId, ValueId)]),
    ops: &[RcOp],
    dst: &mut Vec<RcOp>,
) -> bool {
    let (rid, res_vid) = scope;
    let (reg_params, fwd_vids, env_aliases) = remap;
    ops.iter().all(|&op| {
        let (is_dup, v) = match op {
            RcOp::Dup(v) => (true, v),
            RcOp::Drop(v) => (false, v),
            _ => return false,
        };
        let is_outer = v != res_vid
            && (zir.values.get(v).is_some_and(|vd| vd.region != rid) || reg_params.contains(&v));
        let Some(mapped) = is_outer
            .then(|| remap_arm_vid(reg_params, fwd_vids, env_aliases, v))
            .flatten()
        else {
            return false;
        };
        dst.push(if is_dup {
            RcOp::Dup(mapped)
        } else {
            RcOp::Drop(mapped)
        });
        true
    })
}

fn extract_region_const<M: Module>(
    fl: &FuncLowerCtx<'_, '_, M>,
    rid: RegionId,
    fwd_vids: &[ValueId],
    env_aliases: &[(ValueId, ValueId)],
    arm_pre: &[RcOp],
    arm_post: &[RcOp],
) -> Option<(LutConst, Vec<RcOp>, Vec<RcOp>)> {
    let (zir, rc) = (fl.mctx.zir, fl.mctx.rc);
    let (reg, rplan) = zir.regions.get(rid).zip(rc.region(rid))?;
    let res_vid = reg.results.first().copied().filter(|_| {
        reg.params.len() == fwd_vids.len()
            && reg.results.len() == 1
            && rc.region_refills(rid).is_empty()
    })?;
    let res_def = zir.values.get(res_vid)?;
    let ValueOrigin::NodeOutput {
        node: res_nid,
        index: 0,
    } = res_def.origin
    else {
        return None;
    };
    let (mut pre, mut post) = (Vec::new(), Vec::new());
    let scope = (rid, res_vid);
    let remap = (reg.params.as_slice(), fwd_vids, env_aliases);
    if !collect_outer_rc_ops(zir, scope, remap, arm_pre, &mut pre)
        || !collect_outer_rc_ops(zir, scope, remap, &rplan.entry_ops, &mut pre)
        || !collect_outer_rc_ops(zir, scope, remap, &rplan.exit_ops, &mut post)
        || !collect_outer_rc_ops(zir, scope, remap, arm_post, &mut post)
    {
        return None;
    }
    for &nid in &rplan.node_order {
        let empty = rc
            .node(nid)
            .is_none_or(|o| o.pre.is_empty() && o.post.is_empty());
        let ok_node = nid == res_nid
            || fl.mctx.opt.node(nid).is_dead
            || matches!(
                zir.nodes.get(nid).map(|n| n.kind),
                Some(NodeKind::LoadParam { .. })
            );
        if !empty || !ok_node {
            return None;
        }
    }
    let lconst = match zir.nodes.get(res_nid).map(|n| n.kind) {
        Some(NodeKind::Const(cid)) => zir.const_val(cid).and_then(const_val_to_lut)?,
        Some(_) if res_def.region == rid => fl
            .mctx
            .opt
            .node(res_nid)
            .const_fold
            .and_then(const_scalar_to_lut)?,
        _ => return None,
    };
    (!(res_def.region != rid && matches!(lconst, LutConst::Str(_)))).then_some((lconst, pre, post))
}

/// Inspects `plan` and builds a branchless `select` CMOV table (`1..=4` arms)
/// or a packed zero-relocation `.rodata` [`PreparedLut`] when pure-constant-arm
/// and uniform-RC conditions hold.
pub(super) fn prepare_lut<M: Module>(
    fl: &FuncLowerCtx<'_, '_, M>,
    plan: &SwitchPlan,
    out_reprs: &[ValRepr],
) -> Option<PreparedLut> {
    let &[out_repr] = out_reprs else {
        return None;
    };
    let mut key_map: BTreeMap<i64, usize> = BTreeMap::new();
    for (arm_idx, arm) in plan.arms.iter().enumerate() {
        for &k in &arm.keys {
            if let Entry::Vacant(slot) = key_map.entry(k) {
                slot.insert(arm_idx);
            }
        }
    }
    let cases: Vec<(i64, usize)> = key_map.into_iter().collect();
    if cases.is_empty() {
        return None;
    }
    let (lo, hi) = (cases[0].0, cases[cases.len() - 1].0);
    let span = (i128::from(hi) - i128::from(lo) + 1) as u128;
    let use_select = cases.len() <= MAX_SELECT_CASES;
    let dense_rodata = cases.len() >= MIN_BR_TABLE_CASES
        && span <= MAX_BR_TABLE_SPAN
        && (cases.len() * 8 >= span as usize || span <= 64);
    if !use_select && !dense_rodata {
        return None;
    }
    let (def_c, def_pre, def_post) = extract_region_const(
        fl,
        plan.default_rid,
        &plan.default_fwd_vids,
        &plan.default_env_aliases,
        &plan.default_prefix_rc,
        &plan.default_suffix_rc,
    )?;
    if fl.restitute_mask.is_some() && (!def_pre.is_empty() || !def_post.is_empty()) {
        return None;
    }
    let mut arm_consts: Vec<Option<LutConst>> = vec![None; plan.arms.len()];
    for &(_, idx) in &cases {
        if arm_consts[idx].is_some() {
            continue;
        }
        let arm = &plan.arms[idx];
        let (c, pre, post) = extract_region_const(
            fl,
            arm.then_rid,
            &arm.fwd_vids,
            &arm.env_aliases,
            &arm.prefix_rc,
            &arm.suffix_rc,
        )?;
        if pre != def_pre || post != def_post {
            return None;
        }
        arm_consts[idx] = Some(c);
    }
    let table = if use_select {
        build_select_table(&cases, &arm_consts, &def_c, out_repr).or_else(|| {
            dense_rodata
                .then(|| build_lut_table(&cases, lo, span as usize, &arm_consts, &def_c, out_repr))
                .flatten()
        })?
    } else {
        build_lut_table(&cases, lo, span as usize, &arm_consts, &def_c, out_repr)?
    };
    Some(PreparedLut {
        lo,
        span: span as usize,
        pre_rc: def_pre,
        post_rc: def_post,
        table,
    })
}

pub(super) fn try_emit_rodata_lut<M: Module>(
    fl: &mut FuncLowerCtx<'_, '_, M>,
    plan: &SwitchPlan,
    out_reprs: &[ValRepr],
) -> Result<Option<crate::tail_lower::RegionOutcome>, crate::CodegenError> {
    let Some(prep) = prepare_lut(fl, plan, out_reprs) else {
        return Ok(None);
    };
    super::lut_emit::emit_prepared_lut(fl, plan, prep, out_reprs[0]).map(Some)
}

#[cfg(test)]
mod tests {
    use super::{
        ConstScalar, LutConst, LutTable, ScalarLutKind, ValRepr, ValueId, build_select_table,
        collect_outer_rc_ops, const_scalar_to_lut, lut_const_to_word, remap_arm_vid, remap_env_vid,
        scalar_kind_and_bits,
    };

    #[test]
    fn lut_scalar_word_and_select_conversions_cover_all_variants() {
        assert_eq!(
            remap_env_vid(&[(ValueId(3), ValueId(9))], ValueId(3)),
            ValueId(9)
        );
        assert_eq!(
            remap_env_vid(&[(ValueId(3), ValueId(9))], ValueId(4)),
            ValueId(4)
        );
        assert_eq!(
            remap_arm_vid(
                &[ValueId(1)],
                &[ValueId(2)],
                &[(ValueId(2), ValueId(8))],
                ValueId(1)
            ),
            Some(ValueId(8))
        );
        assert_eq!(const_scalar_to_lut(ConstScalar::Unit), None);
        assert_eq!(
            const_scalar_to_lut(ConstScalar::F64Bits(0)),
            Some(LutConst::F64Bits(0))
        );
        assert_eq!(
            const_scalar_to_lut(ConstScalar::Bool(true)),
            Some(LutConst::Bool(true))
        );
        assert_eq!(
            const_scalar_to_lut(ConstScalar::Int(7)),
            Some(LutConst::Int(7))
        );
        assert!(const_scalar_to_lut(ConstScalar::F32Bits(1.5f32.to_bits())).is_some());
        assert_eq!(LutConst::Unit.as_str(), None);
        assert_eq!(LutConst::Str("ok".to_owned()).as_str(), Some("ok"));
        assert!(lut_const_to_word(&LutConst::Unit).is_some());
        assert!(lut_const_to_word(&LutConst::Str("ok".to_owned())).is_none());
        assert_eq!(scalar_kind_and_bits(&LutConst::Unit), None);
        assert_eq!(scalar_kind_and_bits(&LutConst::Str("s".to_owned())), None);
        assert_eq!(
            scalar_kind_and_bits(&LutConst::Int(9)),
            Some((ScalarLutKind::Int, 9))
        );
        let sel = build_select_table(
            &[(10, 0), (500, 1)],
            &[Some(LutConst::Int(1)), Some(LutConst::Int(-1))],
            &LutConst::Int(0),
            ValRepr::UnboxedI64,
        );
        assert!(matches!(sel, Some(LutTable::SelectScalar { .. })));
        let word_sel = build_select_table(
            &[(10, 0)],
            &[Some(LutConst::Int(1))],
            &LutConst::Unit,
            ValRepr::BoxedWord,
        );
        assert!(matches!(word_sel, Some(LutTable::SelectWord { .. })));
        let empty = zed_zir::ZirModule::new();
        let mut dst = Vec::new();
        assert!(collect_outer_rc_ops(
            &empty,
            (zed_zir::RegionId(1), ValueId(9)),
            (&[ValueId(1)], &[ValueId(2)], &[(ValueId(2), ValueId(8))]),
            &[super::RcOp::Dup(ValueId(1)), super::RcOp::Drop(ValueId(1))],
            &mut dst,
        ));
        assert_eq!(
            dst,
            vec![super::RcOp::Dup(ValueId(8)), super::RcOp::Drop(ValueId(8))]
        );
        assert!(!collect_outer_rc_ops(
            &empty,
            (zed_zir::RegionId(1), ValueId(9)),
            (&[], &[], &[]),
            &[super::RcOp::TryReuse {
                from: ValueId(1),
                target_node: zed_zir::NodeId(0)
            }],
            &mut dst,
        ));
        assert!(!collect_outer_rc_ops(
            &empty,
            (zed_zir::RegionId(1), ValueId(9)),
            (&[], &[], &[]),
            &[super::RcOp::Drop(ValueId(9))],
            &mut dst,
        ));
    }
}
