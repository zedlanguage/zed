//! Constant-arm analysis and zero-relocation `.rodata` lookup-table (`LUT`)
//! packing for dense pure-constant switches (`Scalar8`, `BoxedWord16`, `Utf8Str`).

#![forbid(unsafe_code)]

use std::collections::BTreeMap;
use std::collections::btree_map::Entry;

use cranelift_module::Module;
use zed_hash::FastHashMap;
use zed_num::CANON_F32_NAN_BITS;
use zed_rt::{CANON_NAN_BITS, tag};
use zed_zir::{ConstVal, NodeKind, RcOp, RegionId, ValueId, ValueOrigin};

use crate::abi_map::ValRepr;
use crate::match_plan::SwitchPlan;
use crate::proof_opts::ConstScalar;
use crate::ssa_lower::FuncLowerCtx;

use super::{MAX_BR_TABLE_SPAN, MIN_BR_TABLE_CASES};

#[derive(Clone, Debug, PartialEq, Eq)]
enum LutConst {
    Unit,
    Bool(bool),
    Int(i64),
    F32Bits(u32),
    F64Bits(u64),
    Atom(u32),
    Str(String),
}

impl LutConst {
    fn as_str(&self) -> Option<&str> {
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
        ConstScalar::Unit | ConstScalar::F64Bits(_) => None,
    }
}

fn lut_const_to_word(c: &LutConst) -> Option<(u64, u64)> {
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

fn scalar_kind_and_bits(c: &LutConst) -> Option<(ScalarLutKind, u64)> {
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

fn extract_region_const<M: Module>(
    fl: &FuncLowerCtx<'_, '_, M>,
    rid: RegionId,
    env_aliases: &[(ValueId, ValueId)],
    arm_pre: &[RcOp],
    arm_post: &[RcOp],
) -> Option<(LutConst, Vec<RcOp>, Vec<RcOp>)> {
    let (zir, rc) = (fl.mctx.zir, fl.mctx.rc);
    let (reg, rplan) = zir.regions.get(rid).zip(rc.region(rid))?;
    let res_vid = reg.results.first().copied().filter(|_| {
        reg.params.is_empty() && reg.results.len() == 1 && rc.region_refills(rid).is_empty()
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
    let push_outer = |ops: &[RcOp], dst: &mut Vec<RcOp>| -> bool {
        ops.iter().all(|&op| match op {
            RcOp::Dup(v)
                if v != res_vid && zir.values.get(v).is_some_and(|vd| vd.region != rid) =>
            {
                dst.push(RcOp::Dup(remap_env_vid(env_aliases, v)));
                true
            }
            RcOp::Drop(v)
                if v != res_vid && zir.values.get(v).is_some_and(|vd| vd.region != rid) =>
            {
                dst.push(RcOp::Drop(remap_env_vid(env_aliases, v)));
                true
            }
            _ => false,
        })
    };
    if !push_outer(arm_pre, &mut pre)
        || !push_outer(&rplan.entry_ops, &mut pre)
        || !push_outer(&rplan.exit_ops, &mut post)
        || !push_outer(arm_post, &mut post)
    {
        return None;
    }
    for &nid in &rplan.node_order {
        let empty = rc
            .node(nid)
            .is_none_or(|o| o.pre.is_empty() && o.post.is_empty());
        if !empty || (nid != res_nid && !fl.mctx.opt.node(nid).is_dead) {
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

fn intern_str_entry<'a>(
    s: &'a str,
    blob: &mut Vec<u8>,
    dedup: &mut FastHashMap<&'a str, u64>,
) -> Option<u64> {
    if let Some(&d) = dedup.get(s) {
        return Some(d);
    }
    let _ = blob
        .len()
        .checked_add(s.len())
        .and_then(|end| u32::try_from(end).ok())?;
    let desc = ((blob.len() as u64) << 32) | (s.len() as u64);
    blob.extend_from_slice(s.as_bytes());
    dedup.insert(s, desc);
    Some(desc)
}

fn fill_u64_table(
    span: usize,
    lo: i64,
    default_bits: u64,
    cases: &[(i64, usize)],
    arm_bits: &[u64],
) -> Vec<u8> {
    let mut table = Vec::with_capacity(span * 8);
    for _ in 0..span {
        table.extend_from_slice(&default_bits.to_le_bytes());
    }
    for &(k, idx) in cases {
        let off = ((i128::from(k) - i128::from(lo)) as usize) * 8;
        table[off..off + 8].copy_from_slice(&arm_bits[idx].to_le_bytes());
    }
    table
}

fn build_boxed_word16_table(
    cases: &[(i64, usize)],
    lo: i64,
    span: usize,
    arm_consts: &[Option<LutConst>],
    default_const: &LutConst,
    out_repr: ValRepr,
) -> Option<LutTable> {
    let (default_tag, default_payload) = (out_repr == ValRepr::BoxedWord)
        .then(|| lut_const_to_word(default_const))
        .flatten()?;
    let arm_words: Vec<(u64, u64)> = arm_consts
        .iter()
        .map(|c| {
            c.as_ref()
                .map_or(Some((default_tag, default_payload)), lut_const_to_word)
        })
        .collect::<Option<Vec<_>>>()?;
    let mut table = Vec::with_capacity(span * 16);
    for _ in 0..span {
        table.extend_from_slice(&default_tag.to_le_bytes());
        table.extend_from_slice(&default_payload.to_le_bytes());
    }
    for &(k, idx) in cases {
        let (t, p) = arm_words[idx];
        let off = ((i128::from(k) - i128::from(lo)) as usize) * 16;
        table[off..off + 8].copy_from_slice(&t.to_le_bytes());
        table[off + 8..off + 16].copy_from_slice(&p.to_le_bytes());
    }
    Some(LutTable::BoxedWord16 {
        table,
        default_tag,
        default_payload,
    })
}

fn build_lut_table(
    cases: &[(i64, usize)],
    lo: i64,
    span: usize,
    arm_consts: &[Option<LutConst>],
    default_const: &LutConst,
    out_repr: ValRepr,
) -> Option<LutTable> {
    if out_repr == ValRepr::BoxedWord
        && let LutConst::Str(def_s) = default_const
        && cases
            .iter()
            .all(|&(_, i)| arm_consts[i].as_ref().and_then(LutConst::as_str).is_some())
    {
        let (mut blob, mut dedup) = (Vec::new(), FastHashMap::default());
        let default_desc = intern_str_entry(def_s, &mut blob, &mut dedup)?;
        let arm_descs: Vec<u64> = arm_consts
            .iter()
            .map(|c| {
                c.as_ref()
                    .and_then(LutConst::as_str)
                    .map_or(Some(default_desc), |s| {
                        intern_str_entry(s, &mut blob, &mut dedup)
                    })
            })
            .collect::<Option<Vec<_>>>()?;
        let table = fill_u64_table(span, lo, default_desc, cases, &arm_descs);
        return Some(LutTable::Utf8Str {
            table,
            blob,
            default_desc,
        });
    }
    if let Some((def_kind, def_bits)) = scalar_kind_and_bits(default_const)
        && cases.iter().all(|&(_, i)| {
            arm_consts[i]
                .as_ref()
                .and_then(scalar_kind_and_bits)
                .is_some_and(|(k, _)| k == def_kind)
        })
    {
        let arm_bits: Vec<u64> = arm_consts
            .iter()
            .map(|c| {
                c.as_ref()
                    .and_then(scalar_kind_and_bits)
                    .map_or(def_bits, |(_, b)| b)
            })
            .collect();
        let table = fill_u64_table(span, lo, def_bits, cases, &arm_bits);
        return Some(LutTable::Scalar8 {
            kind: def_kind,
            table,
            default_bits: def_bits,
        });
    }
    build_boxed_word16_table(cases, lo, span, arm_consts, default_const, out_repr)
}

/// Inspects `plan` and builds a packed zero-relocation `.rodata` [`PreparedLut`]
/// when the dense-span, pure-constant-arm, and uniform-RC conditions hold.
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
    if cases.len() < MIN_BR_TABLE_CASES {
        return None;
    }
    let (lo, hi) = (cases[0].0, cases[cases.len() - 1].0);
    let span = (i128::from(hi) - i128::from(lo) + 1) as u128;
    if span > MAX_BR_TABLE_SPAN || !(cases.len() * 4 >= span as usize || span <= 16) {
        return None;
    }
    let (def_c, def_pre, def_post) = extract_region_const(
        fl,
        plan.default_rid,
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
            &arm.env_aliases,
            &arm.prefix_rc,
            &arm.suffix_rc,
        )?;
        if pre != def_pre || post != def_post {
            return None;
        }
        arm_consts[idx] = Some(c);
    }
    let table = build_lut_table(&cases, lo, span as usize, &arm_consts, &def_c, out_repr)?;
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
        ConstScalar, LutConst, ScalarLutKind, ValueId, const_scalar_to_lut, lut_const_to_word,
        remap_env_vid, scalar_kind_and_bits,
    };

    #[test]
    fn lut_scalar_and_word_conversions_cover_all_variants() {
        assert_eq!(
            remap_env_vid(&[(ValueId(3), ValueId(9))], ValueId(3)),
            ValueId(9)
        );
        assert_eq!(
            remap_env_vid(&[(ValueId(3), ValueId(9))], ValueId(4)),
            ValueId(4)
        );
        assert_eq!(const_scalar_to_lut(ConstScalar::Unit), None);
        assert_eq!(const_scalar_to_lut(ConstScalar::F64Bits(0)), None);
        assert_eq!(
            const_scalar_to_lut(ConstScalar::Bool(true)),
            Some(LutConst::Bool(true))
        );
        assert_eq!(
            const_scalar_to_lut(ConstScalar::Int(7)),
            Some(LutConst::Int(7))
        );
        assert!(const_scalar_to_lut(ConstScalar::F32Bits(1.5f32.to_bits())).is_some());
        assert!(lut_const_to_word(&LutConst::Unit).is_some());
        assert!(lut_const_to_word(&LutConst::Str("ok".to_owned())).is_none());
        assert_eq!(scalar_kind_and_bits(&LutConst::Unit), None);
        assert_eq!(scalar_kind_and_bits(&LutConst::Str("s".to_owned())), None);
        assert_eq!(
            scalar_kind_and_bits(&LutConst::Int(9)),
            Some((ScalarLutKind::Int, 9))
        );
    }
}

#[cfg(test)]
mod c5_lut_tests {
    use super::*;

    #[test]
    fn c5_lut_scalar_none() {
        assert!(const_scalar_to_lut(ConstScalar::Unit).is_none());
        assert!(const_scalar_to_lut(ConstScalar::F64Bits(0)).is_none());
    }
}
