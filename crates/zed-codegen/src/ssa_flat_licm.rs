//! Loop-invariant `FlatI64`/`FlatF64` header, tag, and length hoisting across
//! structured `Theta` pre-headers (`0` `unsafe`).

#![forbid(unsafe_code)]

use cranelift_codegen::ir::condcodes::IntCC;
use cranelift_codegen::ir::{Block, BlockArg, InstBuilder, MachMemFlags, Value, types};
use cranelift_module::Module;
use zed_hash::{FastHashMap, FastHashSet};
use zed_rt::{ObjTag, tag};
use zed_zir::{NodeKind, PrimOp, RegionId, ValueId, ZirModule, ZirType};

use crate::abi_map::{SsaVal, ValRepr, box_to_word};
use crate::proof_opts::ModuleOptPlan;
use crate::ssa_flat_header_licm::resolve_alias;
use crate::ssa_flat_vec::{FLAT_LEN_OFF, FLAT_TAG_OFF, emit_flat_get_load, guard_step};
use crate::ssa_lower::FuncLowerCtx;
use crate::ssa_lower_frame::push_child_regions;

const MAX_HOISTED_PER_THETA: usize = 16;

/// Pre-header-hoisted `FlatI64`/`FlatF64` pointer and effective length.
#[derive(Clone, Copy, Debug)]
pub(crate) struct HoistedFlatArray {
    pub(crate) ptr: Value,
    pub(crate) eff_len: Value,
    pub(crate) want_tag: ObjTag,
}

/// Active loop-invariant hoisted flat-array descriptors scoped to enclosing `Theta`s.
#[derive(Clone, Debug, Default)]
pub(crate) struct FlatLicmCache {
    entries: FastHashMap<ValueId, HoistedFlatArray>,
}

/// Restoration token returned by [`hoist_theta_flat_arrays`] to pop entries on loop exit.
pub(crate) struct FlatLicmScope {
    saved: Vec<(ValueId, Option<HoistedFlatArray>)>,
}

impl FlatLicmScope {
    pub(crate) fn empty() -> Self {
        Self { saved: Vec::new() }
    }
    pub(crate) fn from_saved(saved: Vec<(ValueId, Option<HoistedFlatArray>)>) -> Self {
        Self { saved }
    }
}

impl FlatLicmCache {
    /// Looks up a hoisted descriptor matching `vid` and the requested element `out_repr`.
    #[must_use]
    pub(crate) fn lookup(&self, vid: ValueId, out_repr: ValRepr) -> Option<HoistedFlatArray> {
        let entry = *self.entries.get(&vid)?;
        let ok = matches!(
            (entry.want_tag, out_repr),
            (ObjTag::FlatI64, ValRepr::UnboxedI64 | ValRepr::BoxedWord)
                | (ObjTag::FlatF64, ValRepr::UnboxedF64 | ValRepr::BoxedWord)
        );
        ok.then_some(entry)
    }

    pub(crate) fn lookup_exact(&self, vid: ValueId, want_tag: ObjTag) -> Option<HoistedFlatArray> {
        let entry = *self.entries.get(&vid)?;
        (entry.want_tag == want_tag).then_some(entry)
    }

    pub(crate) fn has_matching(&self, vid: ValueId, want_tag: ObjTag) -> bool {
        self.entries
            .get(&vid)
            .is_some_and(|e| e.want_tag == want_tag)
    }

    pub(crate) fn has_any(&self, vid: ValueId) -> bool {
        self.entries.contains_key(&vid)
    }

    pub(crate) fn insert_entry(
        &mut self,
        vid: ValueId,
        entry: HoistedFlatArray,
    ) -> Option<HoistedFlatArray> {
        self.entries.insert(vid, entry)
    }

    pub(crate) fn clear(&mut self) {
        self.entries.clear();
    }

    pub(crate) fn restore(&mut self, scope: FlatLicmScope) {
        for (vid, prev) in scope.saved.into_iter().rev() {
            if let Some(entry) = prev {
                self.entries.insert(vid, entry);
            } else {
                self.entries.remove(&vid);
            }
        }
    }
}

const fn repr_to_flat_tag(repr: ValRepr) -> Option<ObjTag> {
    match repr {
        ValRepr::UnboxedI64 => Some(ObjTag::FlatI64),
        ValRepr::UnboxedF64 => Some(ObjTag::FlatF64),
        _ => None,
    }
}

pub(crate) fn zir_type_to_flat_tag(ty: &ZirType) -> Option<ObjTag> {
    match ty {
        ZirType::Int => Some(ObjTag::FlatI64),
        ZirType::F64 => Some(ObjTag::FlatF64),
        ZirType::Array(elem) => zir_type_to_flat_tag(elem),
        ZirType::Union(arms) => {
            let mut found = None;
            for arm in arms {
                if matches!(arm, ZirType::Atom(_)) {
                    continue;
                }
                let t = zir_type_to_flat_tag(arm)?;
                if found.is_some_and(|prev| prev != t) {
                    return None;
                }
                found = Some(t);
            }
            found
        }
        _ => None,
    }
}

pub(crate) fn expected_flat_tag(
    zir: &ZirModule,
    opt: &ModuleOptPlan,
    out_vid: ValueId,
    coll_vid: ValueId,
) -> Option<ObjTag> {
    repr_to_flat_tag(opt.repr(out_vid))
        .or_else(|| {
            zir.edge_fact(out_vid)
                .and_then(|f| zir_type_to_flat_tag(&f.ty))
        })
        .or_else(|| {
            zir.edge_fact(coll_vid)
                .and_then(|f| zir_type_to_flat_tag(&f.ty))
        })
}

fn record_region_aliases(
    zir: &ZirModule,
    reg_params: &[ValueId],
    kind: NodeKind,
    nins: &[ValueId],
    nouts: &[ValueId],
    aliases: &mut FastHashMap<ValueId, ValueId>,
) {
    match kind {
        NodeKind::LoadParam { index } => {
            if let (Some(&pv), Some(&ov)) = (reg_params.get(index as usize), nouts.first()) {
                aliases.insert(ov, resolve_alias(aliases, pv));
            }
        }
        NodeKind::Gamma { branches } => {
            let fwd = nins.get(1..).unwrap_or(&[]);
            for &br in zir.gamma_branches(branches).unwrap_or(&[]) {
                if let Some(breg) = zir.regions.get(br) {
                    for (&p, &iv) in breg.params.iter().zip(fwd) {
                        aliases.insert(p, resolve_alias(aliases, iv));
                    }
                }
            }
        }
        NodeKind::ElseHandle { body: eb, .. } => {
            if let Some(ereg) = zir.regions.get(eb) {
                for (&p, &iv) in ereg.params.iter().zip(nins) {
                    aliases.insert(p, resolve_alias(aliases, iv));
                }
            }
        }
        NodeKind::Theta { body: tb } => {
            if let Some(treg) = zir.regions.get(tb) {
                let tnext = treg.results.get(1..).unwrap_or(&[]);
                for ((&tp, &iv), &tn) in treg.params.iter().zip(nins).zip(tnext) {
                    if tn == tp {
                        aliases.insert(tp, resolve_alias(aliases, iv));
                    }
                }
            }
        }
        _ => {}
    }
}

fn collect_theta_invariant_flat_get_groups(
    zir: &ZirModule,
    opt: &ModuleOptPlan,
    body: RegionId,
) -> Vec<(ValueId, ObjTag, Vec<ValueId>)> {
    let mut defined_inside = FastHashSet::default();
    let mut aliases: FastHashMap<ValueId, ValueId> = FastHashMap::default();
    let mut mut_arrs = FastHashSet::default();
    let mut reads: Vec<(ValueId, ObjTag)> = Vec::new();
    let mut work = vec![body];
    while let Some(rid) = work.pop() {
        let Some(reg) = zir.regions.get(rid) else {
            continue;
        };
        defined_inside.extend(reg.params.iter().copied());
        for &nid in &reg.nodes {
            let Some(node) = zir.nodes.get(nid) else {
                continue;
            };
            let nins = zir.node_inputs(nid).unwrap_or(&[]);
            let nouts = zir.node_outputs(nid).unwrap_or(&[]);
            defined_inside.extend(nouts.iter().copied());
            record_region_aliases(zir, &reg.params, node.kind, nins, nouts, &mut aliases);
            match node.kind {
                NodeKind::Prim(PrimOp::ArraySet | PrimOp::ArrayPush | PrimOp::ArrayPop) => {
                    if let Some(&arr) = nins.first() {
                        mut_arrs.insert(arr);
                        mut_arrs.insert(resolve_alias(&aliases, arr));
                    }
                }
                NodeKind::Prim(PrimOp::ArrayGet) => {
                    if let (Some(&c), Some(&o)) = (nins.first(), nouts.first())
                        && let Some(t) = expected_flat_tag(zir, opt, o, c)
                    {
                        reads.push((c, t));
                    }
                }
                NodeKind::ElseHandle { body: eb, .. } => {
                    let out_v = (nouts.len() == 1).then(|| nouts[0]);
                    let last = zir.regions.get(eb).and_then(|r| r.nodes.last().copied());
                    let coll = last.and_then(|ln| {
                        let is_get = zir
                            .nodes
                            .get(ln)
                            .is_some_and(|n| n.kind == NodeKind::Prim(PrimOp::ArrayGet));
                        is_get
                            .then(|| zir.node_inputs(ln).and_then(|ins| ins.first()).copied())
                            .flatten()
                    });
                    if let Some((c, t)) = coll
                        .zip(out_v)
                        .and_then(|(c, o)| expected_flat_tag(zir, opt, o, c).map(|t| (c, t)))
                    {
                        reads.push((c, t));
                    }
                }
                _ => {}
            }
            push_child_regions(zir, node.kind, &mut work);
        }
    }
    group_invariant_reads(&reads, &defined_inside, &aliases, &mut_arrs)
}

fn group_invariant_reads(
    reads: &[(ValueId, ObjTag)],
    defined_inside: &FastHashSet<ValueId>,
    aliases: &FastHashMap<ValueId, ValueId>,
    mut_arrs: &FastHashSet<ValueId>,
) -> Vec<(ValueId, ObjTag, Vec<ValueId>)> {
    let mut by_root: FastHashMap<ValueId, usize> = FastHashMap::default();
    let mut out: Vec<(ValueId, ObjTag, Vec<ValueId>)> = Vec::new();
    for &(raw, want_tag) in reads {
        let root = resolve_alias(aliases, raw);
        if defined_inside.contains(&root) || mut_arrs.contains(&raw) || mut_arrs.contains(&root) {
            continue;
        }
        if let Some(&slot) = by_root.get(&root) {
            if out[slot].1 == want_tag && raw != root && !out[slot].2.contains(&raw) {
                out[slot].2.push(raw);
            }
        } else if out.len() < MAX_HOISTED_PER_THETA {
            by_root.insert(root, out.len());
            out.push((
                root,
                want_tag,
                if raw != root { vec![raw] } else { Vec::new() },
            ));
        }
    }
    out
}

/// Scans `body` and nested non-lambda regions to collect loop-invariant `ArrayGet`
/// base [`ValueId`]s together with their expected [`ObjTag`].
#[cfg(test)]
pub(crate) fn collect_theta_invariant_flat_gets(
    zir: &ZirModule,
    opt: &ModuleOptPlan,
    body: RegionId,
) -> Vec<(ValueId, ObjTag)> {
    collect_theta_invariant_flat_get_groups(zir, opt, body)
        .into_iter()
        .map(|(root, tag, _)| (root, tag))
        .collect()
}

/// Emits pre-header `is_heap && obj_tag == want_tag` guards for loop-invariant
/// flat arrays in `body` and registers them (plus aliases) in `flat_licm`.
pub(crate) fn hoist_theta_flat_arrays<M: Module>(
    fl: &mut FuncLowerCtx<'_, '_, M>,
    body: RegionId,
) -> FlatLicmScope {
    if !fl.mctx.opt.enabled || fl.mctx.ct_rc_scopes.is_cryptosafe_switch(body) {
        return FlatLicmScope::empty();
    }
    let groups = collect_theta_invariant_flat_get_groups(fl.mctx.zir, fl.mctx.opt, body);
    let mut saved = Vec::new();
    for (coll_vid, want_tag, alias_vids) in groups {
        let entry = if let Some(existing) = fl
            .mctx
            .ext
            .active_frame_slots
            .flat_licm
            .lookup_exact(coll_vid, want_tag)
        {
            existing
        } else {
            let Some(&coll_v) = fl.val_map.get(coll_vid) else {
                continue;
            };
            let e = emit_preheader_flat_licm_guard(fl, coll_v, want_tag);
            let prev = fl
                .mctx
                .ext
                .active_frame_slots
                .flat_licm
                .insert_entry(coll_vid, e);
            saved.push((coll_vid, prev));
            e
        };
        for av in alias_vids {
            let cache = &mut fl.mctx.ext.active_frame_slots.flat_licm;
            if !cache.has_matching(av, want_tag) {
                saved.push((av, cache.insert_entry(av, entry)));
            }
        }
    }
    FlatLicmScope { saved }
}

fn emit_preheader_flat_licm_guard<M: Module>(
    fl: &mut FuncLowerCtx<'_, '_, M>,
    coll_v: SsaVal,
    want_tag: ObjTag,
) -> HoistedFlatArray {
    let (ct, cp) = box_to_word(&mut fl.builder, coll_v);
    let zero = fl.builder.ins().iconst(types::I64, 0);
    let (check_blk, merge_blk) = (fl.builder.create_block(), fl.builder.create_block());
    fl.builder.append_block_param(merge_blk, types::I64);
    let is_heap = fl
        .builder
        .ins()
        .icmp_imm_s(IntCC::Equal, ct, tag::HEAP_PTR as i64);
    fl.builder
        .ins()
        .brif(is_heap, check_blk, &[], merge_blk, &[BlockArg::Value(zero)]);
    fl.builder.switch_to_block(check_blk);
    fl.builder.seal_block(check_blk);
    let mf = MachMemFlags::trusted();
    let obj_tag = fl.builder.ins().uload8(types::I64, mf, cp, FLAT_TAG_OFF);
    let tag_ok = fl
        .builder
        .ins()
        .icmp_imm_s(IntCC::Equal, obj_tag, want_tag as i64);
    let len = fl.builder.ins().uload32(mf, cp, FLAT_LEN_OFF);
    let eff_len = fl.builder.ins().select(tag_ok, len, zero);
    fl.builder
        .ins()
        .jump(merge_blk, &[BlockArg::Value(eff_len)]);
    fl.builder.switch_to_block(merge_blk);
    fl.builder.seal_block(merge_blk);
    HoistedFlatArray {
        ptr: cp,
        eff_len: fl.builder.block_params(merge_blk)[0],
        want_tag,
    }
}

/// Emits the single-branch hoisted `FlatI64`/`FlatF64` load inside a `Theta` body.
pub(crate) fn emit_hoisted_flat_get<M: Module>(
    fl: &mut FuncLowerCtx<'_, '_, M>,
    entry: HoistedFlatArray,
    idx_ok: Option<Value>,
    idx_reg: Value,
    out_repr: ValRepr,
    slow_blk: Block,
) -> SsaVal {
    if idx_ok.is_none() && fl.mctx.ext.o15b.fast_loop_arrs.contains(&entry.ptr) {
        return crate::ssa_ctrl::ssa_theta_fast_loop::ssa_fast_loop_opt::emit_fast_loop_array_get(
            fl, entry, idx_reg, out_repr,
        );
    }
    if let Some(ok) = idx_ok {
        guard_step(&mut fl.builder, ok, slow_blk);
    }
    let in_b = fl
        .builder
        .ins()
        .icmp(IntCC::UnsignedLessThan, idx_reg, entry.eff_len);
    guard_step(&mut fl.builder, in_b, slow_blk);
    let tag_val = fl.builder.ins().iconst(types::I64, entry.want_tag as i64);
    emit_flat_get_load(&mut fl.builder, entry.ptr, idx_reg, tag_val, out_repr)
}

#[cfg(test)]
mod tests {
    use super::*;
    use cranelift_codegen::ir::Value as ClifVal;
    use zed_zir::{IdSpan, Node, NodeId, Region, RegionKind, ValueId};

    #[test]
    fn flat_licm_cache_lookup_restore_and_clear() {
        let mut cache = FlatLicmCache::default();
        let v0 = ValueId(0);
        let e_i64 = HoistedFlatArray {
            ptr: ClifVal::from_u32(1),
            eff_len: ClifVal::from_u32(2),
            want_tag: ObjTag::FlatI64,
        };
        let e_f64 = HoistedFlatArray {
            ptr: ClifVal::from_u32(3),
            eff_len: ClifVal::from_u32(4),
            want_tag: ObjTag::FlatF64,
        };
        cache.entries.insert(v0, e_i64);
        assert!(cache.has_matching(v0, ObjTag::FlatI64));
        assert!(cache.lookup_exact(v0, ObjTag::FlatI64).is_some());
        assert!(cache.lookup_exact(v0, ObjTag::FlatF64).is_none());
        assert!(!cache.has_matching(v0, ObjTag::FlatF64));
        assert!(cache.lookup(v0, ValRepr::UnboxedI64).is_some());
        assert!(cache.lookup(v0, ValRepr::UnboxedF64).is_none());
        let prev = cache.entries.insert(v0, e_f64);
        assert!(cache.lookup(v0, ValRepr::UnboxedF64).is_some());
        cache.restore(FlatLicmScope {
            saved: vec![(v0, prev)],
        });
        assert!(cache.lookup(v0, ValRepr::UnboxedI64).is_some());
        cache.clear();
        assert!(cache.lookup(v0, ValRepr::UnboxedI64).is_none());
        assert_eq!(repr_to_flat_tag(ValRepr::UnboxedI64), Some(ObjTag::FlatI64));
        assert_eq!(repr_to_flat_tag(ValRepr::UnboxedF64), Some(ObjTag::FlatF64));
        assert_eq!(repr_to_flat_tag(ValRepr::BoxedWord), None);
    }

    #[test]
    fn collect_theta_invariant_flat_gets_handles_cap_and_malformed_ids() {
        let mut zir = ZirModule::new();
        let mut opt =
            crate::proof_opts::analyze_module_opts(&zir, &zed_zir::ModuleRcPlan::default(), true);
        let r0 = zir.regions.push(Region {
            kind: RegionKind::ThetaBody,
            params: vec![],
            nodes: vec![NodeId(999)],
            results: vec![],
        });
        assert!(collect_theta_invariant_flat_gets(&zir, &opt, RegionId(999)).is_empty());
        for i in 0..(MAX_HOISTED_PER_THETA + 2) {
            let (base, idx, ov) = (
                ValueId((i * 2 + 100) as u32),
                ValueId((i * 2 + 101) as u32),
                ValueId((i * 2 + 200) as u32),
            );
            let in_start = zir.value_pool.len() as u32;
            zir.value_pool.extend_from_slice(&[base, idx]);
            let out_start = zir.value_pool.len() as u32;
            zir.value_pool.push(ov);
            let nid = zir.nodes.push(Node {
                kind: NodeKind::Prim(PrimOp::ArrayGet),
                inputs: IdSpan::new(in_start, 2),
                outputs: IdSpan::new(out_start, 1),
                region: r0,
            });
            if let Some(reg) = zir.regions.get_mut(r0) {
                reg.nodes.push(nid);
            }
            opt.val_reprs.insert(ov, ValRepr::UnboxedI64);
        }
        assert_eq!(
            collect_theta_invariant_flat_gets(&zir, &opt, r0).len(),
            MAX_HOISTED_PER_THETA
        );
    }
}
