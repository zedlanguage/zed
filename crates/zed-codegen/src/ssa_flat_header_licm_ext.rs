//! Companion helpers for [`super`] populating `flat_licm` for loop-invariant
//! carried read-only arrays (and their aliases), emitting preheader flat-header
//! loads, and sharing `ArrayLen` headers from verified mutable flat vectors
//! (`#![forbid(unsafe_code)]`).

#![forbid(unsafe_code)]

use cranelift_codegen::ir::condcodes::IntCC;
use cranelift_codegen::ir::{InstBuilder, MachMemFlags, Value, types};
use cranelift_module::Module;
use zed_hash::FastHashMap;
use zed_rt::{ObjTag, tag};
use zed_zir::{NodeKind, PrimOp, RegionId, ValueId, ZirModule};

use super::{BodyArrayScan, HoistedFlatHeader, resolve_alias};
use crate::ssa_flat_licm::{HoistedFlatArray, expected_flat_tag};
use crate::ssa_flat_vec::{FLAT_LEN_OFF, FLAT_TAG_OFF};
use crate::ssa_lower::FuncLowerCtx;
use crate::ssa_lower_frame::push_child_regions;

/// Emits preheader `HEAP_PTR && obj_tag ∈ {FlatI64, FlatF64}` header loads.
pub(super) fn emit_preheader_flat_header<M: Module>(
    fl: &mut FuncLowerCtx<'_, '_, M>,
    ct: Value,
    cp: Value,
) -> HoistedFlatHeader {
    let done_blk = fl.builder.create_block();
    fl.builder.append_block_param(done_blk, types::I64);
    fl.builder.append_block_param(done_blk, types::I64);
    let not_flat_blk = fl.builder.create_block();
    fl.builder.set_cold_block(not_flat_blk);
    let load_len_blk = fl.builder.create_block();
    let check_tag_blk = fl.builder.create_block();
    let is_heap = fl
        .builder
        .ins()
        .icmp_imm_s(IntCC::Equal, ct, tag::HEAP_PTR as i64);
    fl.builder
        .ins()
        .brif(is_heap, check_tag_blk, &[], not_flat_blk, &[]);
    fl.builder.switch_to_block(check_tag_blk);
    fl.builder.seal_block(check_tag_blk);
    let mf = MachMemFlags::trusted();
    let obj_tag = fl.builder.ins().uload8(types::I64, mf, cp, FLAT_TAG_OFF);
    let delta = fl
        .builder
        .ins()
        .iadd_imm_s(obj_tag, -(ObjTag::FlatI64 as i64));
    let is_flat = fl
        .builder
        .ins()
        .icmp_imm_u(IntCC::UnsignedLessThanOrEqual, delta, 1);
    fl.builder
        .ins()
        .brif(is_flat, load_len_blk, &[], not_flat_blk, &[]);
    fl.builder.switch_to_block(load_len_blk);
    fl.builder.seal_block(load_len_blk);
    let len = fl.builder.ins().uload32(mf, cp, FLAT_LEN_OFF);
    fl.builder
        .ins()
        .jump(done_blk, &[obj_tag.into(), len.into()]);
    fl.builder.switch_to_block(not_flat_blk);
    fl.builder.seal_block(not_flat_blk);
    let zero = fl.builder.ins().iconst(types::I64, 0);
    fl.builder.ins().jump(done_blk, &[zero.into(), zero.into()]);
    fl.builder.switch_to_block(done_blk);
    fl.builder.seal_block(done_blk);
    let params = fl.builder.block_params(done_blk);
    HoistedFlatHeader {
        obj_tag: params[0],
        len: params[1],
    }
}

/// Maps each root `ValueId` (resolved through `aliases`) to its consistent
/// expected flat [`ObjTag`] and all `ValueId`s (root + aliases) read via `ArrayGet`.
pub(super) fn collect_read_get_tags(
    zir: &ZirModule,
    opt: &crate::proof_opts::ModuleOptPlan,
    body: RegionId,
    aliases: &FastHashMap<ValueId, ValueId>,
) -> FastHashMap<ValueId, (ObjTag, Vec<ValueId>)> {
    let mut tags: FastHashMap<ValueId, Option<(ObjTag, Vec<ValueId>)>> = FastHashMap::default();
    let mut work = vec![body];
    while let Some(rid) = work.pop() {
        let Some(reg) = zir.regions.get(rid) else {
            continue;
        };
        for &nid in &reg.nodes {
            let Some(node) = zir.nodes.get(nid) else {
                continue;
            };
            let cand = match node.kind {
                NodeKind::Prim(PrimOp::ArrayGet) => {
                    let c = zir.node_inputs(nid).and_then(|ins| ins.first()).copied();
                    let o = zir.node_outputs(nid).and_then(|outs| outs.first()).copied();
                    c.zip(o)
                        .and_then(|(cv, ov)| expected_flat_tag(zir, opt, ov, cv).map(|t| (cv, t)))
                }
                NodeKind::ElseHandle { body: eb, .. } => {
                    let o = zir
                        .node_outputs(nid)
                        .filter(|os| os.len() == 1)
                        .map(|os| os[0]);
                    let last = zir.regions.get(eb).and_then(|r| r.nodes.last().copied());
                    let c = last.and_then(|ln| {
                        let is_get = zir
                            .nodes
                            .get(ln)
                            .is_some_and(|n| n.kind == NodeKind::Prim(PrimOp::ArrayGet));
                        is_get
                            .then(|| zir.node_inputs(ln).and_then(|ins| ins.first()).copied())
                            .flatten()
                    });
                    c.zip(o)
                        .and_then(|(cv, ov)| expected_flat_tag(zir, opt, ov, cv).map(|t| (cv, t)))
                }
                _ => None,
            };
            if let Some((raw, wt)) = cand {
                let root = resolve_alias(aliases, raw);
                match tags.entry(root) {
                    std::collections::hash_map::Entry::Vacant(e) => {
                        let mut vids = vec![root];
                        if raw != root {
                            vids.push(raw);
                        }
                        e.insert(Some((wt, vids)));
                    }
                    std::collections::hash_map::Entry::Occupied(mut e) => {
                        if let Some((prev_t, vids)) = e.get_mut() {
                            if *prev_t != wt {
                                *e.get_mut() = None;
                            } else if !vids.contains(&raw) {
                                vids.push(raw);
                            }
                        }
                    }
                }
            }
            push_child_regions(zir, node.kind, &mut work);
        }
    }
    tags.into_iter()
        .filter_map(|(k, v)| v.map(|pair| (k, pair)))
        .collect()
}

/// Derives a single-branch [`HoistedFlatArray`] from an already-hoisted
/// [`HoistedFlatHeader`] (zero memory loads, zero branches) and registers `vids`
/// in `fl.mctx.ext.active_frame_slots.flat_licm`.
pub(super) fn bind_flat_licm_from_header<M: Module>(
    fl: &mut FuncLowerCtx<'_, '_, M>,
    cp: Value,
    hdr: HoistedFlatHeader,
    want_tag: ObjTag,
    vids: &[ValueId],
    undo: &mut Vec<(ValueId, Option<HoistedFlatArray>)>,
) {
    let missing: Vec<ValueId> = vids
        .iter()
        .copied()
        .filter(|&vid| {
            !fl.mctx
                .ext
                .active_frame_slots
                .flat_licm
                .has_matching(vid, want_tag)
        })
        .collect();
    if missing.is_empty() {
        return;
    }
    let zero = fl.builder.ins().iconst(types::I64, 0);
    let tag_ok = fl
        .builder
        .ins()
        .icmp_imm_s(IntCC::Equal, hdr.obj_tag, want_tag as i64);
    let eff_len = fl.builder.ins().select(tag_ok, hdr.len, zero);
    let entry = HoistedFlatArray {
        ptr: cp,
        eff_len,
        want_tag,
    };
    for vid in missing {
        let prev = fl
            .mctx
            .ext
            .active_frame_slots
            .flat_licm
            .insert_entry(vid, entry);
        undo.push((vid, prev));
    }
}

/// Shares preheader-verified `(obj_tag, len)` from `hoisted_mut_flat_vecs` into
/// `param_bindings` for `invariant_ok` mutable arrays so `ArrayLen` avoids
/// per-iteration header loads.
pub(super) fn bind_mut_invariant_len_headers<M: Module>(
    fl: &FuncLowerCtx<'_, '_, M>,
    body_params: &[ValueId],
    scan: &BodyArrayScan,
    param_bindings: &mut Vec<(usize, HoistedFlatHeader)>,
) {
    for (k, &pv) in body_params.iter().enumerate() {
        if !scan.len_arrs.contains(&pv) {
            continue;
        }
        if let Some(mh) = fl.mctx.ext.hoisted_mut_flat_vecs.get(pv)
            && mh.invariant_ok.is_some()
        {
            param_bindings.push((
                k,
                HoistedFlatHeader {
                    obj_tag: mh.obj_tag,
                    len: mh.len,
                },
            ));
        }
    }
}
