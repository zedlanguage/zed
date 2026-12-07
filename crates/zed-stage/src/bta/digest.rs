//! Canonical, α-invariant and interning-order-invariant BLAKE3 [`BtaSummary`]
//! content addressing for `R7-01/mix-eval` caching (`design/05-02 §3.1, §3.5`).

#![forbid(unsafe_code)]

use zed_ds::Id;
use zed_hash::{Digest, Domain, FastHashMap, FastHashSet, Hasher};
use zed_intern::Interner;
use zed_resolve::DefId;
use zed_zir::{FuncId, NodeId, RegionId, ZirModule};

use crate::BindingTime;
use crate::bta::shape::{HintFacetKind, ShapeTriggerTable};
use crate::bta::trick::{FiniteDomainTrick, TrickConsumerKind};
use crate::bta::{BtaConfig, DOM_BTA_SUMMARY, FuncBtaSummary, NodeBta, ValueBta};
use crate::eval_cache::hash_const_val;
use crate::residual_topo::push_child_regions;

const TAG_FUNC: u8 = 0x01;
const TAG_REGION: u8 = 0x02;
const TAG_TRIGGER_BAG: u8 = 0x03;
const TAG_TRICK: u8 = 0x04;

/// Computes a deterministic, α- and interning-order-invariant BLAKE3 digest of
/// settled BTA value/node/function classifications, static hint guards,
/// function-bound shape triggers & hint reads, admitted Jones's Trick entries,
/// and explicit staging configuration in strictly `O(V + E)`.
#[expect(
    clippy::too_many_arguments,
    reason = "digest aggregates settled value/node/func BTA, guards, triggers, func bindings, tricks, interner, and config"
)]
pub(crate) fn compute_bta_summary_digest(
    module: &ZirModule,
    values: &[ValueBta],
    nodes: &[NodeBta],
    funcs: &[FuncBtaSummary],
    static_hint_guards: &[NodeId],
    triggers: &ShapeTriggerTable,
    func_defs: &FastHashMap<FuncId, DefId>,
    tricks: &[FiniteDomainTrick],
    interner: &Interner,
    config: BtaConfig,
) -> Digest {
    let mut h = Hasher::new(Domain::Zir);
    h.write_tag(DOM_BTA_SUMMARY);
    h.write_u64(config.limits.work_limit);
    h.write_u64(config.limits.mem_limit_bytes as u64);
    h.write_u64(config.max_finite_domain_cardinality as u64);
    h.write_u32(u32::from(config.target_stage.0));
    h.write_bool(config.reject_exported_proof_return);
    h.write_u64(static_hint_guards.len() as u64);

    let mut is_guard = vec![false; module.nodes.len()];
    for &gid in static_hint_guards {
        if let Some(slot) = is_guard.get_mut(gid.index()) {
            *slot = true;
        }
    }
    let hint_reads_by_def = group_hint_reads(triggers);
    let mut bound_defs: FastHashSet<DefId> = FastHashSet::default();

    let ctx = FuncHashCtx {
        module,
        values,
        nodes,
        is_guard: &is_guard,
        triggers,
        hint_reads_by_def: &hint_reads_by_def,
    };
    let mut func_digests: Vec<Digest> = Vec::with_capacity(module.funcs.len());
    let mut rstack: Vec<RegionId> = Vec::new();
    let mut kids: Vec<RegionId> = Vec::new();
    for (fid, func) in module.funcs.iter_enumerated() {
        let fsum = funcs.get(fid.index()).copied().unwrap_or_default();
        let def_opt = func_defs.get(&fid).copied();
        if let Some(def) = def_opt {
            bound_defs.insert(def);
        }
        func_digests.push(hash_function_bta(
            &ctx,
            func.body,
            func.exported,
            fsum,
            def_opt,
            &mut rstack,
            &mut kids,
        ));
    }
    func_digests.sort_unstable();
    h.write_u64(func_digests.len() as u64);
    for fd in func_digests {
        h.write_digest(fd);
    }

    hash_unbound_triggers(&mut h, triggers, &hint_reads_by_def, &bound_defs);

    let mut trick_digests: Vec<Digest> = tricks
        .iter()
        .map(|tr| hash_trick_canonical(tr, interner))
        .collect();
    trick_digests.sort_unstable();
    h.write_u64(trick_digests.len() as u64);
    for td in trick_digests {
        h.write_digest(td);
    }
    h.finish()
}

struct FuncHashCtx<'a> {
    module: &'a ZirModule,
    values: &'a [ValueBta],
    nodes: &'a [NodeBta],
    is_guard: &'a [bool],
    triggers: &'a ShapeTriggerTable,
    hint_reads_by_def: &'a FastHashMap<DefId, Vec<u8>>,
}

fn hash_function_bta(
    ctx: &FuncHashCtx<'_>,
    body: RegionId,
    exported: bool,
    fsum: FuncBtaSummary,
    def_opt: Option<DefId>,
    rstack: &mut Vec<RegionId>,
    kids: &mut Vec<RegionId>,
) -> Digest {
    let mut fh = Hasher::new(Domain::Zir);
    fh.write_tag(TAG_FUNC);
    fh.write_bool(exported);
    hash_func_summary(&mut fh, fsum);
    if let Some(def) = def_opt {
        hash_def_triggers_and_hints(&mut fh, def, ctx.triggers, ctx.hint_reads_by_def);
    }
    rstack.clear();
    rstack.push(body);
    while let Some(rid) = rstack.pop() {
        let Some(reg) = ctx.module.regions.get(rid) else {
            continue;
        };
        fh.write_tag(TAG_REGION);
        fh.write_u64(reg.params.len() as u64);
        for &pv in &reg.params {
            hash_value_bta(
                &mut fh,
                ctx.values.get(pv.index()).copied().unwrap_or_default(),
            );
        }
        fh.write_u64(reg.nodes.len() as u64);
        for &nid in &reg.nodes {
            hash_node_bta(
                &mut fh,
                ctx.nodes.get(nid.index()).copied().unwrap_or_default(),
            );
            fh.write_bool(ctx.is_guard.get(nid.index()).copied().unwrap_or(false));
            let outs = ctx.module.node_outputs(nid).unwrap_or(&[]);
            fh.write_u64(outs.len() as u64);
            for &ov in outs {
                hash_value_bta(
                    &mut fh,
                    ctx.values.get(ov.index()).copied().unwrap_or_default(),
                );
            }
            if let Some(node) = ctx.module.nodes.get(nid) {
                kids.clear();
                push_child_regions(ctx.module, node.kind, kids);
                for &c in kids.iter().rev() {
                    rstack.push(c);
                }
            }
        }
        fh.write_u64(reg.results.len() as u64);
        for &rv in &reg.results {
            hash_value_bta(
                &mut fh,
                ctx.values.get(rv.index()).copied().unwrap_or_default(),
            );
        }
    }
    fh.finish()
}

fn group_hint_reads(triggers: &ShapeTriggerTable) -> FastHashMap<DefId, Vec<u8>> {
    let mut by_def: FastHashMap<DefId, Vec<u8>> = FastHashMap::default();
    for hr in &triggers.hint_reads {
        let tag = match hr.kind {
            HintFacetKind::Cost => 1,
            HintFacetKind::Depth => 2,
            HintFacetKind::Plan => 3,
            HintFacetKind::Zir => 4,
            HintFacetKind::Residual => 5,
        };
        by_def.entry(hr.func_def).or_default().push(tag);
    }
    for tags in by_def.values_mut() {
        tags.sort_unstable();
    }
    by_def
}

fn hash_def_triggers_and_hints(
    h: &mut Hasher,
    def: DefId,
    triggers: &ShapeTriggerTable,
    hint_reads_by_def: &FastHashMap<DefId, Vec<u8>>,
) {
    let mut tkeys: Vec<(u8, Option<u64>)> = triggers
        .triggers_for(def)
        .into_iter()
        .map(|t| (t.kind.tag(), t.param_slot.map(|s| s as u64)))
        .collect();
    tkeys.sort_unstable();
    h.write_tag(TAG_TRIGGER_BAG);
    h.write_u64(tkeys.len() as u64);
    for (tag, slot) in tkeys {
        h.write_u8(tag);
        h.write_option(slot.as_ref(), |h, &s| h.write_u64(s));
    }
    let hrs = hint_reads_by_def.get(&def).map_or(&[][..], Vec::as_slice);
    h.write_u64(hrs.len() as u64);
    for &tag in hrs {
        h.write_u8(tag);
    }
}

fn hash_unbound_triggers(
    h: &mut Hasher,
    triggers: &ShapeTriggerTable,
    hint_reads_by_def: &FastHashMap<DefId, Vec<u8>>,
    bound_defs: &FastHashSet<DefId>,
) {
    let mut defs: FastHashSet<DefId> = FastHashSet::default();
    for t in &triggers.triggers {
        if !bound_defs.contains(&t.func_def) {
            defs.insert(t.func_def);
        }
    }
    for &def in hint_reads_by_def.keys() {
        if !bound_defs.contains(&def) {
            defs.insert(def);
        }
    }
    let mut bag_digests: Vec<Digest> = defs
        .into_iter()
        .map(|def| {
            let mut bh = Hasher::new(Domain::Zir);
            hash_def_triggers_and_hints(&mut bh, def, triggers, hint_reads_by_def);
            bh.finish()
        })
        .collect();
    bag_digests.sort_unstable();
    h.write_u64(bag_digests.len() as u64);
    for bd in bag_digests {
        h.write_digest(bd);
    }
}

fn hash_func_summary(h: &mut Hasher, f: FuncBtaSummary) {
    h.write_u8(
        u8::from(f.is_pure_static_callable)
            | (u8::from(f.is_recursive) << 1)
            | (u8::from(f.introduces_untrusted) << 2)
            | (u8::from(f.introduces_secret) << 3)
            | (u8::from(f.introduces_hint) << 4),
    );
    h.write_u32(u32::from(f.min_stage.0));
}

fn hash_trick_canonical(tr: &FiniteDomainTrick, interner: &Interner) -> Digest {
    let mut h = Hasher::new(Domain::Zir);
    h.write_tag(TAG_TRICK);
    match tr.consumer {
        TrickConsumerKind::GammaScrutinee { branch_count, .. } => {
            h.write_u8(1);
            h.write_u64(branch_count as u64);
        }
        TrickConsumerKind::ApplyStaticParam {
            callee,
            param_index,
            ..
        } => {
            h.write_u8(2);
            h.write_bool(callee.is_some());
            h.write_u32(param_index);
        }
        TrickConsumerKind::PrimDispatch { op, .. } => {
            h.write_u8(3);
            zed_zir::hash::hash_prim_op(&mut h, op, interner);
        }
    }
    h.write_u64(tr.estimated_work);
    h.write_u64(tr.estimated_bytes as u64);
    h.write_u64(tr.domain_values.len() as u64);
    for cv in &tr.domain_values {
        hash_const_val(&mut h, cv, Some(interner));
    }
    h.finish()
}

fn hash_value_bta(h: &mut Hasher, vb: ValueBta) {
    h.write_u8(match vb.bt {
        BindingTime::Static => 0,
        BindingTime::Dynamic => 1,
    });
    h.write_u32(u32::from(vb.stage.0));
    h.write_u8(
        u8::from(vb.is_untrusted)
            | (u8::from(vb.is_secret) << 1)
            | (u8::from(vb.is_hint) << 2)
            | (u8::from(vb.is_proof) << 3),
    );
}

fn hash_node_bta(h: &mut Hasher, nb: NodeBta) {
    h.write_u8(match nb.bt {
        BindingTime::Static => 0,
        BindingTime::Dynamic => 1,
    });
    h.write_u32(u32::from(nb.stage.0));
    h.write_u8(
        u8::from(nb.is_pure)
            | (u8::from(nb.is_untrusted) << 1)
            | (u8::from(nb.is_secret) << 2)
            | (u8::from(nb.is_hint) << 3)
            | (u8::from(nb.is_proof) << 4),
    );
}
