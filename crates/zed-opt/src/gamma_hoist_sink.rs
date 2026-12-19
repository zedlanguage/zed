//! General `Gamma` common-expression hoisting and single-branch sinking (`O(V + E)`).

#![forbid(unsafe_code)]

use zed_ds::Id;
use zed_hash::{FastHashMap, FastHashSet};
use zed_span::Span;
use zed_zir::{
    ConstId, ConstVal, EdgeFact, Node, NodeId, NodeKind, PrimOp, Purity, RegionId, ValueId,
    ValueOrigin, ZirError, ZirModule, ZirType, validate_module,
};

use crate::loop_record_sroa::neutralize_dead_node;
use crate::wave_o8_util::{
    alloc_value, collect_used_values_in_region_tree as used_in_tree,
    compute_region_preorder_and_crypto as preorder_crypto, domain_i128_bounds_of as bounds,
    push_value_pool as push_vals, rewrite_uses_map_in_region_tree as rw_tree,
};

/// Summary metrics returned by [`hoist_and_sink_gamma`].
#[derive(Clone, Copy, Debug, Default, PartialEq, Eq)]
pub struct GammaHoistSinkReport {
    /// Non-`@cryptosafe` `Gamma` nodes inspected.
    pub gammas_inspected: usize,
    /// `Gamma` nodes skipped due to `@cryptosafe` regions.
    pub cryptosafe_skipped: usize,
    /// Shared pure scalar `Prim` nodes hoisted above a `Gamma`.
    pub nodes_hoisted: usize,
    /// Single-branch pure scalar `Prim` nodes sunk into a `Gamma` branch.
    pub nodes_sunk: usize,
}

impl GammaHoistSinkReport {
    /// Returns `true` when at least one node was hoisted or sunk.
    #[must_use]
    pub const fn changed(&self) -> bool {
        self.nodes_hoisted > 0 || self.nodes_sunk > 0
    }
}

/// Validates `module`, runs `Gamma` hoisting and sinking, and re-validates on change.
///
/// # Errors
/// Returns [`ZirError`] if validation fails before or after rewriting.
pub fn hoist_and_sink_gamma(module: &mut ZirModule) -> Result<GammaHoistSinkReport, ZirError> {
    validate_module(module)?;
    let rpt = run_inner(module);
    if rpt.changed() {
        validate_module(module)?;
    }
    Ok(rpt)
}

/// Runs `Gamma` hoisting and sinking on a validated [`ZirModule`], rolling back on error.
pub fn hoist_and_sink_gamma_validated(module: &mut ZirModule) -> GammaHoistSinkReport {
    let snap = module.clone();
    let rpt = run_inner(module);
    if rpt.changed() && validate_module(module).is_err() {
        *module = snap;
        return GammaHoistSinkReport::default();
    }
    rpt
}

type Rpt = GammaHoistSinkReport;
type Opnd = Result<ValueId, usize>;
type Vm = FastHashMap<ValueId, Opnd>;
type Key = (Result<PrimOp, (u8, i128)>, Vec<Opnd>);
type Row = (Key, ZirType, Option<ConstId>);
type DefMap = FastHashMap<usize, (NodeId, ValueId)>;
type Plan<'a> = (&'a [Row], &'a [u8], &'a [DefMap]);
type RwMap = FastHashMap<ValueId, ValueId>;

fn run_inner(m: &mut ZirModule) -> Rpt {
    let (pre, cr) = preorder_crypto(m);
    let mut rpt = Rpt::default();
    let mut unit_cid = None;
    for &r in pre.iter().rev() {
        hoist_region(m, r, &cr, &mut unit_cid, &mut rpt);
    }
    for &r in &pre {
        if !cr[r.index()] {
            sink_region(m, r, &cr, &mut rpt);
        }
    }
    if rpt.changed() {
        m.ddg_ranks.clear();
    }
    rpt
}

fn total_pure(m: &ZirModule, op: PrimOp, inps: &[ValueId]) -> bool {
    use PrimOp::*;
    match (op, inps) {
        (
            Add | Sub | Mul | Neg | Abs | Eq | Ne | Lt | Le | Gt | Ge | And | Or | Not | Xor
            | BitAnd | BitOr | BitXor | BitNot,
            _,
        ) => true,
        (Div, [a, b]) => bounds(m, *b).is_some_and(|(l, h)| {
            (l > 0 || h < 0)
                && (l > -1 || h < -1 || bounds(m, *a).is_some_and(|(al, _)| al > i64::MIN as i128))
        }),
        (Mod, [_, b]) => bounds(m, *b).is_some_and(|(l, _)| l >= 1),
        (Shl | Shr, [_, b]) => bounds(m, *b).is_some_and(|(l, h)| l >= 0 && h <= 63),
        _ => false,
    }
}

fn scalar_out(m: &ZirModule, nid: NodeId) -> Option<(ValueId, ZirType)> {
    let [ov] = *m.node_outputs(nid).unwrap_or(&[]) else {
        return None;
    };
    let f = m.edge_fact(ov)?;
    let ins = m.node_inputs(nid).unwrap_or(&[]);
    use ZirType::*;
    let ok = f.purity == Purity::Pure
        && matches!(f.ty, Int | Bool | F64 | F32 | Unit)
        && ins
            .iter()
            .all(|&v| !matches!(m.edge_fact(v).map(|e| &e.ty), None | Some(State(_))));
    ok.then(|| (ov, f.ty.clone()))
}

fn unit_const(m: &mut ZirModule) -> ConstId {
    let found = m
        .consts
        .iter_enumerated()
        .find_map(|(id, c)| matches!(c, ConstVal::Unit).then_some(id));
    found.unwrap_or_else(|| m.consts.push(ConstVal::Unit))
}

fn merge_br(c: i32, b: i32) -> i32 {
    if c == -1 || c == b { b } else { i32::MAX }
}

fn child_regions(m: &ZirModule, kind: NodeKind) -> Vec<RegionId> {
    match kind {
        NodeKind::Lambda { body, .. } | NodeKind::Theta { body } => vec![body],
        NodeKind::Gamma { branches }
        | NodeKind::ParBool { branches, .. }
        | NodeKind::ParFork { branches, .. }
        | NodeKind::DagSchedule {
            chunks: branches, ..
        } => m.gamma_branches(branches).unwrap_or(&[]).to_vec(),
        NodeKind::ElseHandle {
            body,
            arms,
            default_arm,
        } => {
            let mut out = vec![body];
            if let Some(sl) = m.else_arms(arms) {
                out.extend(sl.iter().map(|a| a.handler));
            }
            if let Some(d) = default_arm {
                out.push(d);
            }
            out
        }
        _ => Vec::new(),
    }
}

fn hoist_region(
    m: &mut ZirModule,
    p: RegionId,
    cr: &[bool],
    ucid: &mut Option<ConstId>,
    rpt: &mut Rpt,
) {
    let Some(nodes) = m.regions.get(p).map(|r| r.nodes.clone()) else {
        return;
    };
    let (mut nn, mut chg) = (Vec::with_capacity(nodes.len()), false);
    for &g in &nodes {
        if let Some(NodeKind::Gamma { branches }) = m.nodes.get(g).map(|n| n.kind) {
            let brs = m.gamma_branches(branches).unwrap_or(&[]).to_vec();
            if cr[p.index()] || brs.iter().any(|b| cr[b.index()]) {
                rpt.cryptosafe_skipped += 1;
            } else if brs.len() >= 2 {
                rpt.gammas_inspected += 1;
                let h = hoist_gamma(m, p, g, &brs, ucid, rpt);
                chg |= !h.is_empty();
                nn.extend(h);
            }
        }
        nn.push(g);
    }
    if chg && let Some(r) = m.regions.get_mut(p) {
        r.nodes = nn;
    }
}

fn hoist_gamma(
    m: &mut ZirModule,
    parent: RegionId,
    gnid: NodeId,
    b: &[RegionId],
    ucid: &mut Option<ConstId>,
    rpt: &mut Rpt,
) -> Vec<NodeId> {
    let gins = m.node_inputs(gnid).unwrap_or(&[]).to_vec();
    let env = gins.get(1..).unwrap_or(&[]);
    let (mut rows, mut k2id) = (Vec::new(), FastHashMap::default());
    let mut bdefs: Vec<DefMap> = vec![FastHashMap::default(); b.len()];
    for (j, &br) in b.iter().enumerate() {
        let Some(reg) = m.regions.get(br) else {
            continue;
        };
        let mut vm: Vm = reg
            .params
            .iter()
            .zip(env)
            .map(|(&p, &o)| (p, Ok(o)))
            .collect();
        for &nid in &reg.nodes {
            if let Some((ov, ty)) = scalar_out(m, nid)
                && let Some((key, cid)) = make_key(m, nid, br, &vm)
            {
                let id = *k2id.entry(key.clone()).or_insert_with(|| {
                    rows.push((key, ty, cid));
                    rows.len() - 1
                });
                vm.insert(ov, Err(id));
                bdefs[j].entry(id).or_insert((nid, ov));
            }
        }
    }
    let mut mode: Vec<u8> = (0..rows.len())
        .map(|i| u8::from(rows[i].0.0.is_ok() && bdefs.iter().all(|d| d.contains_key(&i))) * 2)
        .collect();
    if !mode.contains(&2) {
        return Vec::new();
    }
    for id in (0..rows.len()).rev() {
        if mode[id] > 0 {
            for &a in &rows[id].0.1 {
                if let Err(d) = a {
                    mode[d] = mode[d].max(1);
                }
            }
        }
    }
    let cid = *ucid.get_or_insert_with(|| unit_const(m));
    emit_hoisted(m, parent, b, (&rows, &mode, &bdefs), cid, rpt)
}

fn make_key(m: &ZirModule, nid: NodeId, br: RegionId, vm: &Vm) -> Option<(Key, Option<ConstId>)> {
    use PrimOp::*;
    match m.nodes.get(nid)?.kind {
        NodeKind::Const(cid) => {
            let ck = match m.consts.get(cid)? {
                ConstVal::Unit => (0, 0),
                ConstVal::Bool(b) => (1, i128::from(*b)),
                ConstVal::Int(n) => (2, n.to_i128()?),
                ConstVal::F64(f) => (3, i128::from(f.to_bits())),
                ConstVal::F32(f) => (4, i128::from(f.to_bits())),
                _ => return None,
            };
            Some(((Err(ck), Vec::new()), Some(cid)))
        }
        NodeKind::Prim(op) => {
            let inps = m.node_inputs(nid).unwrap_or(&[]);
            let mut mp = Vec::with_capacity(inps.len());
            for &v in inps {
                if let Some(&o) = vm.get(&v) {
                    mp.push(o);
                } else if m.values.get(v).is_some_and(|vd| vd.region != br) {
                    mp.push(Ok(v));
                } else {
                    return None;
                }
            }
            if !total_pure(m, op, inps) {
                return None;
            }
            let comm = matches!(
                op,
                Add | Mul | Eq | Ne | And | Or | Xor | BitAnd | BitOr | BitXor
            );
            if comm && mp.len() == 2 && mp[0] > mp[1] {
                mp.swap(0, 1);
            }
            Some(((Ok(op), mp), None))
        }
        _ => None,
    }
}

fn emit_hoisted(
    m: &mut ZirModule,
    region: RegionId,
    brs: &[RegionId],
    plan: Plan<'_>,
    unit_cid: ConstId,
    rpt: &mut Rpt,
) -> Vec<NodeId> {
    let (rows, mode, bdefs) = plan;
    let (mut hnids, mut ovals) = (Vec::new(), vec![None; rows.len()]);
    let (mut rws, mut drops) = (
        vec![RwMap::default(); brs.len()],
        vec![Vec::new(); brs.len()],
    );
    for (id, ((op, rargs), ty, cid)) in rows.iter().enumerate() {
        if mode[id] == 0 {
            continue;
        }
        let args: Vec<_> = rargs
            .iter()
            .filter_map(|&o| o.ok().or_else(|| ovals[o.err()?]))
            .collect();
        let kind = match (*op, *cid) {
            (Ok(p), _) if args.len() == rargs.len() => NodeKind::Prim(p),
            (_, Some(c)) if args.is_empty() => NodeKind::Const(c),
            _ => continue,
        };
        let node = NodeId(u32::try_from(m.nodes.len()).unwrap_or(u32::MAX));
        let fact = EdgeFact::typed(ty.clone());
        let orig = ValueOrigin::NodeOutput { node, index: 0 };
        let ov = alloc_value(m, region, orig, fact);
        let (inputs, outputs) = (push_vals(m, &args), push_vals(m, &[ov]));
        let _ = m.nodes.push(Node {
            kind,
            region,
            inputs,
            outputs,
        });
        m.node_spans.push(Span::synthetic());
        ovals[id] = Some(ov);
        hnids.push(node);
        if mode[id] == 2 {
            rpt.nodes_hoisted += 1;
            for j in 0..brs.len() {
                if let Some(&(onid, oldv)) = bdefs[j].get(&id) {
                    rws[j].insert(oldv, ov);
                    drops[j].push(onid);
                }
            }
        }
    }
    for (j, &br) in brs.iter().enumerate() {
        rw_tree(m, br, &rws[j]);
        for &onid in &drops[j] {
            neutralize_dead_node(m, onid, unit_cid);
        }
    }
    hnids
}

fn node_used_set(m: &ZirModule, nid: NodeId) -> FastHashSet<ValueId> {
    let mut set: FastHashSet<ValueId> = m.node_inputs(nid).unwrap_or(&[]).iter().copied().collect();
    if let Some(kind) = m.nodes.get(nid).map(|n| n.kind) {
        for cr in child_regions(m, kind) {
            set.extend(used_in_tree(m, cr));
        }
    }
    set
}

fn sink_region(m: &mut ZirModule, p: RegionId, cr: &[bool], rpt: &mut Rpt) {
    let Some(reg) = m.regions.get(p) else { return };
    let nodes = reg.nodes.clone();
    let mut uses: FastHashMap<ValueId, usize> = FastHashMap::default();
    for &v in &reg.results {
        *uses.entry(v).or_insert(0) += 1;
    }
    for &nid in &nodes {
        for v in node_used_set(m, nid) {
            *uses.entry(v).or_insert(0) += 1;
        }
    }
    let mut rem = FastHashSet::default();
    for (gi, &g) in nodes.iter().enumerate() {
        if let Some(NodeKind::Gamma { branches }) = m.nodes.get(g).map(|n| n.kind) {
            let brs = m.gamma_branches(branches).unwrap_or(&[]).to_vec();
            if brs.len() >= 2 && !brs.iter().any(|b| cr[b.index()]) {
                rpt.nodes_sunk += sink_gamma(m, g, &brs, &nodes[..gi], &mut uses, &mut rem);
            }
        }
    }
    if !rem.is_empty()
        && let Some(r) = m.regions.get_mut(p)
    {
        r.nodes.retain(|n| !rem.contains(n));
    }
}

fn sink_gamma(
    m: &mut ZirModule,
    g: NodeId,
    brs: &[RegionId],
    prior: &[NodeId],
    uses: &mut FastHashMap<ValueId, usize>,
    rem: &mut FastHashSet<NodeId>,
) -> usize {
    let gins: FastHashSet<ValueId> = m.node_inputs(g).unwrap_or(&[]).iter().copied().collect();
    let mut sbr: FastHashMap<ValueId, i32> = FastHashMap::default();
    for &v in &gins {
        sbr.insert(v, i32::MAX);
    }
    for (j, &br) in brs.iter().enumerate() {
        for v in used_in_tree(m, br) {
            sbr.entry(v)
                .and_modify(|c| *c = merge_br(*c, j as i32))
                .or_insert(j as i32);
        }
    }
    let (mut sunk, mut n_sunk) = (vec![Vec::new(); brs.len()], 0usize);
    for &nid in prior.iter().rev() {
        if rem.contains(&nid) {
            continue;
        }
        let Some(NodeKind::Prim(op)) = m.nodes.get(nid).map(|n| n.kind) else {
            continue;
        };
        let Some((ov, _)) = scalar_out(m, nid) else {
            continue;
        };
        let t = sbr.get(&ov).copied().unwrap_or(-1);
        if uses.get(&ov).copied().unwrap_or(0) != 1 || !(0..i32::MAX).contains(&t) {
            continue;
        }
        let inps = m.node_inputs(nid).unwrap_or(&[]).to_vec();
        if !total_pure(m, op, &inps) {
            continue;
        }
        let trid = brs[t as usize];
        if let Some(n) = m.nodes.get_mut(nid) {
            n.region = trid;
        }
        if let Some(vd) = m.values.get_mut(ov) {
            vd.region = trid;
        }
        sunk[t as usize].push(nid);
        rem.insert(nid);
        n_sunk += 1;
        let uniq: FastHashSet<ValueId> = inps.into_iter().collect();
        for u in uniq {
            if let Some(c) = sbr.get_mut(&u) {
                *c = merge_br(*c, t);
                if let Some(cnt) = uses.get_mut(&u) {
                    *cnt = cnt.saturating_sub(1);
                }
            } else {
                sbr.insert(u, t);
            }
        }
    }
    if n_sunk > 0 {
        for (&br, sk) in brs.iter().zip(sunk) {
            if !sk.is_empty()
                && let Some(r) = m.regions.get_mut(br)
            {
                let mut nn: Vec<_> = sk.into_iter().rev().collect();
                nn.append(&mut r.nodes);
                r.nodes = nn;
            }
        }
    }
    n_sunk
}
