//! Compile-time partial-evaluation folding of constant `IntervalSet`
//! construction, algebra (`.union`, `.intersect`, `.diff`), cardinality, and
//! membership (`x in s`, `x not in s`, `s.contains(x)`) into zero-allocation
//! static `TestIntervalSet` ZIR nodes with dead setup pruning
//! (`design/05-04 §5c.1`).

#![forbid(unsafe_code)]

#[path = "interval_set_pe_rewrite.rs"]
mod rewrite;

use zed_ds::Id;
use zed_hash::FastHashMap;
use zed_num::Int;
use zed_zir::{
    ApplyTarget, ConstVal, EdgeFact, FuncId, NodeId, NodeKind, PrimOp, Purity, RegionId,
    TestIntervalSetSpec, ValueId, ValueOrigin, ZirError, ZirInterval, ZirModule, ZirType,
    decode_test_interval_set_value, is_interval_set_make_value, normalize_zir_intervals,
    zir_intervals_diff, zir_intervals_intersect, zir_intervals_union,
};

use self::rewrite::{apply_rewrites_in_place, compute_live_after_rewrites};

use crate::mix::dce::rebuild_live_module_with_rewrites;
use crate::residual::folded_const_edge_fact;

/// Planned replacement for a ZIR node folded by [`fold_static_interval_sets`].
#[derive(Clone, Debug)]
pub(crate) enum IntervalSetRewrite {
    /// Replaces a membership test against a compile-time `IntervalSet` with a
    /// zero-allocation static `TestIntervalSet` (`PrimOp::RangeContains`).
    Test {
        spec: TestIntervalSetSpec,
        scrut: ValueId,
    },
    /// Replaces a fully static query with a compile-time constant.
    Const(ConstVal, Box<EdgeFact>),
}

#[derive(Clone, Debug)]
enum StaticVal {
    Unit,
    Int(i64),
    Range(Option<ZirInterval>),
    Array(Vec<StaticVal>),
    IntervalSet(Vec<ZirInterval>),
}

struct FoldState<'a> {
    module: &'a ZirModule,
    fn_sets: FastHashMap<FuncId, Vec<ZirInterval>>,
    vals: Vec<Option<StaticVal>>,
    tests: FastHashMap<ValueId, (TestIntervalSetSpec, ValueId)>,
    rewrites: FastHashMap<NodeId, IntervalSetRewrite>,
    eliminable: Vec<bool>,
}

impl<'a> FoldState<'a> {
    fn new(module: &'a ZirModule) -> Self {
        Self {
            module,
            fn_sets: FastHashMap::default(),
            vals: vec![None; module.values.len()],
            tests: FastHashMap::default(),
            rewrites: FastHashMap::default(),
            eliminable: vec![false; module.nodes.len()],
        }
    }

    fn rewrite_const(&mut self, nid: NodeId, cv: ConstVal) {
        let orig = self
            .module
            .node_outputs(nid)
            .and_then(|outs| outs.first().copied())
            .and_then(|v| self.module.edge_fact(v));
        let fact = folded_const_edge_fact(&cv, orig);
        self.rewrites
            .insert(nid, IntervalSetRewrite::Const(cv, Box::new(fact)));
    }
}

/// Folds compile-time `IntervalSet` expressions and rewrites `x in s` /
/// `x not in s` / `s.contains(x)` into static zero-allocation `TestIntervalSet`
/// checks, pruning dead runtime `IntervalSet` construction nodes in `O(V + E)`.
pub fn fold_static_interval_sets(mut module: ZirModule) -> Result<(ZirModule, usize), ZirError> {
    let mut st = FoldState::new(&module);
    compute_static_fn_interval_sets(&mut st);
    for (fid, fdef) in module.funcs.iter_enumerated() {
        if module.is_cryptosafe_func(fid) {
            continue;
        }
        analyze_region_tree(&mut st, fdef.body);
    }
    if st.rewrites.is_empty() {
        return Ok((module, 0));
    }
    let count = st.rewrites.len();
    let live = compute_live_after_rewrites(&module, &st.eliminable, &st.rewrites);
    let has_meta = !module.keypaths.is_empty()
        || !module.remaps.is_empty()
        || !module.ddg_ranks.is_empty()
        || !module.linalg_tags.is_empty()
        || !module.ad_sites.is_empty()
        || !module.cpu_tiers.is_empty()
        || !module.tier_variants.is_empty()
        || module.has_attached_plans();
    if has_meta {
        let rewrites = st.rewrites;
        apply_rewrites_in_place(&mut module, &live, &rewrites);
        return Ok((module, count));
    }
    let rebuilt = rebuild_live_module_with_rewrites(&module, &live, &st.rewrites)?;
    Ok((rebuilt, count))
}

fn compute_static_fn_interval_sets(st: &mut FoldState<'_>) {
    let module = st.module;
    let max_rounds = module.funcs.len().clamp(1, 8);
    for _ in 0..max_rounds {
        let mut changed = false;
        for (fid, fdef) in module.funcs.iter_enumerated() {
            if st.fn_sets.contains_key(&fid) || module.is_cryptosafe_func(fid) {
                continue;
            }
            let Some(reg) = module.regions.get(fdef.body) else {
                continue;
            };
            if !reg.params.is_empty()
                || reg.results.len() != 1
                || !region_is_pure(module, &st.fn_sets, fdef.body)
            {
                continue;
            }
            analyze_region_tree(st, fdef.body);
            if let Some(StaticVal::IntervalSet(ivs)) = &st.vals[reg.results[0].index()] {
                st.fn_sets.insert(fid, ivs.clone());
                changed = true;
            }
        }
        if !changed {
            break;
        }
    }
}

fn region_is_pure(
    module: &ZirModule,
    fn_sets: &FastHashMap<FuncId, Vec<ZirInterval>>,
    root: RegionId,
) -> bool {
    let mut stack = vec![root];
    while let Some(rid) = stack.pop() {
        let Some(reg) = module.regions.get(rid) else {
            return false;
        };
        for &nid in &reg.nodes {
            let Some(node) = module.nodes.get(nid) else {
                return false;
            };
            match node.kind {
                NodeKind::PortCall { .. }
                | NodeKind::Theta { .. }
                | NodeKind::ParFork { .. }
                | NodeKind::DagSchedule { .. } => return false,
                NodeKind::Apply { target } => {
                    if !matches!(target, ApplyTarget::Direct(callee) if fn_sets.contains_key(&callee))
                    {
                        return false;
                    }
                }
                NodeKind::Gamma { branches } => {
                    stack.extend_from_slice(module.gamma_branches(branches).unwrap_or(&[]));
                }
                NodeKind::ParBool { branches, .. } => {
                    stack.extend_from_slice(module.par_bool_branches(branches).unwrap_or(&[]));
                }
                NodeKind::ElseHandle {
                    body,
                    arms,
                    default_arm,
                } => {
                    stack.push(body);
                    for a in module.else_arms(arms).unwrap_or(&[]) {
                        stack.push(a.handler);
                    }
                    if let Some(d) = default_arm {
                        stack.push(d);
                    }
                }
                _ => {
                    let outs = module.node_outputs(nid).unwrap_or(&[]);
                    if !outs.iter().all(|&v| {
                        module
                            .edge_fact(v)
                            .is_some_and(|f| f.purity == Purity::Pure)
                    }) {
                        return false;
                    }
                }
            }
        }
    }
    true
}

fn analyze_region_tree(st: &mut FoldState<'_>, root: RegionId) {
    let mut stack = vec![root];
    while let Some(rid) = stack.pop() {
        let Some(reg) = st.module.regions.get(rid) else {
            continue;
        };
        for &nid in &reg.nodes {
            let Some(node) = st.module.nodes.get(nid) else {
                continue;
            };
            step_analyze_node(st, nid, node.kind);
            push_child_regions(st.module, node.kind, &mut stack);
        }
    }
}

fn push_child_regions(module: &ZirModule, kind: NodeKind, stack: &mut Vec<RegionId>) {
    match kind {
        NodeKind::Gamma { branches }
        | NodeKind::ParBool { branches, .. }
        | NodeKind::ParFork { branches, .. } => {
            for &b in module.gamma_branches(branches).unwrap_or(&[]).iter().rev() {
                stack.push(b);
            }
        }
        NodeKind::Theta { body } | NodeKind::Lambda { body, .. } => stack.push(body),
        NodeKind::ElseHandle {
            body,
            arms,
            default_arm,
        } => {
            if let Some(d) = default_arm {
                stack.push(d);
            }
            for a in module.else_arms(arms).unwrap_or(&[]).iter().rev() {
                stack.push(a.handler);
            }
            stack.push(body);
        }
        NodeKind::DagSchedule { chunks, .. } => {
            for &c in module.gamma_branches(chunks).unwrap_or(&[]).iter().rev() {
                stack.push(c);
            }
        }
        _ => {}
    }
}

fn step_analyze_node(st: &mut FoldState<'_>, nid: NodeId, kind: NodeKind) {
    let ins = st.module.node_inputs(nid).unwrap_or(&[]);
    let outs = st.module.node_outputs(nid).unwrap_or(&[]);
    let Some(&out) = outs.first() else {
        return;
    };
    match kind {
        NodeKind::Const(cid) => {
            st.eliminable[nid.index()] = true;
            match st.module.const_val(cid) {
                Some(ConstVal::Unit) => st.vals[out.index()] = Some(StaticVal::Unit),
                Some(ConstVal::Int(n)) => {
                    if let Some(v) = n.to_i64() {
                        st.vals[out.index()] = Some(StaticVal::Int(v));
                    }
                }
                _ => {}
            }
        }
        NodeKind::Apply {
            target: ApplyTarget::Direct(fid),
        } if ins.is_empty() && outs.len() == 1 => {
            if let Some(ivs) = st.fn_sets.get(&fid) {
                st.vals[out.index()] = Some(StaticVal::IntervalSet(ivs.clone()));
                st.eliminable[nid.index()] = true;
            }
        }
        NodeKind::Prim(op) => eval_prim_interval(st, nid, op, ins, out),
        _ => {}
    }
}

fn eval_prim_interval(
    st: &mut FoldState<'_>,
    nid: NodeId,
    op: PrimOp,
    ins: &[ValueId],
    out: ValueId,
) {
    match op {
        PrimOp::RangeMake { inclusive } if ins.len() == 2 => {
            eval_range_make(st, nid, inclusive, ins, out)
        }
        PrimOp::ArrayMake => eval_array_make(st, nid, ins, out),
        PrimOp::SetMake if ins.len() >= 2 && is_interval_set_make_value(st.module, ins[0]) => {
            eval_interval_set_make(st, nid, ins, out);
        }
        PrimOp::SetUnion | PrimOp::SetInter | PrimOp::SetDiff if ins.len() == 2 => {
            eval_interval_set_algebra(st, nid, op, ins, out);
        }
        PrimOp::SetContains if ins.len() == 2 => {
            eval_interval_set_contains(st, nid, ins, out, false)
        }
        PrimOp::RangeContains if ins.len() == 2 => eval_range_contains(st, nid, ins, out),
        PrimOp::Not if ins.len() == 1 => {
            if let Some((mut spec, scrut)) = st.tests.get(&ins[0]).cloned() {
                spec.negated = !spec.negated;
                st.tests.insert(out, (spec.clone(), scrut));
                st.rewrites
                    .insert(nid, IntervalSetRewrite::Test { spec, scrut });
            }
        }
        PrimOp::SetLen | PrimOp::RangeLen if ins.len() == 1 => {
            eval_interval_set_size(st, nid, op, ins[0], out)
        }
        PrimOp::Eq if ins.len() == 2 => eval_interval_set_eq(st, nid, ins),
        _ => {}
    }
}

fn eval_range_make(st: &mut FoldState<'_>, nid: NodeId, inc: bool, ins: &[ValueId], out: ValueId) {
    if let (Some(StaticVal::Int(lo)), Some(StaticVal::Int(hi))) =
        (&st.vals[ins[0].index()], &st.vals[ins[1].index()])
    {
        let iv = if inc {
            ZirInterval::new(*lo, *hi)
        } else {
            ZirInterval::from_half_open(*lo, *hi)
        };
        st.vals[out.index()] = Some(StaticVal::Range(iv));
        st.eliminable[nid.index()] = true;
    }
}

fn eval_array_make(st: &mut FoldState<'_>, nid: NodeId, ins: &[ValueId], out: ValueId) {
    let mut items = Vec::with_capacity(ins.len());
    for &v in ins {
        let Some(sv) = st.vals[v.index()].clone() else {
            return;
        };
        items.push(sv);
    }
    st.vals[out.index()] = Some(StaticVal::Array(items));
    st.eliminable[nid.index()] = true;
}

fn eval_interval_set_make(st: &mut FoldState<'_>, nid: NodeId, ins: &[ValueId], out: ValueId) {
    let mut ivs = Vec::new();
    for &arg in &ins[1..] {
        let Some(sv) = &st.vals[arg.index()] else {
            return;
        };
        collect_static_intervals(sv, &mut ivs);
    }
    normalize_zir_intervals(&mut ivs);
    st.vals[out.index()] = Some(StaticVal::IntervalSet(ivs));
    st.eliminable[nid.index()] = true;
}

fn eval_interval_set_algebra(
    st: &mut FoldState<'_>,
    nid: NodeId,
    op: PrimOp,
    ins: &[ValueId],
    out: ValueId,
) {
    let (Some(a_sv), Some(b_sv)) = (&st.vals[ins[0].index()], &st.vals[ins[1].index()]) else {
        return;
    };
    let is_iset_or_rng =
        |v: &StaticVal| matches!(v, StaticVal::IntervalSet(_) | StaticVal::Range(_));
    if !is_iset_or_rng(a_sv) && !is_iset_or_rng(b_sv) {
        return;
    }
    let (mut a, mut b) = (Vec::new(), Vec::new());
    collect_static_intervals(a_sv, &mut a);
    collect_static_intervals(b_sv, &mut b);
    normalize_zir_intervals(&mut a);
    normalize_zir_intervals(&mut b);
    let res = match op {
        PrimOp::SetUnion => zir_intervals_union(&a, &b),
        PrimOp::SetInter => zir_intervals_intersect(&a, &b),
        _ => zir_intervals_diff(&a, &b),
    };
    st.vals[out.index()] = Some(StaticVal::IntervalSet(res));
    st.eliminable[nid.index()] = true;
}

fn eval_interval_set_contains(
    st: &mut FoldState<'_>,
    nid: NodeId,
    ins: &[ValueId],
    out: ValueId,
    constant_time: bool,
) {
    let Some(StaticVal::IntervalSet(ivs)) = st.vals[ins[0].index()].clone() else {
        return;
    };
    let spec = TestIntervalSetSpec {
        intervals: ivs,
        negated: false,
        constant_time,
    };
    if let Some(StaticVal::Int(x)) = st.vals[ins[1].index()] {
        st.tests.remove(&out);
        st.rewrite_const(nid, ConstVal::Bool(spec.eval_i64(x)));
    } else if matches!(st.module.edge_fact(ins[1]), Some(f) if f.ty == ZirType::Int) {
        st.tests.insert(out, (spec.clone(), ins[1]));
        st.rewrites.insert(
            nid,
            IntervalSetRewrite::Test {
                spec,
                scrut: ins[1],
            },
        );
        st.eliminable[nid.index()] = true;
    }
}

fn eval_range_contains(st: &mut FoldState<'_>, nid: NodeId, ins: &[ValueId], out: ValueId) {
    if let Some(spec) = decode_test_interval_set_value(st.module, ins[0]) {
        if let Some(StaticVal::Int(x)) = st.vals[ins[1].index()] {
            st.tests.remove(&out);
            st.rewrite_const(nid, ConstVal::Bool(spec.eval_i64(x)));
        } else {
            st.tests.insert(out, (spec, ins[1]));
        }
    } else {
        eval_interval_set_contains(st, nid, ins, out, true);
    }
}

fn eval_interval_set_size(
    st: &mut FoldState<'_>,
    nid: NodeId,
    op: PrimOp,
    arg: ValueId,
    out: ValueId,
) {
    let Some(StaticVal::IntervalSet(ivs)) = st.vals[arg.index()].clone() else {
        return;
    };
    let n = if op == PrimOp::SetLen {
        TestIntervalSetSpec::new(ivs, false).total_len()
    } else {
        ivs.len() as u128
    };
    if let Ok(v) = i64::try_from(n) {
        st.vals[out.index()] = Some(StaticVal::Int(v));
    }
    st.rewrite_const(nid, ConstVal::Int(Int::from(n)));
    st.eliminable[nid.index()] = true;
}

fn eval_interval_set_eq(st: &mut FoldState<'_>, nid: NodeId, ins: &[ValueId]) {
    if let (Some(StaticVal::Int(a)), Some(StaticVal::Int(b))) =
        (&st.vals[ins[0].index()], &st.vals[ins[1].index()])
        && ins.iter().any(|&v| {
            matches!(
                st.module.values.get(v).map(|d| d.origin),
                Some(ValueOrigin::NodeOutput { node, .. }) if st.rewrites.contains_key(&node)
            )
        })
    {
        st.rewrite_const(nid, ConstVal::Bool(a == b));
    }
}

fn collect_static_intervals(sv: &StaticVal, out: &mut Vec<ZirInterval>) {
    let mut stack = vec![sv];
    while let Some(cur) = stack.pop() {
        match cur {
            StaticVal::Unit => {}
            StaticVal::Int(x) => out.push(ZirInterval::singleton(*x)),
            StaticVal::Range(opt) => {
                if let Some(iv) = *opt {
                    out.push(iv);
                }
            }
            StaticVal::IntervalSet(ivs) => out.extend_from_slice(ivs),
            StaticVal::Array(items) => stack.extend(items.iter()),
        }
    }
}
