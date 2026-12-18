//! Remap, inversion, image, and connected-component (`classes`) primitives
//! for the reference kernel (`R3-02a` `KernelOracle` parity).

use std::collections::BTreeMap;

use zed_hash::{FastHashMap, FastHashSet};
use zed_intern::SymId;
use zed_num::Int;

use crate::coll_prims::take_n;
use crate::error::KernelError;
use crate::eval::{EvalBreak, EvalOutcome, EvalSession, FrameResult, StepTarget};
use crate::term::{ClassesMode, Prim};
use crate::value::Value;

impl EvalSession<'_, '_> {
    /// Evaluates built-in collection/BiMap field projections (`m.inv`, `m.image`,
    /// `m.keys`, `m.values`, `c.len`, `c.count`, `s.byte_len`, `c.is_empty`)
    /// lowered as `Term::Field` (`PrimOp::RecordGet`).
    pub(crate) fn eval_collection_field(
        &mut self,
        val: Value,
        field: SymId,
    ) -> Result<FrameResult, KernelError> {
        let Some(name) = self.interner.and_then(|it| it.resolve(field)) else {
            return Err(KernelError::MissingField(field));
        };
        let is_arr = matches!(val, Value::Tuple(_))
            || matches!(val, Value::Lazy(fid) if self.families.pvec_root(fid).is_some());
        let is_bs = self.extract_bytes_vec(&val).is_some();
        let is_str = matches!(val, Value::Str(_));
        let is_iset = matches!(val, Value::IntervalSet(_));
        let is_fam = self.families.is_family_value(&val);
        let is_empty_check = name == "is_empty";
        let prim = match name {
            "inv" | "inverse" if is_fam || is_arr => Prim::MapInverse,
            "image" if is_fam || is_arr => Prim::MapImage,
            "keys" if is_fam => Prim::MapKeys,
            "values" if is_fam => Prim::MapValues,
            "byte_len" if is_str => Prim::StrByteLen,
            "interval_count" | "count" if is_iset => Prim::IntervalSetCount,
            "count" if is_fam => Prim::Count,
            "len" | "is_empty" => {
                if is_arr {
                    Prim::ArrayLen
                } else if is_bs {
                    Prim::BytesLen
                } else if is_str {
                    Prim::StrLen
                } else if is_fam || is_iset {
                    Prim::Count
                } else {
                    return Err(KernelError::MissingField(field));
                }
            }
            _ => return Err(KernelError::MissingField(field)),
        };
        match self.eval_prim_dispatch(prim, vec![val])? {
            EvalOutcome::Value(Value::Int(ref n)) if is_empty_check => Ok(FrameResult::Next(
                StepTarget::Apply(Value::Bool(n.is_zero())),
            )),
            EvalOutcome::Value(v) => Ok(FrameResult::Next(StepTarget::Apply(v))),
            dep @ EvalOutcome::UndefinedDep { .. } => Ok(FrameResult::Suspend(dep)),
        }
    }

    /// Evaluates `Prim::{MapInverse, MapImage, Classes, ArrayToFamily}`.
    pub(crate) fn eval_remap_prim(
        &mut self,
        prim: Prim,
        args: Vec<Value>,
    ) -> Result<Value, EvalBreak> {
        match prim {
            Prim::MapInverse => self.eval_map_inverse(args),
            Prim::MapImage => self.eval_map_image(args),
            Prim::Classes(mode) => self.eval_classes(mode, args),
            _ => self.eval_array_to_family(args),
        }
    }

    /// Extracts finite `(key, value)` entries from a `Family`, `Lazy`, `Range`, or `Tuple` array.
    pub(crate) fn materialize_coll_entries(
        &mut self,
        prim: Prim,
        op_name: &'static str,
        mut val: Value,
    ) -> Result<BTreeMap<Value, Value>, EvalBreak> {
        match val {
            Value::Tuple(ref mut elems) => Ok(tuple_to_family_map(std::mem::take(elems))),
            Value::Lazy(fid) if self.families.pvec_root(fid).is_some() => {
                let root = self
                    .families
                    .pvec_root(fid)
                    .unwrap_or(crate::pseq::EMPTY_SEQ);
                Ok(tuple_to_family_map(self.families.pvecs.to_vec(root)))
            }
            Value::Family(ref mut map) => Ok(std::mem::take(map)),
            other => {
                let Some(fid) = self.families.ensure_family_id(other) else {
                    return Err(KernelError::TypeMismatch { prim }.into());
                };
                if self.families.is_unbounded(fid) {
                    return Err(KernelError::UnboundedFamily(op_name).into());
                }
                self.materialize_family_id(fid)
            }
        }
    }

    fn eval_map_inverse(&mut self, args: Vec<Value>) -> Result<Value, EvalBreak> {
        let [base] = take_n::<1>(args, Prim::MapInverse)?;
        if base.is_atom() {
            return Ok(base);
        }
        let entries = self.materialize_coll_entries(Prim::MapInverse, "inverse", base)?;
        let mut inv = BTreeMap::new();
        for (k, v) in entries {
            let vk = self.normalize_key_if_lazy(v)?;
            if inv.insert(vk, k).is_some() {
                return Ok(Value::atom(self.atoms.collision));
            }
        }
        Ok(Value::Family(inv))
    }

    fn eval_map_image(&mut self, args: Vec<Value>) -> Result<Value, EvalBreak> {
        let [base] = take_n::<1>(args, Prim::MapImage)?;
        if base.is_atom() {
            return Ok(base);
        }
        let entries = self.materialize_coll_entries(Prim::MapImage, "image", base)?;
        let mut img = BTreeMap::new();
        for (_, v) in entries {
            let vk = self.normalize_key_if_lazy(v)?;
            img.insert(vk.clone(), vk);
        }
        Ok(self.make_pset(img))
    }

    fn eval_classes(&mut self, mode: ClassesMode, args: Vec<Value>) -> Result<Value, EvalBreak> {
        let prim = Prim::Classes(mode);
        let [links] = take_n::<1>(args, prim)?;
        if links.is_atom() {
            return Ok(links);
        }
        let mut nodes: Vec<Value> = Vec::new();
        let mut edges: Vec<(Value, Value)> = Vec::new();
        self.extract_class_graph(mode, links, &mut nodes, &mut edges)?;
        if nodes.is_empty() {
            return Ok(Value::Family(BTreeMap::new()));
        }
        let mut seen: FastHashSet<Value> =
            FastHashSet::with_capacity_and_hasher(nodes.len(), Default::default());
        nodes.retain(|n| seen.insert(n.clone()));
        nodes.sort_by(|a, b| self.cmp_keys(a, b));
        Ok(build_min_key_classes(&nodes, &edges))
    }

    fn extract_class_graph(
        &mut self,
        mode: ClassesMode,
        links: Value,
        nodes: &mut Vec<Value>,
        edges: &mut Vec<(Value, Value)>,
    ) -> Result<(), EvalBreak> {
        let prim = Prim::Classes(mode);
        match mode {
            ClassesMode::PairSeq => {
                let mut links = links;
                let items = match links {
                    Value::Tuple(ref mut xs) => std::mem::take(xs),
                    Value::Lazy(fid) => {
                        let Some(root) = self.families.pvec_root(fid) else {
                            return Err(KernelError::TypeMismatch { prim }.into());
                        };
                        self.families.pvecs.to_vec(root)
                    }
                    _ => return Err(KernelError::TypeMismatch { prim }.into()),
                };
                for mut item in items {
                    let pair = match item {
                        Value::Tuple(ref mut p) => std::mem::take(p),
                        Value::Lazy(fid) => {
                            let Some(root) = self.families.pvec_root(fid) else {
                                return Err(KernelError::TypeMismatch { prim }.into());
                            };
                            self.families.pvecs.to_vec(root)
                        }
                        _ => return Err(KernelError::TypeMismatch { prim }.into()),
                    };
                    let [a, b] = take_n::<2>(pair, prim)?;
                    nodes.push(a.clone());
                    nodes.push(b.clone());
                    edges.push((a, b));
                }
                Ok(())
            }
            ClassesMode::PairSet => {
                let entries = self.materialize_coll_entries(prim, "classes", links)?;
                for (k, _) in entries {
                    let Ok(pair) = k.into_tuple() else {
                        return Err(KernelError::TypeMismatch { prim }.into());
                    };
                    let [a, b] = take_n::<2>(pair, prim)?;
                    nodes.push(a.clone());
                    nodes.push(b.clone());
                    edges.push((a, b));
                }
                Ok(())
            }
            ClassesMode::LinkMap => {
                let entries = self.materialize_coll_entries(prim, "classes", links)?;
                for (k, v) in entries {
                    nodes.push(k.clone());
                    nodes.push(v.clone());
                    edges.push((k, v));
                }
                Ok(())
            }
            ClassesMode::AdjMap => {
                let entries = self.materialize_coll_entries(prim, "classes", links)?;
                for (k, v) in entries {
                    nodes.push(k.clone());
                    let nbs = self.materialize_coll_entries(prim, "classes", v)?;
                    for (_, nb) in nbs {
                        nodes.push(nb.clone());
                        edges.push((k.clone(), nb));
                    }
                }
                Ok(())
            }
        }
    }

    fn eval_array_to_family(&mut self, args: Vec<Value>) -> Result<Value, EvalBreak> {
        let [mut val] = take_n::<1>(args, Prim::ArrayToFamily)?;
        match val {
            Value::Tuple(ref mut elems) => {
                Ok(Value::Family(tuple_to_family_map(std::mem::take(elems))))
            }
            Value::Lazy(fid) if self.families.pvec_root(fid).is_some() => {
                let root = self
                    .families
                    .pvec_root(fid)
                    .unwrap_or(crate::pseq::EMPTY_SEQ);
                Ok(Value::Family(tuple_to_family_map(
                    self.families.pvecs.to_vec(root),
                )))
            }
            Value::Lazy(fid) if self.families.pbytes_root(fid).is_some() => {
                Err(KernelError::TypeMismatch {
                    prim: Prim::ArrayToFamily,
                }
                .into())
            }
            Value::Family(_) | Value::Lazy(_) | Value::Range(_) | Value::Atom { .. } => Ok(val),
            _ => Err(KernelError::TypeMismatch {
                prim: Prim::ArrayToFamily,
            }
            .into()),
        }
    }
}

/// Converts a positional array (`Value::Tuple`) into a canonical `0..<n` family map.
pub(crate) fn tuple_to_family_map(elems: Vec<Value>) -> BTreeMap<Value, Value> {
    let mut map = BTreeMap::new();
    for (idx, elem) in elems.into_iter().enumerate() {
        let k = i64::try_from(idx).unwrap_or(i64::MAX);
        map.insert(Value::Int(Int::from(k)), elem);
    }
    map
}

fn uf_find(parent: &mut [usize], mut x: usize) -> usize {
    while parent[x] != x {
        let gp = parent[parent[x]];
        parent[x] = gp;
        x = gp;
    }
    x
}

fn build_min_key_classes(nodes: &[Value], edges: &[(Value, Value)]) -> Value {
    let n = nodes.len();
    let mut node_idx: FastHashMap<&Value, usize> =
        FastHashMap::with_capacity_and_hasher(n, Default::default());
    for (idx, node) in nodes.iter().enumerate() {
        node_idx.insert(node, idx);
    }
    let mut parent: Vec<usize> = (0..n).collect();
    let mut rank: Vec<u8> = vec![0; n];
    let mut min_node: Vec<usize> = (0..n).collect();
    for (a, b) in edges {
        if let (Some(&ia), Some(&ib)) = (node_idx.get(a), node_idx.get(b)) {
            let ra = uf_find(&mut parent, ia);
            let rb = uf_find(&mut parent, ib);
            if ra != rb {
                let rep_min = min_node[ra].min(min_node[rb]);
                if rank[ra] < rank[rb] {
                    parent[ra] = rb;
                    min_node[rb] = rep_min;
                } else {
                    parent[rb] = ra;
                    min_node[ra] = rep_min;
                    if rank[ra] == rank[rb] {
                        rank[ra] = rank[ra].saturating_add(1);
                    }
                }
            }
        }
    }
    let mut buckets: Vec<Vec<(Value, Value)>> = vec![Vec::new(); n];
    for (idx, node) in nodes.iter().enumerate() {
        let root = uf_find(&mut parent, idx);
        let key_idx = min_node[root];
        buckets[key_idx].push((node.clone(), Value::Unit));
    }
    let out = buckets
        .into_iter()
        .enumerate()
        .filter(|(_, members)| !members.is_empty())
        .map(|(root, members)| {
            let set: BTreeMap<Value, Value> = members.into_iter().collect();
            (nodes[root].clone(), Value::Family(set))
        })
        .collect();
    Value::Family(out)
}
