//! Remap, inversion, image, and connected-component (`classes`) primitives
//! for the reference kernel (`R3-02a` `KernelOracle` parity).

use std::collections::BTreeMap;

use zed_num::Int;

use crate::coll_prims::take_n;
use crate::error::KernelError;
use crate::eval::{EvalBreak, EvalSession};
use crate::term::{ClassesMode, Prim};
use crate::value::Value;

impl EvalSession<'_, '_> {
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
        val: Value,
    ) -> Result<BTreeMap<Value, Value>, EvalBreak> {
        match val {
            Value::Tuple(elems) => Ok(tuple_to_family_map(elems)),
            Value::Family(map) => Ok(map),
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
            if inv.contains_key(&v) {
                return Ok(Value::atom(self.atoms.collision));
            }
            inv.insert(v, k);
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
            img.insert(v.clone(), v);
        }
        Ok(Value::Family(img))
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
        nodes.sort();
        nodes.dedup();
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
                let Value::Tuple(items) = links else {
                    return Err(KernelError::TypeMismatch { prim }.into());
                };
                for item in items {
                    let Value::Tuple(pair) = item else {
                        return Err(KernelError::TypeMismatch { prim }.into());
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
                    let Value::Tuple(pair) = k else {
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
        let [val] = take_n::<1>(args, Prim::ArrayToFamily)?;
        match val {
            Value::Tuple(elems) => Ok(Value::Family(tuple_to_family_map(elems))),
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
    let mut parent: Vec<usize> = (0..n).collect();
    for (a, b) in edges {
        if let (Ok(ia), Ok(ib)) = (nodes.binary_search(a), nodes.binary_search(b)) {
            let ra = uf_find(&mut parent, ia);
            let rb = uf_find(&mut parent, ib);
            // `nodes` is sorted ascending, so attaching the larger root to the smaller
            // guarantees every connected component's root is its canonical minimum key.
            if ra < rb {
                parent[rb] = ra;
            } else if rb < ra {
                parent[ra] = rb;
            }
        }
    }
    let mut groups: BTreeMap<usize, BTreeMap<Value, Value>> = BTreeMap::new();
    for (idx, node) in nodes.iter().enumerate() {
        let root = uf_find(&mut parent, idx);
        groups
            .entry(root)
            .or_default()
            .insert(node.clone(), Value::Unit);
    }
    let out = groups
        .into_iter()
        .map(|(root, members)| (nodes[root].clone(), Value::Family(members)))
        .collect();
    Value::Family(out)
}
