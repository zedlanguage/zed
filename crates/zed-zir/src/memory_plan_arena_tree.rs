//! Iterative `O(R + N)` RVSDG region-tree Euler-tour index and path-compressed
//! Union-Find (`Dsu`) backing [`crate::memory_plan_arena`].

#![forbid(unsafe_code)]

use zed_ds::{BitSet, Id};

use crate::ir::{NodeKind, RegionId, RegionKind, ZirModule};

#[derive(Clone, Copy)]
struct DfsFrame {
    rid: RegionId,
    exiting: bool,
    depth: u32,
    crypto: bool,
    par: bool,
    theta: Option<RegionId>,
}

/// Precomputed `O(1)`-query Euler-tour region tree with `@cryptosafe`, `Par*`,
/// and `ThetaBody` isolation metadata.
pub(crate) struct RegionTree {
    pub(crate) depth: Vec<u32>,
    tin: Vec<u32>,
    tout: Vec<u32>,
    pub(crate) in_crypto: Vec<bool>,
    pub(crate) in_par: Vec<bool>,
    pub(crate) nearest_theta: Vec<Option<RegionId>>,
}

impl RegionTree {
    pub(crate) fn build(module: &ZirModule) -> Self {
        let nr = module.regions.len();
        let mut crypto_funcs = BitSet::with_capacity(module.funcs.len());
        for &fid in &module.cryptosafe_funcs {
            if fid.index() < module.funcs.len() {
                crypto_funcs.insert(fid.index());
            }
        }
        let mut tree = Self {
            depth: vec![0; nr],
            tin: vec![0; nr],
            tout: vec![0; nr],
            in_crypto: vec![false; nr],
            in_par: vec![false; nr],
            nearest_theta: vec![None; nr],
        };
        let mut timer = 0u32;
        let mut stack: Vec<DfsFrame> = module
            .funcs
            .iter_enumerated()
            .map(|(fid, fdef)| DfsFrame {
                rid: fdef.body,
                exiting: false,
                depth: 0,
                crypto: crypto_funcs.contains(fid.index()),
                par: false,
                theta: None,
            })
            .collect();
        while let Some(f) = stack.pop() {
            let idx = f.rid.index();
            if idx >= nr {
                continue;
            }
            if f.exiting {
                tree.tout[idx] = timer;
                continue;
            }
            timer = timer.saturating_add(1);
            tree.tin[idx] = timer;
            tree.depth[idx] = f.depth;
            let Some(reg) = module.regions.get(f.rid) else {
                continue;
            };
            let par = f.par
                || matches!(
                    reg.kind,
                    RegionKind::ParBoolBranch | RegionKind::ParForkBranch | RegionKind::DagChunk
                );
            let theta = if reg.kind == RegionKind::ThetaBody {
                Some(f.rid)
            } else {
                f.theta
            };
            tree.in_crypto[idx] = f.crypto;
            tree.in_par[idx] = par;
            tree.nearest_theta[idx] = theta;
            stack.push(DfsFrame {
                exiting: true,
                par,
                theta,
                ..f
            });
            push_child_regions(
                module,
                DfsFrame {
                    depth: f.depth + 1,
                    par,
                    theta,
                    ..f
                },
                &mut stack,
            );
        }
        tree
    }

    #[inline]
    pub(crate) fn is_ancestor(&self, anc: RegionId, desc: RegionId) -> bool {
        let (ai, di) = (anc.index(), desc.index());
        ai < self.tin.len()
            && di < self.tin.len()
            && self.tin[ai] > 0
            && self.tin[ai] <= self.tin[di]
            && self.tout[di] <= self.tout[ai]
    }
}

fn push_child_regions(module: &ZirModule, base: DfsFrame, stack: &mut Vec<DfsFrame>) {
    let Some(reg) = module.regions.get(base.rid) else {
        return;
    };
    for &nid in reg.nodes.iter().rev() {
        let Some(node) = module.nodes.get(nid) else {
            continue;
        };
        match node.kind {
            NodeKind::Lambda { body, .. } => stack.push(DfsFrame { rid: body, ..base }),
            NodeKind::Gamma { branches } => {
                for &br in module.gamma_branches(branches).unwrap_or(&[]).iter().rev() {
                    stack.push(DfsFrame { rid: br, ..base });
                }
            }
            NodeKind::Theta { body } => stack.push(DfsFrame { rid: body, ..base }),
            NodeKind::ElseHandle {
                body,
                arms,
                default_arm,
            } => {
                if let Some(dr) = default_arm {
                    stack.push(DfsFrame { rid: dr, ..base });
                }
                for arm in module.else_arms(arms).unwrap_or(&[]).iter().rev() {
                    stack.push(DfsFrame {
                        rid: arm.handler,
                        ..base
                    });
                }
                stack.push(DfsFrame { rid: body, ..base });
            }
            NodeKind::ParBool { branches, .. }
            | NodeKind::ParFork { branches, .. }
            | NodeKind::DagSchedule {
                chunks: branches, ..
            } => {
                for &br in module.gamma_branches(branches).unwrap_or(&[]).iter().rev() {
                    stack.push(DfsFrame {
                        rid: br,
                        par: true,
                        ..base
                    });
                }
            }
            _ => {}
        }
    }
}

/// Path-compressed union-by-rank Disjoint Set Union over dense `0..n` indices.
pub(crate) struct Dsu {
    parent: Vec<usize>,
    rank: Vec<u8>,
}

impl Dsu {
    pub(crate) fn new(n: usize) -> Self {
        Self {
            parent: (0..n).collect(),
            rank: vec![0; n],
        }
    }

    pub(crate) fn find(&mut self, mut x: usize) -> usize {
        let mut root = x;
        while self.parent[root] != root {
            root = self.parent[root];
        }
        while self.parent[x] != root {
            let next = self.parent[x];
            self.parent[x] = root;
            x = next;
        }
        root
    }

    pub(crate) fn union(&mut self, a: usize, b: usize) {
        let (ra, rb) = (self.find(a), self.find(b));
        if ra == rb {
            return;
        }
        if self.rank[ra] < self.rank[rb] {
            self.parent[ra] = rb;
        } else if self.rank[ra] > self.rank[rb] {
            self.parent[rb] = ra;
        } else {
            self.parent[rb] = ra;
            self.rank[ra] = self.rank[ra].saturating_add(1);
        }
    }
}
