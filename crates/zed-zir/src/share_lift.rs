//! `O(L log L)` binary-lifting CSR overlay for multi-level nested `Lambda` chains.
//!
//! Allocates zero auxiliary CSR nodes whenever maximum lambda nesting depth `<= 1`.

use crate::share_graph::RegionShareMeta;

/// Binary-lifting CSR overlay wiring multi-level nested `Lambda` chains in `O(L log L)` nodes.
pub(crate) struct LambdaLift {
    up: Vec<Vec<u32>>,
    lift_node: Vec<Vec<Option<u32>>>,
    pub(crate) edges: Vec<(u32, u32)>,
    pub(crate) total_nodes: usize,
}

impl LambdaLift {
    /// Builds the binary-lifting table and auxiliary OR-tree CSR edges above `value_count`.
    pub(crate) fn build(meta: &RegionShareMeta, value_count: usize) -> Self {
        let l_count = meta.lambdas.len();
        let max_depth = meta.lambdas.iter().map(|l| l.depth).max().unwrap_or(0);
        if max_depth <= 1 {
            return Self {
                up: Vec::new(),
                lift_node: Vec::new(),
                edges: Vec::new(),
                total_nodes: value_count,
            };
        }
        let levels = (u32::BITS - max_depth.leading_zeros()) as usize;
        let mut up: Vec<Vec<u32>> = vec![vec![0; l_count]; levels];
        let mut lift_node: Vec<Vec<Option<u32>>> = vec![vec![None; l_count]; levels];
        let mut edges: Vec<(u32, u32)> = Vec::new();
        let mut next_node = value_count;

        for (i, info) in meta.lambdas.iter().enumerate() {
            up[0][i] = info.parent.unwrap_or(0);
            lift_node[0][i] = info.val.map(|v| v.0);
        }
        for k in 1..levels {
            let span = 1u32 << k;
            for (i, info) in meta.lambdas.iter().enumerate() {
                if info.depth < span {
                    continue;
                }
                let mid = up[k - 1][i] as usize;
                up[k][i] = up[k - 1][mid];
                let aux = u32::try_from(next_node).unwrap_or(u32::MAX);
                next_node += 1;
                lift_node[k][i] = Some(aux);
                for src in [lift_node[k - 1][i], lift_node[k - 1][mid]]
                    .into_iter()
                    .flatten()
                {
                    edges.push((src, aux));
                }
            }
        }
        Self {
            up,
            lift_node,
            edges,
            total_nodes: next_node,
        }
    }

    /// Invokes `emit` for at most two CSR source nodes covering all `delta >= 1`
    /// ancestor lambdas starting at `lam_idx`.
    pub(crate) fn for_each_source(
        &self,
        meta: &RegionShareMeta,
        lam_idx: u32,
        delta: u32,
        mut emit: impl FnMut(u32),
    ) {
        let mut emit_opt = |opt: Option<u32>| {
            if let Some(src) = opt {
                emit(src);
            }
        };
        if delta == 1 {
            emit_opt(meta.lambdas[lam_idx as usize].val.map(|v| v.0));
            return;
        }
        let k = (u32::BITS - 1 - delta.leading_zeros()) as usize;
        emit_opt(self.lift_node[k][lam_idx as usize]);
        let span = 1u32 << k;
        if delta > span {
            let top = self.jump_up(lam_idx, delta - span);
            emit_opt(self.lift_node[k][top as usize]);
        }
    }

    fn jump_up(&self, mut cur: u32, mut steps: u32) -> u32 {
        let mut bit = 0usize;
        while steps > 0 {
            if (steps & 1) != 0 {
                cur = self.up[bit][cur as usize];
            }
            steps >>= 1;
            bit += 1;
        }
        cur
    }
}
