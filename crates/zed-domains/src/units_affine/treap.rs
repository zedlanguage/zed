//! Hash-consed unique-representation treap (`O(s)` Cartesian-tree build,
//! `O(log s)` persistent delete/join, 128-bit structural Merkle hash) for
//! [`super::shortest::ShortestUnitIndex`] (`§4.13`).

use zed_hash::FastHashMap;
use zed_num::{Int, Rat};

use crate::units::UnitAxisId;

#[derive(Clone, Copy, Debug, PartialEq, Eq, Hash)]
pub(crate) struct TreapId(u32);

pub(crate) const EMPTY_TREAP: TreapId = TreapId(0);

#[derive(Clone, Debug, PartialEq, Eq, Hash)]
struct TreapKey {
    axis: UnitAxisId,
    exp: Rat,
    left: TreapId,
    right: TreapId,
}

#[derive(Clone, Debug)]
struct TreapNode {
    axis: UnitAxisId,
    exp: Rat,
    left: TreapId,
    right: TreapId,
    hash: u128,
}

/// Hash-consed unique-representation treap pool over canonical sorted `(UnitAxisId, Rat)` vectors.
#[derive(Clone, Debug)]
pub(crate) struct TreapPool {
    nodes: Vec<TreapNode>,
    intern: FastHashMap<TreapKey, TreapId>,
}

impl TreapPool {
    pub(crate) fn new() -> Self {
        let sentinel = TreapNode {
            axis: UnitAxisId(u32::MAX),
            exp: Rat::zero(),
            left: EMPTY_TREAP,
            right: EMPTY_TREAP,
            hash: 0x6A09_E667_F3BC_C908_BB67_AE85_84CA_A73Bu128,
        };
        Self {
            nodes: vec![sentinel],
            intern: FastHashMap::default(),
        }
    }

    pub(crate) fn node_hash(&self, id: TreapId) -> u128 {
        self.nodes[id.0 as usize].hash
    }

    fn make_node(&mut self, axis: UnitAxisId, exp: Rat, left: TreapId, right: TreapId) -> TreapId {
        let key = TreapKey {
            axis,
            exp: exp.clone(),
            left,
            right,
        };
        if let Some(&id) = self.intern.get(&key) {
            return id;
        }
        let hash = combine_node_hash(axis, &exp, self.node_hash(left), self.node_hash(right));
        let id = TreapId(self.nodes.len() as u32);
        self.nodes.push(TreapNode {
            axis,
            exp,
            left,
            right,
            hash,
        });
        self.intern.insert(key, id);
        id
    }

    /// Classic `O(s)` iterative Cartesian-tree stack construction for sorted entries.
    pub(crate) fn build_sorted(&mut self, entries: &[(UnitAxisId, Rat)]) -> TreapId {
        if entries.is_empty() {
            return EMPTY_TREAP;
        }
        let n = entries.len();
        let mut left_c = vec![usize::MAX; n];
        let mut right_c = vec![usize::MAX; n];
        let mut stack: Vec<usize> = Vec::with_capacity(n);
        for i in 0..n {
            let p_i = treap_prio(entries[i].0);
            let mut last = usize::MAX;
            while let Some(&top) = stack.last() {
                if treap_prio(entries[top].0) < p_i {
                    last = top;
                    stack.pop();
                } else {
                    break;
                }
            }
            left_c[i] = last;
            if let Some(&parent) = stack.last() {
                right_c[parent] = i;
            }
            stack.push(i);
        }
        self.materialize_cartesian(entries, stack[0], &left_c, &right_c)
    }

    fn materialize_cartesian(
        &mut self,
        entries: &[(UnitAxisId, Rat)],
        root: usize,
        left_c: &[usize],
        right_c: &[usize],
    ) -> TreapId {
        let mut built = vec![EMPTY_TREAP; entries.len()];
        let mut order: Vec<(usize, bool)> = vec![(root, false)];
        while let Some((idx, expanded)) = order.pop() {
            if expanded {
                let l = if left_c[idx] == usize::MAX {
                    EMPTY_TREAP
                } else {
                    built[left_c[idx]]
                };
                let r = if right_c[idx] == usize::MAX {
                    EMPTY_TREAP
                } else {
                    built[right_c[idx]]
                };
                built[idx] = self.make_node(entries[idx].0, entries[idx].1.clone(), l, r);
            } else {
                order.push((idx, true));
                if right_c[idx] != usize::MAX {
                    order.push((right_c[idx], false));
                }
                if left_c[idx] != usize::MAX {
                    order.push((left_c[idx], false));
                }
            }
        }
        built[root]
    }

    /// Persistent `O(log s)` deletion of `target` from a hash-consed treap.
    pub(crate) fn delete(&mut self, root: TreapId, target: UnitAxisId) -> TreapId {
        let mut path: Vec<(TreapId, bool)> = Vec::new();
        let mut cur = root;
        while cur != EMPTY_TREAP {
            let ax = self.nodes[cur.0 as usize].axis;
            if target < ax {
                path.push((cur, true));
                cur = self.nodes[cur.0 as usize].left;
            } else if target > ax {
                path.push((cur, false));
                cur = self.nodes[cur.0 as usize].right;
            } else {
                let l = self.nodes[cur.0 as usize].left;
                let r = self.nodes[cur.0 as usize].right;
                let mut rebuilt = self.join(l, r);
                while let Some((parent, went_left)) = path.pop() {
                    let pn = self.nodes[parent.0 as usize].clone();
                    rebuilt = if went_left {
                        self.make_node(pn.axis, pn.exp, rebuilt, pn.right)
                    } else {
                        self.make_node(pn.axis, pn.exp, pn.left, rebuilt)
                    };
                }
                return rebuilt;
            }
        }
        root
    }

    fn join(&mut self, mut a: TreapId, mut b: TreapId) -> TreapId {
        let mut frames: Vec<(TreapId, bool)> = Vec::new();
        while a != EMPTY_TREAP && b != EMPTY_TREAP {
            let ax_a = self.nodes[a.0 as usize].axis;
            let ax_b = self.nodes[b.0 as usize].axis;
            if treap_prio(ax_a) >= treap_prio(ax_b) {
                frames.push((a, false));
                a = self.nodes[a.0 as usize].right;
            } else {
                frames.push((b, true));
                b = self.nodes[b.0 as usize].left;
            }
        }
        let mut cur = if a != EMPTY_TREAP { a } else { b };
        while let Some((node_id, replace_left)) = frames.pop() {
            let n = self.nodes[node_id.0 as usize].clone();
            cur = if replace_left {
                self.make_node(n.axis, n.exp, cur, n.right)
            } else {
                self.make_node(n.axis, n.exp, n.left, cur)
            };
        }
        cur
    }
}

fn treap_prio(axis: UnitAxisId) -> (u64, u32) {
    (
        mix64(u64::from(axis.0).wrapping_add(0x9E37_79B9_7F4A_7C15)),
        axis.0,
    )
}

fn mix64(mut x: u64) -> u64 {
    x = (x ^ (x >> 30)).wrapping_mul(0xBF58_476D_1CE4_E5B9);
    x = (x ^ (x >> 27)).wrapping_mul(0x94D0_49BB_1331_11EB);
    x ^ (x >> 31)
}

fn hash_int_pair(n: &Int) -> (u64, u64) {
    if let Some(v) = n.as_small() {
        let u = v as u64;
        return (
            mix64(u ^ 0x243F_6A88_85A3_08D3),
            mix64(u.wrapping_mul(0x9E37_79B9_7F4A_7C15) ^ 0x1319_8A2E_0370_7344),
        );
    }
    let s = n.to_string();
    let mut h1 = 0x517C_C1B7_2722_0A95u64;
    let mut h2 = 0xA409_3822_299F_31D0u64;
    for b in s.bytes() {
        h1 = mix64(h1 ^ u64::from(b));
        h2 = mix64(h2.wrapping_mul(31).wrapping_add(u64::from(b)));
    }
    (h1, h2)
}

fn combine_node_hash(axis: UnitAxisId, exp: &Rat, left: u128, right: u128) -> u128 {
    let (n1, n2) = hash_int_pair(exp.num_ref());
    let (d1, d2) = hash_int_pair(exp.den_ref());
    let lo = mix64(
        (left as u64)
            ^ mix64(u64::from(axis.0).wrapping_add(0x9E37_79B9_7F4A_7C15))
            ^ n1.rotate_left(13)
            ^ d1.rotate_left(29)
            ^ (right as u64).rotate_left(7),
    );
    let hi = mix64(
        ((left >> 64) as u64)
            ^ mix64(u64::from(axis.0).wrapping_mul(0x517C_C1B7_2722_0A95))
            ^ n2.rotate_left(19)
            ^ d2.rotate_left(41)
            ^ ((right >> 64) as u64).rotate_left(11),
    );
    u128::from(lo) | (u128::from(hi) << 64)
}
