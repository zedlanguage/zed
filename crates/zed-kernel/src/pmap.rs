//! Arena-owned persistent balanced AVL map (`u32` handles, zero `Rc`/`Arc`,
//! zero native recursion) backing `O(log n)` persistent `MapSet`/`MapRemove`/
//! `SetInsert`/`SetRemove` chains inside [`crate::family::FamilyArena`].

use std::cmp::Ordering;
use std::collections::BTreeMap;

use zed_num::Int;

use crate::value::Value;

/// Sentinel handle denoting an empty persistent map.
pub(crate) const PMAP_EMPTY: u32 = u32::MAX;

#[derive(Clone, Debug)]
struct PMapNode {
    key: Value,
    val: Value,
    left: u32,
    right: u32,
    height: u8,
    size: u32,
}

/// Flat arena of immutable path-copied AVL nodes indexed by `u32`.
#[derive(Clone, Debug, Default)]
pub(crate) struct PMapArena {
    nodes: Vec<PMapNode>,
}

impl PMapArena {
    #[must_use]
    pub(crate) const fn new() -> Self {
        Self { nodes: Vec::new() }
    }

    #[must_use]
    fn height(&self, id: u32) -> i32 {
        if id == PMAP_EMPTY {
            0
        } else {
            i32::from(self.nodes[id as usize].height)
        }
    }

    #[must_use]
    pub(crate) fn len(&self, id: u32) -> usize {
        if id == PMAP_EMPTY {
            0
        } else {
            self.nodes[id as usize].size as usize
        }
    }

    fn alloc(&mut self, key: Value, val: Value, left: u32, right: u32) -> u32 {
        let h = self.height(left).max(self.height(right)) + 1;
        let sz = (self.len(left) + self.len(right) + 1) as u32;
        let id = u32::try_from(self.nodes.len()).unwrap_or(u32::MAX - 1);
        self.nodes.push(PMapNode {
            key,
            val,
            left,
            right,
            height: u8::try_from(h).unwrap_or(u8::MAX),
            size: sz,
        });
        id
    }

    fn balance(&mut self, key: Value, val: Value, left: u32, right: u32) -> u32 {
        let bf = self.height(left) - self.height(right);
        if bf > 1 {
            let l = self.nodes[left as usize].clone();
            if self.height(l.left) >= self.height(l.right) {
                let nr = self.alloc(key, val, l.right, right);
                return self.alloc(l.key, l.val, l.left, nr);
            }
            let lr = self.nodes[l.right as usize].clone();
            let nl = self.alloc(l.key, l.val, l.left, lr.left);
            let nr = self.alloc(key, val, lr.right, right);
            return self.alloc(lr.key, lr.val, nl, nr);
        }
        if bf < -1 {
            let r = self.nodes[right as usize].clone();
            if self.height(r.right) >= self.height(r.left) {
                let nl = self.alloc(key, val, left, r.left);
                return self.alloc(r.key, r.val, nl, r.right);
            }
            let rl = self.nodes[r.left as usize].clone();
            let nl = self.alloc(key, val, left, rl.left);
            let nr = self.alloc(r.key, r.val, rl.right, r.right);
            return self.alloc(rl.key, rl.val, nl, nr);
        }
        self.alloc(key, val, left, right)
    }

    fn rebuild_path(&mut self, mut cur: u32, mut path: Vec<(u32, bool)>) -> u32 {
        while let Some((pid, went_left)) = path.pop() {
            let p = self.nodes[pid as usize].clone();
            cur = if went_left {
                self.balance(p.key, p.val, cur, p.right)
            } else {
                self.balance(p.key, p.val, p.left, cur)
            };
        }
        cur
    }

    /// Persistent `O(log n)` insert/update returning the new root handle.
    pub(crate) fn insert(&mut self, root: u32, key: Value, val: Value) -> u32 {
        let mut path: Vec<(u32, bool)> = Vec::new();
        let mut cur = root;
        while cur != PMAP_EMPTY {
            let node = &self.nodes[cur as usize];
            match key.cmp(&node.key) {
                Ordering::Less => {
                    path.push((cur, true));
                    cur = node.left;
                }
                Ordering::Greater => {
                    path.push((cur, false));
                    cur = node.right;
                }
                Ordering::Equal => {
                    let (l, r) = (node.left, node.right);
                    let replaced = self.alloc(key, val, l, r);
                    return self.rebuild_path(replaced, path);
                }
            }
        }
        let leaf = self.alloc(key, val, PMAP_EMPTY, PMAP_EMPTY);
        self.rebuild_path(leaf, path)
    }

    /// Persistent `O(log n)` removal returning the new root handle.
    pub(crate) fn remove(&mut self, root: u32, key: &Value) -> u32 {
        let mut path: Vec<(u32, bool)> = Vec::new();
        let mut cur = root;
        while cur != PMAP_EMPTY {
            let node = &self.nodes[cur as usize];
            match key.cmp(&node.key) {
                Ordering::Less => {
                    path.push((cur, true));
                    cur = node.left;
                }
                Ordering::Greater => {
                    path.push((cur, false));
                    cur = node.right;
                }
                Ordering::Equal => {
                    let (l, r) = (node.left, node.right);
                    let replacement = if l == PMAP_EMPTY {
                        r
                    } else if r == PMAP_EMPTY {
                        l
                    } else {
                        let (sk, sv, new_r) = self.pop_min(r);
                        self.balance(sk, sv, l, new_r)
                    };
                    return self.rebuild_path(replacement, path);
                }
            }
        }
        root
    }

    fn pop_min(&mut self, root: u32) -> (Value, Value, u32) {
        let mut path: Vec<(u32, bool)> = Vec::new();
        let mut cur = root;
        while self.nodes[cur as usize].left != PMAP_EMPTY {
            path.push((cur, true));
            cur = self.nodes[cur as usize].left;
        }
        let min_node = self.nodes[cur as usize].clone();
        let new_root = self.rebuild_path(min_node.right, path);
        (min_node.key, min_node.val, new_root)
    }

    /// Iterative `O(log n)` lookup.
    #[must_use]
    pub(crate) fn get(&self, mut cur: u32, key: &Value) -> Option<&Value> {
        while cur != PMAP_EMPTY {
            let node = &self.nodes[cur as usize];
            match key.cmp(&node.key) {
                Ordering::Less => cur = node.left,
                Ordering::Greater => cur = node.right,
                Ordering::Equal => return Some(&node.val),
            }
        }
        None
    }

    #[must_use]
    pub(crate) fn contains_key(&self, root: u32, key: &Value) -> bool {
        self.get(root, key).is_some()
    }

    /// Iterative `O(log n)` 0-based rank of `key` in sorted key order, if present.
    #[must_use]
    pub(crate) fn rank_of(&self, mut cur: u32, key: &Value) -> Option<usize> {
        let mut rank = 0usize;
        while cur != PMAP_EMPTY {
            let node = &self.nodes[cur as usize];
            match key.cmp(&node.key) {
                Ordering::Less => cur = node.left,
                Ordering::Greater => {
                    rank += self.len(node.left) + 1;
                    cur = node.right;
                }
                Ordering::Equal => return Some(rank + self.len(node.left)),
            }
        }
        None
    }

    /// Iterative `O(log n)` minimum entry.
    #[must_use]
    pub(crate) fn first(&self, mut cur: u32) -> Option<(&Value, &Value)> {
        if cur == PMAP_EMPTY {
            return None;
        }
        while self.nodes[cur as usize].left != PMAP_EMPTY {
            cur = self.nodes[cur as usize].left;
        }
        let n = &self.nodes[cur as usize];
        Some((&n.key, &n.val))
    }

    /// Iterative `O(log n)` maximum entry.
    #[must_use]
    pub(crate) fn last(&self, mut cur: u32) -> Option<(&Value, &Value)> {
        if cur == PMAP_EMPTY {
            return None;
        }
        while self.nodes[cur as usize].right != PMAP_EMPTY {
            cur = self.nodes[cur as usize].right;
        }
        let n = &self.nodes[cur as usize];
        Some((&n.key, &n.val))
    }

    /// Builds a balanced persistent tree from a sorted `BTreeMap` in `O(n)` time.
    pub(crate) fn build_from_btree(&mut self, map: &BTreeMap<Value, Value>) -> u32 {
        if map.is_empty() {
            return PMAP_EMPTY;
        }
        let items: Vec<(Value, Value)> = map.iter().map(|(k, v)| (k.clone(), v.clone())).collect();
        self.build_balanced(&items)
    }

    fn build_balanced(&mut self, items: &[(Value, Value)]) -> u32 {
        enum Task {
            Split(usize, usize),
            Join(usize),
        }
        let mut work = vec![Task::Split(0, items.len())];
        let mut built: Vec<u32> = Vec::new();
        while let Some(task) = work.pop() {
            match task {
                Task::Split(lo, hi) => {
                    if lo >= hi {
                        built.push(PMAP_EMPTY);
                    } else {
                        let mid = lo + (hi - lo) / 2;
                        work.push(Task::Join(mid));
                        work.push(Task::Split(mid + 1, hi));
                        work.push(Task::Split(lo, mid));
                    }
                }
                Task::Join(mid) => {
                    let right = built.pop().unwrap_or(PMAP_EMPTY);
                    let left = built.pop().unwrap_or(PMAP_EMPTY);
                    let (k, v) = &items[mid];
                    built.push(self.alloc(k.clone(), v.clone(), left, right));
                }
            }
        }
        built.pop().unwrap_or(PMAP_EMPTY)
    }

    /// Iterative in-order extraction into a sorted `Vec<(Value, Value)>`.
    #[must_use]
    pub(crate) fn to_entries(&self, root: u32) -> Vec<(Value, Value)> {
        let mut out = Vec::with_capacity(self.len(root));
        let mut stack = Vec::new();
        let mut cur = root;
        while cur != PMAP_EMPTY || !stack.is_empty() {
            while cur != PMAP_EMPTY {
                stack.push(cur);
                cur = self.nodes[cur as usize].left;
            }
            if let Some(id) = stack.pop() {
                let n = &self.nodes[id as usize];
                out.push((n.key.clone(), n.val.clone()));
                cur = n.right;
            }
        }
        out
    }

    /// Iterative in-order conversion to a `BTreeMap`.
    #[must_use]
    pub(crate) fn to_btree(&self, root: u32) -> BTreeMap<Value, Value> {
        self.to_entries(root).into_iter().collect()
    }

    /// Returns `true` when `root` is non-empty and its keys are a contiguous integer interval.
    #[must_use]
    pub(crate) fn is_contiguous_int_interval(&self, root: u32) -> bool {
        let mut prev: Option<&Int> = None;
        let mut stack = Vec::new();
        let mut cur = root;
        while cur != PMAP_EMPTY || !stack.is_empty() {
            while cur != PMAP_EMPTY {
                stack.push(cur);
                cur = self.nodes[cur as usize].left;
            }
            if let Some(id) = stack.pop() {
                let n = &self.nodes[id as usize];
                let Value::Int(ref k) = n.key else {
                    return false;
                };
                if let Some(p) = prev
                    && k.sub(p) != Int::one()
                {
                    return false;
                }
                prev = Some(k);
                cur = n.right;
            }
        }
        prev.is_some()
    }
}
