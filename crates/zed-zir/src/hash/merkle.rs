//! Canonical, order-independent radix-16 compressed prefix Merkle multiset trie
//! for `O(log F)` module function-digest updates.
//!
//! Keys are 33-byte arrays `[exported as u8, digest[0..32]]` indexed as 65
//! canonical nibbles: nibble `0` is `exported` (`0` or `1`) and nibbles `1..65`
//! are the 64 big-endian hex nibbles of the 32-byte BLAKE3 function digest.
//! Every leaf records exact multiplicity (`u64`), and every internal branch
//! commits to its `split_nibble` and all populated children in ascending nibble
//! order (`0..16`). Consequently the root digest depends ONLY on the multiset
//! of `(exported, digest)` pairs—never on `FuncId` numbering or insertion /
//! deletion history—while single-function updates execute in `O(log_16 F)`
//! (~3–4 BLAKE3 hashes) with zero native recursion in strictly safe Rust.

use zed_hash::{Digest, Domain, Hasher};

const TAG_TRIE_EMPTY: u8 = 0x13;
const TAG_TRIE_LEAF: u8 = 0x14;
const TAG_TRIE_BRANCH: u8 = 0x15;

const NONE: u32 = u32::MAX;
const NUM_NIBBLES: usize = 65;

#[derive(Clone, Copy, Debug)]
struct Leaf {
    key: [u8; 33],
    count: u64,
    digest: Digest,
}

#[derive(Clone, Copy, Debug)]
struct Branch {
    split_nibble: u8,
    child_count: u8,
    children: [u32; 16],
    digest: Digest,
}

#[derive(Clone, Copy, Debug)]
enum TrieNode {
    Leaf(Leaf),
    Branch(Branch),
    Free(u32),
}

/// Arena-backed radix-16 compressed prefix Merkle multiset trie over
/// `(exported, Digest)` function entries.
#[derive(Clone, Debug)]
pub struct FuncDigestTrie {
    nodes: Vec<TrieNode>,
    free_head: u32,
    root: u32,
    empty_digest: Digest,
}

impl Default for FuncDigestTrie {
    fn default() -> Self {
        Self::new()
    }
}

impl FuncDigestTrie {
    /// Creates an empty [`FuncDigestTrie`].
    #[must_use]
    pub fn new() -> Self {
        Self::with_capacity(0)
    }

    /// Creates an empty [`FuncDigestTrie`] with pre-reserved arena capacity for `funcs` entries.
    #[must_use]
    pub fn with_capacity(funcs: usize) -> Self {
        let mut h = Hasher::new(Domain::Zir);
        h.write_tag(TAG_TRIE_EMPTY);
        Self {
            nodes: Vec::with_capacity(funcs.saturating_mul(2)),
            free_head: NONE,
            root: NONE,
            empty_digest: h.finish(),
        }
    }

    /// Builds a [`FuncDigestTrie`] from an iterator of `(exported, digest)` entries
    /// in `O(F)` hashes (one bottom-up postorder hash pass after bulk insertion).
    #[must_use]
    pub fn from_entries<I: IntoIterator<Item = (bool, Digest)>>(entries: I) -> Self {
        let iter = entries.into_iter();
        let mut trie = Self::with_capacity(iter.size_hint().0);
        for (exported, digest) in iter {
            trie.insert_inner(make_key(exported, digest), false);
        }
        trie.rehash_all_iterative();
        trie
    }

    /// Returns the canonical, order-independent root digest of this multiset in `O(1)`.
    #[must_use]
    pub fn root_digest(&self) -> Digest {
        if self.root == NONE {
            self.empty_digest
        } else {
            self.node_digest(self.root)
        }
    }

    /// Inserts one `(exported, digest)` occurrence and updates ancestor digests in `O(log F)`.
    pub fn insert(&mut self, exported: bool, digest: Digest) {
        self.insert_inner(make_key(exported, digest), true);
    }

    /// Removes one `(exported, digest)` occurrence and updates ancestor digests in `O(log F)`.
    ///
    /// Returns `true` if a matching entry was present and removed, or `false` if absent.
    pub fn remove(&mut self, exported: bool, digest: Digest) -> bool {
        let key = make_key(exported, digest);
        if self.root == NONE {
            return false;
        }
        let mut path = [(NONE, 0u8); NUM_NIBBLES];
        let mut path_len = 0usize;
        let mut cur = self.root;
        while let TrieNode::Branch(b) = self.nodes[cur as usize] {
            let nib = key_nibble(&key, b.split_nibble);
            let next = b.children[nib as usize];
            if next == NONE {
                return false;
            }
            path[path_len] = (cur, nib);
            path_len += 1;
            cur = next;
        }
        let existing_count = match self.nodes[cur as usize] {
            TrieNode::Leaf(lf) if lf.key == key => lf.count,
            _ => return false,
        };
        if existing_count > 1 {
            let count = existing_count - 1;
            self.nodes[cur as usize] = TrieNode::Leaf(Leaf {
                key,
                count,
                digest: hash_leaf(&key, count),
            });
            self.rehash_path(&path[..path_len]);
            return true;
        }
        self.free_node(cur);
        if path_len == 0 {
            self.root = NONE;
            return true;
        }
        let (parent, nib) = path[path_len - 1];
        path_len -= 1;
        if let Some(only_child) = self.detach_branch_child(parent, nib) {
            self.free_node(parent);
            self.replace_child(&path[..path_len], only_child);
        } else {
            self.rehash_branch(parent);
        }
        self.rehash_path(&path[..path_len]);
        true
    }

    /// Replaces one `(exported, old_digest)` occurrence with `(exported, new_digest)`
    /// in `O(log F)`, inserting `(exported, new_digest)` even if `(exported, old_digest)`
    /// was absent (upsert semantics).
    ///
    /// When `old_digest == new_digest`, performs an `O(1)` no-op and returns `true`.
    /// Otherwise returns `true` iff an existing `(exported, old_digest)` entry was removed.
    pub fn update(&mut self, exported: bool, old_digest: Digest, new_digest: Digest) -> bool {
        if old_digest == new_digest {
            return true;
        }
        let existed = self.remove(exported, old_digest);
        self.insert(exported, new_digest);
        existed
    }

    fn insert_inner(&mut self, key: [u8; 33], rehash: bool) {
        if self.root == NONE {
            self.root = self.alloc_leaf(key, 1, rehash);
            return;
        }
        let sample_key = self.sample_leaf_key(&key);
        let Some(diff) = first_diff_nibble(&key, &sample_key) else {
            self.increment_existing_leaf(&key, rehash);
            return;
        };
        let mut path = [(NONE, 0u8); NUM_NIBBLES];
        let mut path_len = 0usize;
        let mut cur = self.root;
        while let TrieNode::Branch(b) = self.nodes[cur as usize] {
            if b.split_nibble >= diff {
                break;
            }
            let nib = key_nibble(&key, b.split_nibble);
            path[path_len] = (cur, nib);
            path_len += 1;
            cur = b.children[nib as usize];
        }
        let new_leaf = self.alloc_leaf(key, 1, rehash);
        let new_nib = key_nibble(&key, diff);
        if let TrieNode::Branch(ref mut b) = self.nodes[cur as usize]
            && b.split_nibble == diff
        {
            b.children[new_nib as usize] = new_leaf;
            b.child_count += 1;
            if rehash {
                self.rehash_branch(cur);
                self.rehash_path(&path[..path_len]);
            }
            return;
        }
        let mut children = [NONE; 16];
        children[key_nibble(&sample_key, diff) as usize] = cur;
        children[new_nib as usize] = new_leaf;
        let branch = self.alloc_node(TrieNode::Branch(Branch {
            split_nibble: diff,
            child_count: 2,
            children,
            digest: Digest::ZERO,
        }));
        if rehash {
            self.rehash_branch(branch);
        }
        self.replace_child(&path[..path_len], branch);
        if rehash {
            self.rehash_path(&path[..path_len]);
        }
    }

    fn sample_leaf_key(&self, key: &[u8; 33]) -> [u8; 33] {
        let mut cur = self.root;
        loop {
            match self.nodes[cur as usize] {
                TrieNode::Leaf(lf) => return lf.key,
                TrieNode::Branch(b) => {
                    let next = b.children[key_nibble(key, b.split_nibble) as usize];
                    cur = if next != NONE {
                        next
                    } else {
                        b.children.into_iter().find(|&c| c != NONE).unwrap_or(NONE)
                    };
                }
                TrieNode::Free(_) => return [0u8; 33],
            }
        }
    }

    fn increment_existing_leaf(&mut self, key: &[u8; 33], rehash: bool) {
        let mut path = [(NONE, 0u8); NUM_NIBBLES];
        let mut path_len = 0usize;
        let mut cur = self.root;
        while let TrieNode::Branch(b) = self.nodes[cur as usize] {
            let nib = key_nibble(key, b.split_nibble);
            path[path_len] = (cur, nib);
            path_len += 1;
            cur = b.children[nib as usize];
        }
        if let TrieNode::Leaf(ref mut lf) = self.nodes[cur as usize] {
            lf.count = lf.count.saturating_add(1);
            if rehash {
                lf.digest = hash_leaf(key, lf.count);
            }
        }
        if rehash {
            self.rehash_path(&path[..path_len]);
        }
    }

    fn detach_branch_child(&mut self, parent: u32, nib: u8) -> Option<u32> {
        let TrieNode::Branch(ref mut b) = self.nodes[parent as usize] else {
            return None;
        };
        b.children[nib as usize] = NONE;
        b.child_count -= 1;
        if b.child_count == 1 {
            b.children.iter().copied().find(|&c| c != NONE)
        } else {
            None
        }
    }

    fn replace_child(&mut self, path: &[(u32, u8)], new_child: u32) {
        if let Some(&(parent, nib)) = path.last() {
            if let TrieNode::Branch(ref mut b) = self.nodes[parent as usize] {
                b.children[nib as usize] = new_child;
            }
        } else {
            self.root = new_child;
        }
    }

    fn rehash_all_iterative(&mut self) {
        if self.root == NONE {
            return;
        }
        let mut stack: Vec<(u32, bool)> = Vec::with_capacity(self.nodes.len().min(128));
        stack.push((self.root, false));
        while let Some((idx, expanded)) = stack.pop() {
            match self.nodes[idx as usize] {
                TrieNode::Leaf(mut lf) => {
                    lf.digest = hash_leaf(&lf.key, lf.count);
                    self.nodes[idx as usize] = TrieNode::Leaf(lf);
                }
                TrieNode::Branch(b) => {
                    if expanded {
                        self.rehash_branch(idx);
                    } else {
                        stack.push((idx, true));
                        for c in b.children {
                            if c != NONE {
                                stack.push((c, false));
                            }
                        }
                    }
                }
                TrieNode::Free(_) => {}
            }
        }
    }

    fn rehash_path(&mut self, path: &[(u32, u8)]) {
        for &(branch, _) in path.iter().rev() {
            self.rehash_branch(branch);
        }
    }

    fn rehash_branch(&mut self, idx: u32) {
        let TrieNode::Branch(b) = self.nodes[idx as usize] else {
            return;
        };
        let mut h = Hasher::new(Domain::Zir);
        h.write_tag(TAG_TRIE_BRANCH);
        h.write_tag(b.split_nibble);
        for (nib, &child) in b.children.iter().enumerate() {
            if child != NONE {
                h.write_tag(nib as u8);
                h.write_digest(self.node_digest(child));
            }
        }
        let bd = h.finish();
        if let TrieNode::Branch(ref mut slot) = self.nodes[idx as usize] {
            slot.digest = bd;
        }
    }

    fn node_digest(&self, idx: u32) -> Digest {
        match self.nodes[idx as usize] {
            TrieNode::Leaf(lf) => lf.digest,
            TrieNode::Branch(b) => b.digest,
            TrieNode::Free(_) => Digest::ZERO,
        }
    }

    fn alloc_leaf(&mut self, key: [u8; 33], count: u64, rehash: bool) -> u32 {
        let digest = if rehash {
            hash_leaf(&key, count)
        } else {
            Digest::ZERO
        };
        self.alloc_node(TrieNode::Leaf(Leaf { key, count, digest }))
    }

    fn alloc_node(&mut self, node: TrieNode) -> u32 {
        if self.free_head != NONE {
            let idx = self.free_head;
            if let TrieNode::Free(next) = self.nodes[idx as usize] {
                self.free_head = next;
            }
            self.nodes[idx as usize] = node;
            idx
        } else {
            let idx = u32::try_from(self.nodes.len()).unwrap_or(u32::MAX);
            self.nodes.push(node);
            idx
        }
    }

    fn free_node(&mut self, idx: u32) {
        self.nodes[idx as usize] = TrieNode::Free(self.free_head);
        self.free_head = idx;
    }
}

fn make_key(exported: bool, digest: Digest) -> [u8; 33] {
    let mut key = [0u8; 33];
    key[0] = u8::from(exported);
    key[1..33].copy_from_slice(digest.as_bytes());
    key
}

fn key_nibble(key: &[u8; 33], nibble: u8) -> u8 {
    if nibble == 0 {
        key[0]
    } else {
        let idx = (nibble - 1) as usize;
        let byte = key[1 + (idx >> 1)];
        if (idx & 1) == 0 {
            byte >> 4
        } else {
            byte & 0x0f
        }
    }
}

fn first_diff_nibble(a: &[u8; 33], b: &[u8; 33]) -> Option<u8> {
    if a[0] != b[0] {
        return Some(0);
    }
    for i in 0..32 {
        let diff = a[1 + i] ^ b[1 + i];
        if diff != 0 {
            let base = (i * 2 + 1) as u8;
            return Some(if (diff & 0xf0) != 0 { base } else { base + 1 });
        }
    }
    None
}

fn hash_leaf(key: &[u8; 33], count: u64) -> Digest {
    let mut h = Hasher::new(Domain::Zir);
    h.write_tag(TAG_TRIE_LEAF);
    h.write_bytes(key);
    h.write_u64(count);
    h.finish()
}

#[cfg(test)]
mod tests {
    use super::*;

    fn mk(n: u64) -> Digest {
        let mut h = Hasher::new(Domain::Zir);
        h.write_u64(n);
        h.finish()
    }

    fn d_patch(pos: usize, byte: u8) -> Digest {
        let mut bytes = [0x12u8; 32];
        bytes[pos] = byte;
        Digest::from_bytes(bytes)
    }

    #[test]
    fn order_independent_multiplicity_and_roundtrip_updates() {
        let empty = FuncDigestTrie::default();
        assert_eq!(empty.root_digest(), FuncDigestTrie::new().root_digest());
        assert!(!FuncDigestTrie::new().remove(false, mk(1)));
        let items: Vec<(bool, Digest)> = (0..64u64).map(|i| (i % 3 == 0, mk(i % 29))).collect();
        let bulk = FuncDigestTrie::from_entries(items.iter().copied());
        let (mut fwd, mut rev) = (FuncDigestTrie::new(), FuncDigestTrie::new());
        items.iter().for_each(|&(e, d)| fwd.insert(e, d));
        items.iter().rev().for_each(|&(e, d)| rev.insert(e, d));
        assert_eq!(bulk.root_digest(), fwd.root_digest());
        assert_eq!(fwd.root_digest(), rev.root_digest());
        assert!(!fwd.remove(true, mk(9999)));
        let mut with_extra = fwd.clone();
        with_extra.insert(items[0].0, items[0].1);
        assert_ne!(with_extra.root_digest(), fwd.root_digest());
        assert!(with_extra.remove(items[0].0, items[0].1));
        assert_eq!(with_extra.root_digest(), fwd.root_digest());
        let mut updated = fwd.clone();
        assert!(updated.update(items[5].0, items[5].1, items[5].1));
        assert_eq!(updated.root_digest(), fwd.root_digest());
        assert!(updated.update(items[5].0, items[5].1, mk(77777)));
        let mut expected = items.clone();
        expected[5].1 = mk(77777);
        let want1 = FuncDigestTrie::from_entries(expected.iter().copied()).root_digest();
        assert_eq!(updated.root_digest(), want1);
        assert!(!updated.update(true, mk(88888), mk(99999)));
        expected.push((true, mk(99999)));
        let want2 = FuncDigestTrie::from_entries(expected).root_digest();
        assert_eq!(updated.root_digest(), want2);
        assert!(items.iter().all(|&(e, d)| fwd.remove(e, d)));
        assert_eq!(fwd.root_digest(), empty.root_digest());
    }

    #[test]
    fn shared_prefix_branch_splitting_and_collapsing() {
        let d_a = Digest::from_bytes([0x12; 32]);
        let all = [
            (false, d_a),
            (false, d_patch(0, 0x13)),
            (false, d_patch(0, 0x14)),
            (false, d_patch(31, 0x13)),
            (false, d_patch(0, 0x22)),
            (true, d_a),
        ];
        let bulk = FuncDigestTrie::from_entries(all);
        let mut inc = FuncDigestTrie::new();
        all.iter().rev().for_each(|&(exp, d)| inc.insert(exp, d));
        assert_eq!(inc.root_digest(), bulk.root_digest());
        assert!(!inc.remove(false, d_patch(31, 0x1f)));
        for (i, &(exp, d)) in all.iter().enumerate() {
            assert!(inc.remove(exp, d));
            let want = FuncDigestTrie::from_entries(all[i + 1..].iter().copied()).root_digest();
            assert_eq!(inc.root_digest(), want);
        }
    }
}
