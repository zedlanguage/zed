//! Persistent structural `diff` directly over [`ObjTag::PMap`] AVL trees on
//! [`RtHeap`] with `O(1)` physical pointer-identity subtree skipping (`a == b`),
//! `O(m log(n/m + 1))` structural work, and exact RC accounting (100% iterative,
//! 100% safe Rust).

use crate::heap::{ObjTag, RtError, RtHeap};
use crate::word::Word;

/// Encoded diff atoms passed into [`RtHeap::pmap_struct_diff`].
#[derive(Clone, Copy, Debug)]
pub struct PMapDiffAtoms {
    /// Diff mode: `0 = Symmetric`, `1 = LeftOnly`, `2 = RightOnly`, `3 = AddedOrChanged`.
    pub mode: u8,
    /// `#removed` atom ID.
    pub removed: u32,
    /// `#changed` atom ID.
    pub changed: u32,
    /// `#added` atom ID.
    pub added: u32,
}

enum DiffTask {
    Run { a: Word, b: Word },
    JoinWith { key: Word, val: Word },
    Join2,
}

impl RtHeap {
    /// Computes the structural delta between two borrowed `ObjTag::PMap` trees,
    /// skipping physically identical shared subtrees (`a == b`) in `O(1)` time.
    pub(crate) fn pmap_struct_diff_inner(
        &mut self,
        old_map: Word,
        new_map: Word,
        atoms: PMapDiffAtoms,
    ) -> Result<Word, RtError> {
        let (old_mat, old_owned) = if self.is_flat_map_word(old_map) {
            (self.flat_map_to_pmap_inner(old_map)?, true)
        } else {
            (old_map, false)
        };
        let (new_mat, new_owned) = if self.is_flat_map_word(new_map) {
            match self.flat_map_to_pmap_inner(new_map) {
                Ok(w) => (w, true),
                Err(err) => {
                    if old_owned {
                        self.release_live(old_mat);
                    }
                    return Err(err);
                }
            }
        } else {
            (new_map, false)
        };
        let res = self.pmap_struct_diff_trees(old_mat, new_mat, atoms);
        if old_owned {
            self.release_live(old_mat);
        }
        if new_owned {
            self.release_live(new_mat);
        }
        res
    }

    fn pmap_struct_diff_trees(
        &mut self,
        old_map: Word,
        new_map: Word,
        atoms: PMapDiffAtoms,
    ) -> Result<Word, RtError> {
        let (_, ra) = self.tree_wrapper_root(old_map, ObjTag::PMap)?;
        let (_, rb) = self.tree_wrapper_root(new_map, ObjTag::PMap)?;
        if ra == rb {
            return self.alloc_pmap_empty();
        }
        self.retain_live(ra);
        self.retain_live(rb);
        let mut tasks = vec![DiffTask::Run { a: ra, b: rb }];
        let mut results: Vec<Word> = Vec::new();
        while let Some(task) = tasks.pop() {
            let step = match task {
                DiffTask::Run { a, b } => {
                    self.step_pmap_diff(a, b, atoms, &mut tasks, &mut results)
                }
                DiffTask::JoinWith { key, val } => {
                    self.finish_diff_join(Some((key, val)), &mut results)
                }
                DiffTask::Join2 => self.finish_diff_join(None, &mut results),
            };
            if let Err(err) = step {
                self.cleanup_diff_state(tasks, results);
                return Err(err);
            }
        }
        let root = results.pop().unwrap_or(Word::unit());
        self.alloc_tree_wrapper(ObjTag::PMap, root)
    }

    fn step_pmap_diff(
        &mut self,
        a: Word,
        b: Word,
        atoms: PMapDiffAtoms,
        tasks: &mut Vec<DiffTask>,
        results: &mut Vec<Word>,
    ) -> Result<(), RtError> {
        if a == b {
            self.release_live(a);
            self.release_live(b);
            results.push(Word::unit());
            return Ok(());
        }
        let a_ptr = Self::opt_ptr(a);
        let b_ptr = Self::opt_ptr(b);
        match (a_ptr, b_ptr) {
            (Some(_), None) => {
                let res = self.map_pmap_one_side(a, atoms.mode, true, atoms.removed);
                self.release_live(a);
                results.push(res?);
                Ok(())
            }
            (None, Some(_)) => {
                let res = self.map_pmap_one_side(b, atoms.mode, false, atoms.added);
                self.release_live(b);
                results.push(res?);
                Ok(())
            }
            (Some(_), Some(bp)) => {
                let bb = *self.pmap_node_ref(bp);
                let (a_left, found, a_right) = match self.avl_split_kv(a, bb.key) {
                    Ok(t) => t,
                    Err(err) => {
                        self.release_live(a);
                        self.release_live(b);
                        return Err(err);
                    }
                };
                self.retain_live(bb.key);
                self.retain_live(bb.val);
                self.retain_live(bb.left);
                self.retain_live(bb.right);
                self.release_live(a);
                self.release_live(b);
                let mid = match self.build_diff_pivot(found, bb.key, bb.val, atoms) {
                    Ok(m) => m,
                    Err(err) => {
                        self.release_live(a_left);
                        self.release_live(a_right);
                        self.release_live(bb.left);
                        self.release_live(bb.right);
                        return Err(err);
                    }
                };
                match mid {
                    Some((k, v)) => tasks.push(DiffTask::JoinWith { key: k, val: v }),
                    None => tasks.push(DiffTask::Join2),
                }
                tasks.push(DiffTask::Run {
                    a: a_right,
                    b: bb.right,
                });
                tasks.push(DiffTask::Run {
                    a: a_left,
                    b: bb.left,
                });
                Ok(())
            }
            (None, None) => Ok(()),
        }
    }

    fn release_three(&mut self, a: Word, b: Word, c: Word) {
        self.release_live(a);
        self.release_live(b);
        self.release_live(c);
    }

    fn build_diff_pivot(
        &mut self,
        found: Option<(Word, Word)>,
        b_key: Word,
        b_val: Word,
        atoms: PMapDiffAtoms,
    ) -> Result<Option<(Word, Word)>, RtError> {
        match found {
            None => match atoms.mode {
                0 => match self.alloc_atom_payload_inner(atoms.added, b_val) {
                    Ok(wrapped) => {
                        self.release_live(b_val);
                        Ok(Some((b_key, wrapped)))
                    }
                    Err(err) => {
                        self.release_live(b_key);
                        self.release_live(b_val);
                        Err(err)
                    }
                },
                2 | 3 => Ok(Some((b_key, b_val))),
                _ => {
                    self.release_live(b_key);
                    self.release_live(b_val);
                    Ok(None)
                }
            },
            Some((a_key, a_val)) => {
                self.release_live(a_key);
                let same = match self.words_eq_inner(a_val, b_val) {
                    Ok(eq) => eq,
                    Err(err) => {
                        self.release_three(a_val, b_key, b_val);
                        return Err(err);
                    }
                };
                if same {
                    self.release_three(a_val, b_key, b_val);
                    return Ok(None);
                }
                match atoms.mode {
                    0 => {
                        let pair = match self.alloc_tuple_inner(&[a_val, b_val]) {
                            Ok(p) => {
                                self.release_live(a_val);
                                self.release_live(b_val);
                                p
                            }
                            Err(err) => {
                                self.release_three(a_val, b_key, b_val);
                                return Err(err);
                            }
                        };
                        match self.alloc_atom_payload_inner(atoms.changed, pair) {
                            Ok(wrapped) => {
                                self.release_live(pair);
                                Ok(Some((b_key, wrapped)))
                            }
                            Err(err) => {
                                self.release_live(pair);
                                self.release_live(b_key);
                                Err(err)
                            }
                        }
                    }
                    3 => {
                        self.release_live(a_val);
                        Ok(Some((b_key, b_val)))
                    }
                    _ => {
                        self.release_three(a_val, b_key, b_val);
                        Ok(None)
                    }
                }
            }
        }
    }

    fn map_pmap_one_side(
        &mut self,
        root: Word,
        mode: u8,
        is_left: bool,
        wrap_atom: u32,
    ) -> Result<Word, RtError> {
        let keep = matches!((mode, is_left), (0, _) | (1, true) | (2 | 3, false));
        if !keep {
            return Ok(Word::unit());
        }
        if mode != 0 {
            self.retain_live(root);
            return Ok(root);
        }
        enum WrapTask {
            Visit(Word),
            Build { key: Word, val: Word },
        }
        let mut stack = vec![WrapTask::Visit(root)];
        let mut out: Vec<Word> = Vec::new();
        while let Some(task) = stack.pop() {
            match task {
                WrapTask::Visit(node) => {
                    let Some(ptr) = Self::opt_ptr(node) else {
                        out.push(Word::unit());
                        continue;
                    };
                    let b = *self.pmap_node_ref(ptr);
                    stack.push(WrapTask::Build {
                        key: b.key,
                        val: b.val,
                    });
                    stack.push(WrapTask::Visit(b.right));
                    stack.push(WrapTask::Visit(b.left));
                }
                WrapTask::Build { key, val } => {
                    let r = out.pop().unwrap_or(Word::unit());
                    let l = out.pop().unwrap_or(Word::unit());
                    let wrapped = match self.alloc_atom_payload_inner(wrap_atom, val) {
                        Ok(w) => w,
                        Err(err) => {
                            self.release_live(l);
                            self.release_live(r);
                            for w in out {
                                self.release_live(w);
                            }
                            return Err(err);
                        }
                    };
                    self.retain_live(key);
                    match self.alloc_pmap_node_ptr_owned(key, wrapped, l, r) {
                        Ok(ptr) => out.push(Self::word_from_ptr(ptr)),
                        Err(err) => {
                            for w in out {
                                self.release_live(w);
                            }
                            return Err(err);
                        }
                    }
                }
            }
        }
        Ok(out.pop().unwrap_or(Word::unit()))
    }

    fn finish_diff_join(
        &mut self,
        mid: Option<(Word, Word)>,
        results: &mut Vec<Word>,
    ) -> Result<(), RtError> {
        let right = results.pop().unwrap_or(Word::unit());
        let left = results.pop().unwrap_or(Word::unit());
        let merged = match mid {
            Some((k, v)) => self.avl_join_owned(left, k, v, right)?,
            None => self.avl_join2_owned(left, right)?,
        };
        results.push(merged);
        Ok(())
    }

    fn cleanup_diff_state(&mut self, tasks: Vec<DiffTask>, results: Vec<Word>) {
        for t in tasks {
            match t {
                DiffTask::Run { a, b } => {
                    self.release_live(a);
                    self.release_live(b);
                }
                DiffTask::JoinWith { key, val } => {
                    self.release_live(key);
                    self.release_live(val);
                }
                DiffTask::Join2 => {}
            }
        }
        for r in results {
            self.release_live(r);
        }
    }
}
