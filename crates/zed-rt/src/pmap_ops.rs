//! Iterative AVL `split` and optimal `O(m log(n/m + 1))` set/map algebra
//! (`union`, `intersection`, `diff`) using explicit work-stacks (zero native recursion).

use std::cmp::Ordering;

use crate::heap::{ObjTag, RtError, RtHeap};
use crate::pmap::MAX_AVL_DEPTH;
use crate::word::Word;

#[derive(Clone, Copy)]
pub(crate) enum CombineOp {
    Union,
    Intersect,
    Diff,
}

#[derive(Clone, Copy)]
struct SplitFrame {
    key: Word,
    val: Word,
    sibling: Word,
}

enum CombineTask {
    Run { a: Word, b: Word },
    JoinWith { key: Word, val: Word },
    Join2,
}

impl RtHeap {
    /// Splits borrowed `root` around `pivot`, returning owned `(less, Option<val>, greater)`.
    pub(crate) fn avl_split(
        &mut self,
        root: Word,
        pivot: Word,
    ) -> Result<(Word, Option<Word>, Word), RtError> {
        let mut left_frames = [SplitFrame {
            key: Word::unit(),
            val: Word::unit(),
            sibling: Word::unit(),
        }; MAX_AVL_DEPTH];
        let mut left_len = 0usize;
        let mut right_frames = left_frames;
        let mut right_len = 0usize;
        let mut cur = root;
        let mut found: Option<Word> = None;
        let (l_acc, r_acc) = loop {
            let Some(ptr) = Self::opt_ptr(cur) else {
                break (Word::unit(), Word::unit());
            };
            let b = self.pmap_node_ref(ptr);
            let ord = if let (Some(kx), Some(ky)) = (pivot.as_int(), b.key.as_int()) {
                kx.cmp(&ky)
            } else {
                self.cmp_words(pivot, b.key)?
            };
            match ord {
                Ordering::Equal => {
                    let (val, left, right) = (b.val, b.left, b.right);
                    self.retain_live(val);
                    self.retain_live(left);
                    self.retain_live(right);
                    found = Some(val);
                    break (left, right);
                }
                Ordering::Less => {
                    right_frames[right_len] = SplitFrame {
                        key: b.key,
                        val: b.val,
                        sibling: b.right,
                    };
                    right_len += 1;
                    cur = b.left;
                }
                Ordering::Greater => {
                    left_frames[left_len] = SplitFrame {
                        key: b.key,
                        val: b.val,
                        sibling: b.left,
                    };
                    left_len += 1;
                    cur = b.right;
                }
            }
        };
        let l_acc = match self.rejoin_split_side(&left_frames[..left_len], l_acc, true) {
            Ok(w) => w,
            Err(err) => {
                self.release_live(r_acc);
                if let Some(v) = found {
                    self.release_live(v);
                }
                return Err(err);
            }
        };
        let r_acc = match self.rejoin_split_side(&right_frames[..right_len], r_acc, false) {
            Ok(w) => w,
            Err(err) => {
                self.release_live(l_acc);
                if let Some(v) = found {
                    self.release_live(v);
                }
                return Err(err);
            }
        };
        Ok((l_acc, found, r_acc))
    }

    fn rejoin_split_side(
        &mut self,
        frames: &[SplitFrame],
        mut acc: Word,
        sibling_on_left: bool,
    ) -> Result<Word, RtError> {
        for frame in frames.iter().rev() {
            self.retain_live(frame.sibling);
            self.retain_live(frame.key);
            self.retain_live(frame.val);
            acc = if sibling_on_left {
                self.avl_join_owned(frame.sibling, frame.key, frame.val, acc)?
            } else {
                self.avl_join_owned(acc, frame.key, frame.val, frame.sibling)?
            };
        }
        Ok(acc)
    }

    /// Computes canonical union of two maps (`b` wins on duplicate keys) in `O(m log(n/m + 1))`.
    pub fn pmap_union(&mut self, a: Word, b: Word) -> Result<Word, RtError> {
        self.tree_wrapper_combine(ObjTag::PMap, CombineOp::Union, a, b)
    }

    /// Computes canonical intersection of two maps (`a`'s value kept) in `O(m log(n/m + 1))`.
    pub fn pmap_intersect(&mut self, a: Word, b: Word) -> Result<Word, RtError> {
        self.tree_wrapper_combine(ObjTag::PMap, CombineOp::Intersect, a, b)
    }

    /// Computes canonical difference `a \ b` of two maps in `O(m log(n/m + 1))`.
    pub fn pmap_diff(&mut self, a: Word, b: Word) -> Result<Word, RtError> {
        self.tree_wrapper_combine(ObjTag::PMap, CombineOp::Diff, a, b)
    }

    pub(crate) fn tree_wrapper_combine(
        &mut self,
        tag: ObjTag,
        op: CombineOp,
        a: Word,
        b: Word,
    ) -> Result<Word, RtError> {
        let (_, ra) = self.tree_wrapper_root(a, tag)?;
        let (_, rb) = self.tree_wrapper_root(b, tag)?;
        let out_root = self.avl_combine_roots(op, ra, rb)?;
        self.alloc_tree_wrapper(tag, out_root)
    }

    fn avl_combine_roots(&mut self, op: CombineOp, ra: Word, rb: Word) -> Result<Word, RtError> {
        self.retain_live(ra);
        self.retain_live(rb);
        let mut tasks = vec![CombineTask::Run { a: ra, b: rb }];
        let mut results: Vec<Word> = Vec::new();
        while let Some(task) = tasks.pop() {
            let step = match task {
                CombineTask::Run { a, b } => {
                    self.step_combine_run(op, a, b, &mut tasks, &mut results)
                }
                CombineTask::JoinWith { key, val } => {
                    let (r, l) = (
                        results.pop().unwrap_or_else(Word::unit),
                        results.pop().unwrap_or_else(Word::unit),
                    );
                    self.avl_join_owned(l, key, val, r).map(|w| results.push(w))
                }
                CombineTask::Join2 => {
                    let (r, l) = (
                        results.pop().unwrap_or_else(Word::unit),
                        results.pop().unwrap_or_else(Word::unit),
                    );
                    self.avl_join2_owned(l, r).map(|w| results.push(w))
                }
            };
            if let Err(err) = step {
                self.drain_combine_error(tasks, results);
                return Err(err);
            }
        }
        Ok(results.pop().unwrap_or_else(Word::unit))
    }

    fn combine_base_case(&mut self, op: CombineOp, a: Word, b: Word) -> Option<Word> {
        if a.is_unit() {
            return Some(match op {
                CombineOp::Union => b,
                CombineOp::Intersect | CombineOp::Diff => {
                    self.release_live(b);
                    Word::unit()
                }
            });
        }
        if b.is_unit() {
            return Some(match op {
                CombineOp::Union | CombineOp::Diff => a,
                CombineOp::Intersect => {
                    self.release_live(a);
                    Word::unit()
                }
            });
        }
        if a == b {
            self.release_live(b);
            return Some(match op {
                CombineOp::Union | CombineOp::Intersect => a,
                CombineOp::Diff => {
                    self.release_live(a);
                    Word::unit()
                }
            });
        }
        None
    }

    fn step_combine_run(
        &mut self,
        op: CombineOp,
        a: Word,
        b: Word,
        tasks: &mut Vec<CombineTask>,
        results: &mut Vec<Word>,
    ) -> Result<(), RtError> {
        if let Some(base) = self.combine_base_case(op, a, b) {
            results.push(base);
            return Ok(());
        }
        let Some(b_ptr) = Self::opt_ptr(b) else {
            return Ok(());
        };
        let bb = *self.pmap_node_ref(b_ptr);
        let (al, opt_av, ar) = match self.avl_split(a, bb.key) {
            Ok(parts) => parts,
            Err(err) => {
                self.release_live(a);
                self.release_live(b);
                return Err(err);
            }
        };
        self.retain_live(bb.left);
        self.retain_live(bb.right);
        match op {
            CombineOp::Union => {
                if let Some(av) = opt_av {
                    self.release_live(av);
                }
                self.retain_live(bb.key);
                self.retain_live(bb.val);
                tasks.push(CombineTask::JoinWith {
                    key: bb.key,
                    val: bb.val,
                });
            }
            CombineOp::Intersect => {
                if let Some(av) = opt_av {
                    self.retain_live(bb.key);
                    tasks.push(CombineTask::JoinWith {
                        key: bb.key,
                        val: av,
                    });
                } else {
                    tasks.push(CombineTask::Join2);
                }
            }
            CombineOp::Diff => {
                if let Some(av) = opt_av {
                    self.release_live(av);
                }
                tasks.push(CombineTask::Join2);
            }
        }
        self.release_live(a);
        self.release_live(b);
        tasks.push(CombineTask::Run { a: ar, b: bb.right });
        tasks.push(CombineTask::Run { a: al, b: bb.left });
        Ok(())
    }

    fn drain_combine_error(&mut self, tasks: Vec<CombineTask>, results: Vec<Word>) {
        for w in results {
            self.release_live(w);
        }
        for task in tasks {
            match task {
                CombineTask::Run { a, b } => {
                    self.release_live(a);
                    self.release_live(b);
                }
                CombineTask::JoinWith { key, val } => {
                    self.release_live(key);
                    self.release_live(val);
                }
                CombineTask::Join2 => {}
            }
        }
    }
}
