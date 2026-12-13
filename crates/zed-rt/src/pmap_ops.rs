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

type AvlSplitKv = (Word, Option<(Word, Word)>, Word);

impl RtHeap {
    fn record_split_step(
        dir: u8,
        cur: Word,
        last_dir: &mut u8,
        run_len: &mut usize,
        run_root: &mut Word,
    ) {
        if *last_dir == dir {
            *run_len += 1;
        } else {
            *last_dir = dir;
            *run_len = 1;
            *run_root = cur;
        }
    }

    /// Splits borrowed `root` around `pivot`, returning owned `(less, Option<(key, val)>, greater)`.
    ///
    /// Short-circuits intact unchanged subtrees on missed lookups without rebuilding
    /// their trailing monotonic spine.
    pub(crate) fn avl_split_kv(&mut self, root: Word, pivot: Word) -> Result<AvlSplitKv, RtError> {
        let empty = SplitFrame {
            key: Word::unit(),
            val: Word::unit(),
            sibling: Word::unit(),
        };
        let (mut left_frames, mut right_frames) = ([empty; MAX_AVL_DEPTH], [empty; MAX_AVL_DEPTH]);
        let (mut left_len, mut right_len) = (0usize, 0usize);
        let (mut cur, mut found) = (root, None);
        let (mut last_dir, mut run_len, mut run_root) = (0u8, 0usize, Word::unit());
        let (mut l_acc, mut r_acc) = loop {
            let Some(ptr) = Self::opt_ptr(cur) else {
                break (Word::unit(), Word::unit());
            };
            let b = self.pmap_node_ref(ptr);
            let ord = if let (Some(kx), Some(ky)) = (pivot.as_int(), b.key.as_int()) {
                kx.cmp(&ky)
            } else {
                self.cmp_words_inner(pivot, b.key)?
            };
            match ord {
                Ordering::Equal => {
                    let (key, val, left, right) = (b.key, b.val, b.left, b.right);
                    self.retain_live(key);
                    self.retain_live(val);
                    self.retain_live(left);
                    self.retain_live(right);
                    found = Some((key, val));
                    break (left, right);
                }
                Ordering::Less => {
                    Self::record_split_step(2, cur, &mut last_dir, &mut run_len, &mut run_root);
                    right_frames[right_len] = SplitFrame {
                        key: b.key,
                        val: b.val,
                        sibling: b.right,
                    };
                    right_len += 1;
                    cur = b.left;
                }
                Ordering::Greater => {
                    Self::record_split_step(1, cur, &mut last_dir, &mut run_len, &mut run_root);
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
        if found.is_none()
            && let Some(whole) = self.trim_missed_avl_split(
                root,
                &mut left_len,
                &mut right_len,
                last_dir,
                run_len,
                run_root,
                &mut l_acc,
                &mut r_acc,
            )
        {
            return Ok(whole);
        }
        self.finish_avl_split(
            &left_frames[..left_len],
            &right_frames[..right_len],
            l_acc,
            found,
            r_acc,
        )
    }

    #[expect(
        clippy::too_many_arguments,
        reason = "short-circuit helper trims missed AVL split frames and seeds unchanged subtree"
    )]
    fn trim_missed_avl_split(
        &mut self,
        root: Word,
        left_len: &mut usize,
        right_len: &mut usize,
        last_dir: u8,
        run_len: usize,
        run_root: Word,
        l_acc: &mut Word,
        r_acc: &mut Word,
    ) -> Option<AvlSplitKv> {
        if *left_len == 0 || *right_len == 0 {
            self.retain_live(root);
            return Some(if *left_len == 0 {
                (Word::unit(), None, root)
            } else {
                (root, None, Word::unit())
            });
        }
        if last_dir == 1 {
            *left_len -= run_len;
            *l_acc = run_root;
            self.retain_live(*l_acc);
        } else {
            *right_len -= run_len;
            *r_acc = run_root;
            self.retain_live(*r_acc);
        }
        None
    }

    fn finish_avl_split(
        &mut self,
        left_frames: &[SplitFrame],
        right_frames: &[SplitFrame],
        l_acc: Word,
        found: Option<(Word, Word)>,
        r_acc: Word,
    ) -> Result<AvlSplitKv, RtError> {
        let l_acc = match self.rejoin_split_side(left_frames, l_acc, true) {
            Ok(w) => w,
            Err(err) => {
                self.release_live(r_acc);
                if let Some((k, v)) = found {
                    self.release_live(k);
                    self.release_live(v);
                }
                return Err(err);
            }
        };
        let r_acc = match self.rejoin_split_side(right_frames, r_acc, false) {
            Ok(w) => w,
            Err(err) => {
                self.release_live(l_acc);
                if let Some((k, v)) = found {
                    self.release_live(k);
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
    pub(crate) fn pmap_union_inner(&mut self, a: Word, b: Word) -> Result<Word, RtError> {
        self.tree_wrapper_combine(ObjTag::PMap, CombineOp::Union, a, b)
    }

    /// Computes canonical intersection of two maps (`a`'s value kept) in `O(m log(n/m + 1))`.
    pub(crate) fn pmap_intersect_inner(&mut self, a: Word, b: Word) -> Result<Word, RtError> {
        self.tree_wrapper_combine(ObjTag::PMap, CombineOp::Intersect, a, b)
    }

    /// Computes canonical difference `a \ b` of two maps in `O(m log(n/m + 1))`.
    pub(crate) fn pmap_diff_inner(&mut self, a: Word, b: Word) -> Result<Word, RtError> {
        self.tree_wrapper_combine(ObjTag::PMap, CombineOp::Diff, a, b)
    }

    pub(crate) fn tree_wrapper_combine(
        &mut self,
        tag: ObjTag,
        op: CombineOp,
        a: Word,
        b: Word,
    ) -> Result<Word, RtError> {
        let (a_mat, a_owned) = if tag == ObjTag::PMap && self.is_flat_map_word(a) {
            (self.flat_map_to_pmap_inner(a)?, true)
        } else {
            (a, false)
        };
        let (b_mat, b_owned) = if tag == ObjTag::PMap && self.is_flat_map_word(b) {
            match self.flat_map_to_pmap_inner(b) {
                Ok(w) => (w, true),
                Err(err) => {
                    if a_owned {
                        self.release_live(a_mat);
                    }
                    return Err(err);
                }
            }
        } else {
            (b, false)
        };
        let res = (|| {
            let (_, ra) = self.tree_wrapper_root(a_mat, tag)?;
            let (_, rb) = self.tree_wrapper_root(b_mat, tag)?;
            let out_root = self.avl_combine_roots(op, ra, rb)?;
            self.alloc_tree_wrapper(tag, out_root)
        })();
        if a_owned {
            self.release_live(a_mat);
        }
        if b_owned {
            self.release_live(b_mat);
        }
        res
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
        let (size_a, _) = self.pmap_node_meta(a);
        let (size_b, _) = self.pmap_node_meta(b);
        if size_a >= size_b {
            self.step_combine_split_a(op, a, b, tasks)
        } else {
            self.step_combine_split_b(op, a, b, tasks)
        }
    }

    fn step_combine_split_a(
        &mut self,
        op: CombineOp,
        a: Word,
        b: Word,
        tasks: &mut Vec<CombineTask>,
    ) -> Result<(), RtError> {
        let Some(b_ptr) = Self::opt_ptr(b) else {
            return Ok(());
        };
        let bb = *self.pmap_node_ref(b_ptr);
        let (al, opt_a_kv, ar) = match self.avl_split_kv(a, bb.key) {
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
                if let Some((ak, av)) = opt_a_kv {
                    self.release_live(ak);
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
                if let Some((ak, av)) = opt_a_kv {
                    tasks.push(CombineTask::JoinWith { key: ak, val: av });
                } else {
                    tasks.push(CombineTask::Join2);
                }
            }
            CombineOp::Diff => {
                if let Some((ak, av)) = opt_a_kv {
                    self.release_live(ak);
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

    fn step_combine_split_b(
        &mut self,
        op: CombineOp,
        a: Word,
        b: Word,
        tasks: &mut Vec<CombineTask>,
    ) -> Result<(), RtError> {
        let Some(a_ptr) = Self::opt_ptr(a) else {
            return Ok(());
        };
        let ba = *self.pmap_node_ref(a_ptr);
        let (bl, opt_b_kv, br) = match self.avl_split_kv(b, ba.key) {
            Ok(parts) => parts,
            Err(err) => {
                self.release_live(a);
                self.release_live(b);
                return Err(err);
            }
        };
        self.retain_live(ba.left);
        self.retain_live(ba.right);
        match op {
            CombineOp::Union => {
                if let Some((bk, bv)) = opt_b_kv {
                    tasks.push(CombineTask::JoinWith { key: bk, val: bv });
                } else {
                    self.retain_live(ba.key);
                    self.retain_live(ba.val);
                    tasks.push(CombineTask::JoinWith {
                        key: ba.key,
                        val: ba.val,
                    });
                }
            }
            CombineOp::Intersect => {
                if let Some((bk, bv)) = opt_b_kv {
                    self.release_live(bk);
                    self.release_live(bv);
                    self.retain_live(ba.key);
                    self.retain_live(ba.val);
                    tasks.push(CombineTask::JoinWith {
                        key: ba.key,
                        val: ba.val,
                    });
                } else {
                    tasks.push(CombineTask::Join2);
                }
            }
            CombineOp::Diff => {
                if let Some((bk, bv)) = opt_b_kv {
                    self.release_live(bk);
                    self.release_live(bv);
                    tasks.push(CombineTask::Join2);
                } else {
                    self.retain_live(ba.key);
                    self.retain_live(ba.val);
                    tasks.push(CombineTask::JoinWith {
                        key: ba.key,
                        val: ba.val,
                    });
                }
            }
        }
        self.release_live(a);
        self.release_live(b);
        tasks.push(CombineTask::Run { a: ba.right, b: br });
        tasks.push(CombineTask::Run { a: ba.left, b: bl });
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
