//! Structural persistence operations (`push_back`, `push_front`, `concat`,
//! `filter`) for [`Seq`] with exact [`OrderTag`] propagation and budget safety.

use crate::pam_join::{join_owned, join2_owned};
use crate::pam_monoid::AugMonoid;
use crate::pam_node::release_opt;
use crate::pam_types::{PamBudget, PamOrder};
use crate::seq::Seq;
use crate::seq_order::{OrderTag, SeqError};

impl<V: Clone, M: AugMonoid<(), V>> Seq<V, M> {
    /// Appends `val` at the back of `self` in `O(log n)` time with Perceus
    /// `rc == 1` spine reuse. Non-empty sequences reset to [`OrderTag::Unordered`].
    pub fn push_back(self, val: V) -> Result<Self, SeqError> {
        self.push_back_budgeted(val, &mut None)
    }

    /// Budget-tracked [`Self::push_back`].
    pub fn push_back_budgeted(
        self,
        val: V,
        budget: &mut Option<&mut PamBudget>,
    ) -> Result<Self, SeqError> {
        let next_order = if self.is_empty() {
            self.order
        } else {
            OrderTag::Unordered
        };
        let (root, _) = self.into_raw();
        let out = join_owned(root, (), val, None, budget)?;
        Ok(Self::from_raw(Some(out), next_order))
    }

    /// Appends `val` at the back in `O(log n)`, preserving element order tags
    /// when the boundary `(self.last(), val)` agrees under `ord`.
    pub fn push_back_by_budgeted<O: PamOrder<V>>(
        self,
        val: V,
        ord: &O,
        budget: &mut Option<&mut PamBudget>,
    ) -> Result<Self, SeqError> {
        self.push_back_by_dyn(val, ord, budget)
    }

    fn push_back_by_dyn(
        self,
        val: V,
        ord: &dyn PamOrder<V>,
        budget: &mut Option<&mut PamBudget>,
    ) -> Result<Self, SeqError> {
        let next_order = match self.last() {
            None => self.order,
            Some(prev) => {
                if self.order.is_element_ordered() {
                    match ord.cmp_keys(prev, &val) {
                        Ok(cmp) => OrderTag::after_concat_boundary(self.order, self.order, cmp),
                        Err(err) => {
                            let (root, _) = self.into_raw();
                            release_opt(root, budget);
                            return Err(err.into());
                        }
                    }
                } else {
                    OrderTag::Unordered
                }
            }
        };
        let (root, _) = self.into_raw();
        let out = join_owned(root, (), val, None, budget)?;
        Ok(Self::from_raw(Some(out), next_order))
    }

    /// Prepends `val` at the front of `self` in `O(log n)` time with Perceus
    /// `rc == 1` spine reuse. Non-empty sequences reset to [`OrderTag::Unordered`].
    pub fn push_front(self, val: V) -> Result<Self, SeqError> {
        self.push_front_budgeted(val, &mut None)
    }

    /// Budget-tracked [`Self::push_front`].
    pub fn push_front_budgeted(
        self,
        val: V,
        budget: &mut Option<&mut PamBudget>,
    ) -> Result<Self, SeqError> {
        let next_order = if self.is_empty() {
            self.order
        } else {
            OrderTag::Unordered
        };
        let (root, _) = self.into_raw();
        let out = join_owned(None, (), val, root, budget)?;
        Ok(Self::from_raw(Some(out), next_order))
    }

    /// Prepends `val` at the front in `O(log n)`, preserving element order tags
    /// when the boundary `(val, self.first())` agrees under `ord`.
    pub fn push_front_by_budgeted<O: PamOrder<V>>(
        self,
        val: V,
        ord: &O,
        budget: &mut Option<&mut PamBudget>,
    ) -> Result<Self, SeqError> {
        self.push_front_by_dyn(val, ord, budget)
    }

    fn push_front_by_dyn(
        self,
        val: V,
        ord: &dyn PamOrder<V>,
        budget: &mut Option<&mut PamBudget>,
    ) -> Result<Self, SeqError> {
        let next_order = match self.first() {
            None => self.order,
            Some(first) => {
                if self.order.is_element_ordered() {
                    match ord.cmp_keys(&val, first) {
                        Ok(cmp) => OrderTag::after_concat_boundary(self.order, self.order, cmp),
                        Err(err) => {
                            let (root, _) = self.into_raw();
                            release_opt(root, budget);
                            return Err(err.into());
                        }
                    }
                } else {
                    OrderTag::Unordered
                }
            }
        };
        let (root, _) = self.into_raw();
        let out = join_owned(None, (), val, root, budget)?;
        Ok(Self::from_raw(Some(out), next_order))
    }

    /// Concatenates two sequences in `O(|log(n/m)| + 1)` time via `WB(3, 2)` join.
    pub fn concat(left: Self, right: Self) -> Result<Self, SeqError> {
        Self::concat_budgeted(left, right, &mut None)
    }

    /// Budget-tracked [`Self::concat`].
    pub fn concat_budgeted(
        left: Self,
        right: Self,
        budget: &mut Option<&mut PamBudget>,
    ) -> Result<Self, SeqError> {
        if left.is_empty() {
            return Ok(right);
        }
        if right.is_empty() {
            return Ok(left);
        }
        let (l_root, _) = left.into_raw();
        let (r_root, _) = right.into_raw();
        let merged = join2_owned(l_root, r_root, budget)?;
        Ok(Self::from_raw(merged, OrderTag::Unordered))
    }

    /// Concatenates two sequences in `O(log n)` while checking the single
    /// boundary pair `(left.last(), right.first())` under `ord` to preserve
    /// element order tags whenever valid.
    pub fn concat_checked_by_budgeted<O: PamOrder<V>>(
        left: Self,
        right: Self,
        ord: &O,
        budget: &mut Option<&mut PamBudget>,
    ) -> Result<Self, SeqError> {
        Self::concat_checked_by_dyn(left, right, ord, budget)
    }

    fn concat_checked_by_dyn(
        left: Self,
        right: Self,
        ord: &dyn PamOrder<V>,
        budget: &mut Option<&mut PamBudget>,
    ) -> Result<Self, SeqError> {
        if left.is_empty() {
            return Ok(right);
        }
        if right.is_empty() {
            return Ok(left);
        }
        let next_order = if left.order.is_element_ordered()
            && right.order.is_element_ordered()
            && let (Some(l), Some(r)) = (left.last(), right.first())
        {
            match ord.cmp_keys(l, r) {
                Ok(cmp) => OrderTag::after_concat_boundary(left.order, right.order, cmp),
                Err(err) => {
                    let (l_root, _) = left.into_raw();
                    let (r_root, _) = right.into_raw();
                    release_opt(l_root, budget);
                    release_opt(r_root, budget);
                    return Err(err.into());
                }
            }
        } else {
            OrderTag::Unordered
        };
        let (l_root, _) = left.into_raw();
        let (r_root, _) = right.into_raw();
        let merged = join2_owned(l_root, r_root, budget)?;
        Ok(Self::from_raw(merged, next_order))
    }

    /// Filters elements in `O(n)` time while preserving relative order, exact
    /// [`OrderTag`], and structural sharing for untouched subtrees.
    pub fn filter(&self, pred: impl FnMut(&V) -> bool) -> Result<Self, SeqError> {
        self.filter_budgeted(pred, &mut None)
    }

    /// Budget-tracked [`Self::filter`].
    pub fn filter_budgeted(
        &self,
        mut pred: impl FnMut(&V) -> bool,
        budget: &mut Option<&mut PamBudget>,
    ) -> Result<Self, SeqError> {
        self.filter_dyn(&mut pred, budget)
    }

    fn filter_dyn(
        &self,
        pred: &mut dyn FnMut(&V) -> bool,
        budget: &mut Option<&mut PamBudget>,
    ) -> Result<Self, SeqError> {
        let tree = self.tree.filter_budgeted(|_, v| pred(v), budget)?;
        Ok(Self {
            tree,
            order: self.order.after_filter(),
        })
    }
}
