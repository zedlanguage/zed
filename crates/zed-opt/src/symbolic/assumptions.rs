//! Positional binder domain and failure-safety assumptions (`§9.1` Rules 2 & 4).

#![forbid(unsafe_code)]

use zed_intern::SymId as InternSymId;
use zed_num::Int;
use zed_zir::DomainSummary;

use super::SymCarrier;

/// Static domain and failure metadata for one positional binder (`§9.1` Rules 2 & 4).
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct BinderSpec {
    /// Carrier type of this positional parameter.
    pub carrier: SymCarrier,
    /// Optional integer domain refinement (e.g. `int[1..]`, congruences, finite sets).
    pub domain: Option<DomainSummary>,
    /// `true` when evaluating this binder/operand may yield a failure atom
    /// (forbids operand reordering / dropping in Boolean rewrites, `§9.2`).
    pub may_fail: bool,
    /// Optional debug name hint (strictly ignored by alpha-invariant hashing).
    pub name_hint: Option<InternSymId>,
}

impl BinderSpec {
    /// Constructs a pure binder specification with no extra domain refinement.
    #[must_use]
    pub const fn new(carrier: SymCarrier) -> Self {
        Self {
            carrier,
            domain: None,
            may_fail: false,
            name_hint: None,
        }
    }

    /// Attaches a [`DomainSummary`] assumption to this binder.
    #[must_use]
    pub fn with_domain(mut self, domain: DomainSummary) -> Self {
        self.domain = Some(domain);
        self
    }

    /// Marks whether this binder may carry a failure atom.
    #[must_use]
    pub const fn with_may_fail(mut self, may_fail: bool) -> Self {
        self.may_fail = may_fail;
        self
    }

    /// Attaches an optional debug name hint (ignored by hashing).
    #[must_use]
    pub const fn with_name_hint(mut self, name_hint: InternSymId) -> Self {
        self.name_hint = Some(name_hint);
        self
    }
}

/// Positional binder assumptions indexed by `var_idx: u32` (`§9.1` Rule 2).
#[derive(Clone, Debug, Default, PartialEq, Eq)]
pub struct BinderAssumptions {
    binders: Vec<BinderSpec>,
}

impl BinderAssumptions {
    /// Creates an empty assumption table.
    #[must_use]
    pub const fn new() -> Self {
        Self {
            binders: Vec::new(),
        }
    }

    /// Creates an assumption table from positional binder specs.
    #[must_use]
    pub const fn from_specs(binders: Vec<BinderSpec>) -> Self {
        Self { binders }
    }

    /// Appends one positional binder spec and returns its zero-based index.
    pub fn push(&mut self, spec: BinderSpec) -> u32 {
        let idx = u32::try_from(self.binders.len()).unwrap_or(u32::MAX);
        self.binders.push(spec);
        idx
    }

    /// Borrows all positional binder specs.
    #[must_use]
    pub fn specs(&self) -> &[BinderSpec] {
        &self.binders
    }

    /// Looks up the binder spec at positional index `var_idx`.
    #[must_use]
    pub fn get(&self, var_idx: u32) -> Option<&BinderSpec> {
        self.binders.get(var_idx as usize)
    }

    pub(super) fn get_mut(&mut self, index: u32) -> Option<&mut BinderSpec> {
        self.binders.get_mut(index as usize)
    }

    /// Returns `true` iff the binder's attached [`DomainSummary`] statically
    /// excludes `0` (via interval, congruence, or non-empty finite set).
    #[must_use]
    pub fn is_nonzero(&self, var_idx: u32) -> bool {
        let Some(spec) = self.get(var_idx) else {
            return false;
        };
        spec.domain.as_ref().is_some_and(domain_excludes_zero)
    }

    /// Returns `true` iff the binder's attached [`DomainSummary`] statically
    /// proves `x >= 0` (via interval lower bound or non-empty finite set).
    #[must_use]
    pub fn is_nonneg(&self, var_idx: u32) -> bool {
        let Some(spec) = self.get(var_idx) else {
            return false;
        };
        spec.domain.as_ref().is_some_and(domain_proves_nonneg)
    }

    /// Returns `true` iff the binder's attached [`DomainSummary`] statically
    /// proves `x > 0` (required for Zed Euclidean `rem_positive` `mod`).
    #[must_use]
    pub fn is_positive(&self, var_idx: u32) -> bool {
        let Some(spec) = self.get(var_idx) else {
            return false;
        };
        spec.domain.as_ref().is_some_and(domain_proves_positive)
    }

    /// Returns `true` iff the binder may yield a failure atom (`§9.2`).
    #[must_use]
    pub fn may_fail(&self, var_idx: u32) -> bool {
        self.get(var_idx).is_some_and(|s| s.may_fail)
    }
}

/// Checks whether a [`DomainSummary`] statically proves `x != 0`.
#[must_use]
pub fn domain_excludes_zero(dom: &DomainSummary) -> bool {
    if dom.is_bottom {
        return false;
    }
    let zero = Int::zero();
    if let Some(iv) = &dom.interval
        && !iv.is_inverted()
    {
        if iv.lo.as_ref().is_some_and(|lo| *lo > zero) {
            return true;
        }
        if iv.hi.as_ref().is_some_and(|hi| *hi < zero) {
            return true;
        }
    }
    if let Some(cong) = &dom.congruence
        && cong.is_valid()
        && !cong.rem.is_zero()
    {
        return true;
    }
    if let Some(set) = &dom.finite_set
        && !set.is_empty()
        && set.iter().all(|v| !v.is_zero())
    {
        return true;
    }
    false
}

/// Checks whether a [`DomainSummary`] statically proves `x >= 0`.
#[must_use]
pub fn domain_proves_nonneg(dom: &DomainSummary) -> bool {
    domain_all_satisfy(dom, |v| !v.is_negative())
}

/// Checks whether a [`DomainSummary`] statically proves `x > 0`.
#[must_use]
pub fn domain_proves_positive(dom: &DomainSummary) -> bool {
    domain_all_satisfy(dom, Int::is_positive)
}

fn domain_all_satisfy(dom: &DomainSummary, pred: fn(&Int) -> bool) -> bool {
    if dom.is_bottom {
        return false;
    }
    if let Some(iv) = &dom.interval
        && !iv.is_inverted()
        && iv.lo.as_ref().is_some_and(pred)
    {
        return true;
    }
    if let Some(set) = &dom.finite_set
        && !set.is_empty()
        && set.iter().all(pred)
    {
        return true;
    }
    false
}
