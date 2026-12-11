//! Content-addressed [`FacetRegistry`] with registration-order-invariant
//! reduction ordering and canonical [`FacetSet`] attachment algebra
//! (`design/04-04 §2.2`–`§2.4`).

#![forbid(unsafe_code)]

use std::collections::{BTreeMap, BTreeSet};

use zed_hash::{FastHashMap, Hasher};

use super::{
    FacetArg, FacetDef, FacetError, FacetId, LangFactDef, ReductionDef, ReductionId,
    language_defined_facts, prelude_facet_defs,
};

const DOMAIN_FACET_SET: &str = "zed.facet.set.v1";

/// Provenance of a carried fact on a value or type (`design/04-04 §2.3.3`).
#[derive(Clone, Copy, Debug, PartialEq, Eq, PartialOrd, Ord, Hash)]
pub enum FacetOrigin {
    /// Explicitly written via `@name(...)` or `with name(...)`.
    Written,
    /// Derived by operator transfer rules from operands.
    Derived,
}

/// One attached fact entry inside a [`FacetSet`].
#[derive(Clone, Debug, PartialEq, Eq, Hash)]
pub struct FacetAttachment {
    /// Content-addressed facet identifier.
    pub facet_id: FacetId,
    /// Canonical compile-time argument value.
    pub arg: FacetArg,
    /// Written vs derived provenance.
    pub origin: FacetOrigin,
    /// Optional opaque source-site tag for duplicate diagnostics.
    pub site: Option<u32>,
}

/// Outcome of attaching a fact into a [`FacetSet`].
#[derive(Clone, Copy, Debug, PartialEq, Eq, Hash)]
pub enum AttachOutcome {
    /// Fact was newly added to the set.
    Added,
    /// Identical fact was already present and collapsed idempotently.
    IdempotentDuplicate,
}

/// Optional pairwise contradiction checker for `repeatable: true` facets (`design/04-04 §2.3.3`).
pub type RepeatablePairValidator<'a> = &'a dyn Fn(&FacetArg, &FacetArg) -> Result<(), String>;

/// Registry of all prelude/user [`FacetDef`]s, [`ReductionDef`]s (canonically
/// ordered by ascending [`ReductionId`] digest), and language-defined facts.
#[derive(Clone, Debug, Default)]
pub struct FacetRegistry {
    facets: Vec<FacetDef>,
    facets_by_id: FastHashMap<FacetId, usize>,
    facets_by_name: FastHashMap<String, FacetId>,
    reductions: Vec<ReductionDef>,
    reductions_by_id: FastHashMap<ReductionId, usize>,
    ordered_reductions: BTreeMap<ReductionId, usize>,
    reductions_by_target: FastHashMap<FacetId, BTreeSet<ReductionId>>,
    lang_facts: FastHashMap<&'static str, LangFactDef>,
}

impl FacetRegistry {
    /// Creates an empty registry containing only the language-defined fact table.
    #[must_use]
    pub fn empty() -> Self {
        let mut lang_facts = FastHashMap::default();
        for &lf in language_defined_facts() {
            lang_facts.insert(lf.name, lf);
        }
        Self {
            facets: Vec::new(),
            facets_by_id: FastHashMap::default(),
            facets_by_name: FastHashMap::default(),
            reductions: Vec::new(),
            reductions_by_id: FastHashMap::default(),
            ordered_reductions: BTreeMap::new(),
            reductions_by_target: FastHashMap::default(),
            lang_facts,
        }
    }

    /// Creates a registry pre-populated with all 25 prelude facets and all 35
    /// language-defined facts (`design/04-04 §2.4`, `design/05-09 §2`).
    #[must_use]
    pub fn with_prelude() -> Self {
        let mut reg = Self::empty();
        for def in prelude_facet_defs() {
            let _ = reg.register_facet(def);
        }
        reg
    }

    /// Registers a validated [`FacetDef`] idempotently by content address.
    ///
    /// Re-registering an identical definition (same [`FacetId`]) is a no-op;
    /// registering a different definition under an existing name is rejected.
    pub fn register_facet(&mut self, def: FacetDef) -> Result<FacetId, FacetError> {
        let id = def.id;
        if self.facets_by_id.contains_key(&id) {
            return Ok(id);
        }
        if let Some(&existing) = self.facets_by_name.get(&def.name) {
            return Err(FacetError::DuplicateFacetName {
                name: def.name,
                existing,
                incoming: id,
            });
        }
        let idx = self.facets.len();
        self.facets_by_name.insert(def.name.clone(), id);
        self.facets_by_id.insert(id, idx);
        self.facets.push(def);
        Ok(id)
    }

    /// Registers a [`ReductionDef`] after confirming `of` and `from` exist and
    /// match its table dimensions, indexing it in canonical ascending [`ReductionId`] order.
    pub fn register_reduction(&mut self, red: ReductionDef) -> Result<ReductionId, FacetError> {
        let id = red.id;
        if self.reductions_by_id.contains_key(&id) {
            return Ok(id);
        }
        let of_def = self
            .get_by_id(red.of)
            .ok_or(FacetError::UnknownFacet(red.of))?;
        let from_def = self
            .get_by_id(red.from)
            .ok_or(FacetError::UnknownFacet(red.from))?;
        if usize::from(red.of_len) != of_def.lattice.len()
            || usize::from(red.from_len) != from_def.lattice.len()
        {
            return Err(FacetError::ReductionDomainMismatch {
                name: red.name,
                detail: format!(
                    "table ({}x{}) does not match registered lattices ({}x{})",
                    red.of_len,
                    red.from_len,
                    of_def.lattice.len(),
                    from_def.lattice.len()
                ),
            });
        }
        let idx = self.reductions.len();
        self.reductions_by_id.insert(id, idx);
        self.ordered_reductions.insert(id, idx);
        self.reductions_by_target
            .entry(red.of)
            .or_default()
            .insert(id);
        self.reductions.push(red);
        Ok(id)
    }

    /// Returns the number of registered facets.
    #[must_use]
    pub const fn facet_count(&self) -> usize {
        self.facets.len()
    }

    /// Returns the number of registered reductions.
    #[must_use]
    pub const fn reduction_count(&self) -> usize {
        self.reductions.len()
    }

    /// `O(1)` zero-allocation lookup of a registered facet by [`FacetId`].
    #[must_use]
    pub fn get_by_id(&self, id: FacetId) -> Option<&FacetDef> {
        let &idx = self.facets_by_id.get(&id)?;
        self.facets.get(idx)
    }

    /// `O(1)` zero-allocation lookup of a registered facet by canonical name.
    #[must_use]
    pub fn get_by_name(&self, name: &str) -> Option<&FacetDef> {
        let &id = self.facets_by_name.get(name)?;
        self.get_by_id(id)
    }

    /// `O(1)` zero-allocation lookup of a [`FacetId`] by canonical name.
    #[must_use]
    pub fn id_by_name(&self, name: &str) -> Option<FacetId> {
        self.facets_by_name.get(name).copied()
    }

    /// `O(1)` zero-allocation lookup of a registered reduction by [`ReductionId`].
    #[must_use]
    pub fn reduction_by_id(&self, id: ReductionId) -> Option<&ReductionDef> {
        let &idx = self.reductions_by_id.get(&id)?;
        self.reductions.get(idx)
    }

    /// `O(1)` zero-allocation lookup of a language-defined fact by name (without `@`).
    #[must_use]
    pub fn lookup_lang_fact(&self, name: &str) -> Option<&LangFactDef> {
        self.lang_facts.get(name)
    }

    /// Iterates all registered reductions in canonical ascending [`ReductionId`]
    /// order (strictly invariant to registration/declaration order).
    pub fn ordered_reductions(&self) -> impl Iterator<Item = &ReductionDef> {
        self.ordered_reductions
            .values()
            .filter_map(|&idx| self.reductions.get(idx))
    }

    /// Returns the canonical ordered [`ReductionId`] sequence targeting `of`.
    #[must_use]
    pub fn ordered_reduction_ids_for(&self, of: FacetId) -> Vec<ReductionId> {
        self.reductions_by_target
            .get(&of)
            .map_or_else(Vec::new, |s| s.iter().copied().collect())
    }
}

#[derive(Clone, Debug, PartialEq, Eq)]
enum FacetSlot {
    Single(FacetAttachment),
    Multi(BTreeMap<FacetArg, FacetAttachment>),
}

/// Canonical set of facts attached to a value, type, function, port, or declaration.
#[derive(Clone, Debug, Default, PartialEq, Eq)]
pub struct FacetSet {
    slots: FastHashMap<FacetId, FacetSlot>,
}

impl FacetSet {
    /// Creates an empty [`FacetSet`].
    #[must_use]
    pub fn new() -> Self {
        Self::default()
    }

    /// Returns the number of distinct facets carried in this set.
    #[must_use]
    pub fn len(&self) -> usize {
        self.slots.len()
    }

    /// Returns `true` iff no facets are attached.
    #[must_use]
    pub fn is_empty(&self) -> bool {
        self.slots.is_empty()
    }

    /// Attaches `att`, enforcing idempotent identical-argument collapse,
    /// contradictory duplicate/derived rejection (`repeatable: false`), and
    /// unordered set + pair validation (`repeatable: true`) (`design/04-04 §2.3.3`).
    pub fn attach(
        &mut self,
        reg: &FacetRegistry,
        att: FacetAttachment,
        pair_validator: Option<RepeatablePairValidator<'_>>,
    ) -> Result<AttachOutcome, FacetError> {
        let def = reg
            .get_by_id(att.facet_id)
            .ok_or(FacetError::UnknownFacet(att.facet_id))?;
        if !def.repeatable {
            return self.attach_single(def, att);
        }
        self.attach_repeatable(def, att, pair_validator)
    }

    fn attach_single(
        &mut self,
        def: &FacetDef,
        att: FacetAttachment,
    ) -> Result<AttachOutcome, FacetError> {
        if let Some(FacetSlot::Single(existing)) = self.slots.get(&att.facet_id) {
            if existing.arg == att.arg {
                return Ok(AttachOutcome::IdempotentDuplicate);
            }
            return Err(FacetError::ContradictoryAttachment {
                facet_name: def.name.clone(),
                existing: existing.arg.clone(),
                incoming: att.arg,
                existing_derived: existing.origin == FacetOrigin::Derived,
                first_site: existing.site,
                second_site: att.site,
            });
        }
        self.slots.insert(att.facet_id, FacetSlot::Single(att));
        Ok(AttachOutcome::Added)
    }

    fn attach_repeatable(
        &mut self,
        def: &FacetDef,
        att: FacetAttachment,
        pair_validator: Option<RepeatablePairValidator<'_>>,
    ) -> Result<AttachOutcome, FacetError> {
        let entry = self
            .slots
            .entry(att.facet_id)
            .or_insert_with(|| FacetSlot::Multi(BTreeMap::new()));
        if let FacetSlot::Multi(map) = entry {
            if map.contains_key(&att.arg) {
                return Ok(AttachOutcome::IdempotentDuplicate);
            }
            if let Some(check) = pair_validator {
                for existing_arg in map.keys() {
                    if let Err(reason) = check(existing_arg, &att.arg) {
                        return Err(FacetError::ContradictoryRepeatablePair {
                            facet_name: def.name.clone(),
                            first: existing_arg.clone(),
                            second: att.arg,
                            reason,
                        });
                    }
                }
            }
            map.insert(att.arg.clone(), att);
        }
        Ok(AttachOutcome::Added)
    }

    /// Removes `facet_id(exact_arg)` via `without`, enforcing all three
    /// normative rules from `design/04-04 §2.3.5`.
    pub fn remove_without(
        &mut self,
        reg: &FacetRegistry,
        facet_id: FacetId,
        exact_arg: &FacetArg,
        on_type: bool,
    ) -> Result<(), FacetError> {
        let def = reg
            .get_by_id(facet_id)
            .ok_or(FacetError::UnknownFacet(facet_id))?;
        if on_type {
            return Err(FacetError::InvalidRemovalOnType {
                facet_name: def.name.clone(),
            });
        }
        if !def.removable {
            return Err(FacetError::NotRemovable {
                facet_name: def.name.clone(),
            });
        }
        match self.slots.get(&facet_id) {
            Some(FacetSlot::Single(existing)) if &existing.arg == exact_arg => {
                self.slots.remove(&facet_id);
                Ok(())
            }
            _ => Err(FacetError::MissingForRemoval {
                facet_name: def.name.clone(),
                expected: exact_arg.clone(),
            }),
        }
    }

    /// `O(1)` zero-allocation lookup of a non-repeatable facet attachment.
    #[must_use]
    pub fn get(&self, facet_id: FacetId) -> Option<&FacetAttachment> {
        match self.slots.get(&facet_id) {
            Some(FacetSlot::Single(att)) => Some(att),
            _ => None,
        }
    }

    /// Returns the ordered slice-like iterator of attachments for a repeatable facet.
    #[must_use]
    pub fn get_repeatable(&self, facet_id: FacetId) -> Option<Vec<&FacetAttachment>> {
        match self.slots.get(&facet_id) {
            Some(FacetSlot::Multi(map)) => Some(map.values().collect()),
            _ => None,
        }
    }

    /// `O(1)`/`O(log k)` check whether `facet_id` carries `exact_arg`.
    #[must_use]
    pub fn contains_exact(&self, facet_id: FacetId, exact_arg: &FacetArg) -> bool {
        match self.slots.get(&facet_id) {
            Some(FacetSlot::Single(att)) => &att.arg == exact_arg,
            Some(FacetSlot::Multi(map)) => map.contains_key(exact_arg),
            None => false,
        }
    }

    /// Computes a canonical order-independent BLAKE3 digest of all carried facts.
    #[must_use]
    pub fn canonical_digest(&self) -> zed_hash::Digest {
        let mut keys: Vec<FacetId> = self.slots.keys().copied().collect();
        keys.sort();
        let mut h = Hasher::with_domain(DOMAIN_FACET_SET);
        h.write_u64(keys.len() as u64);
        for id in keys {
            h.write_digest(id.digest());
            match self.slots.get(&id) {
                Some(FacetSlot::Single(att)) => {
                    h.write_tag(0);
                    att.arg.write_hash(&mut h);
                }
                Some(FacetSlot::Multi(map)) => {
                    h.write_tag(1);
                    h.write_u64(map.len() as u64);
                    for arg in map.keys() {
                        arg.write_hash(&mut h);
                    }
                }
                None => {}
            }
        }
        h.finish()
    }
}
