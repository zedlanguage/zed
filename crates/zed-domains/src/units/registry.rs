//! Top-level [`UnitRegistry`] registration, whole-name `FastHashMap` lookup,
//! diamond/conflict import coherence, and `O(t log t)` lookalike collision audit (`§4.3`–`§4.6`).

use zed_hash::{FastHashMap, FastHashSet};
use zed_intern::{Interner, SymId};

pub use crate::units::def::{
    ResolvedUnitDef, UnitDeclKind, UnitDef, UnitDefTarget, UnitSpelling, UnitSpellingTarget,
};
use crate::units::parse::{fold_unit_lookalikes, is_valid_unit_name};
use crate::units::prefix::collect_prefix_spellings;
pub use crate::units::prefix::{PrefixDef, SI_IEC_PREFIXES, lookup_prefix};
use crate::units::{Unit, UnitAxisId, UnitDeclId, UnitError, UnitOpContext};

/// Top-level unit declaration registry and whole-name spelling table (`§4.3`–`§4.6`).
#[derive(Clone, Debug, Default)]
pub struct UnitRegistry {
    pub(crate) decls: Vec<UnitDef>,
    pub(crate) decl_by_name: FastHashMap<String, UnitDeclId>,
    pub(crate) spellings: FastHashMap<String, UnitSpellingTarget>,
    pub(crate) spelling_exprs: Vec<UnitSpelling>,
    pub(crate) spelling_by_name: FastHashMap<String, usize>,
    pub(crate) axes: Vec<UnitDeclId>,
    pub(crate) axis_of_decl: Vec<Option<UnitAxisId>>,
    pub(crate) resolved_decls: Vec<Option<ResolvedUnitDef>>,
    pub(crate) resolved_spellings: Vec<Option<Unit>>,
    pub(crate) rad_axis: Option<UnitAxisId>,
    pub(crate) ratio_kind: Option<SymId>,
    pub(crate) expanded: bool,
}

impl UnitRegistry {
    /// Creates an empty [`UnitRegistry`].
    #[must_use]
    pub fn new() -> Self {
        Self::default()
    }

    /// Registers a `UnitDef` atomically (enforcing all `§4.3` laws, import coherence,
    /// collision-freedom across base and prefixed spellings, and generating all
    /// declared prefixed spellings per `§4.4`).
    pub fn register_def(&mut self, def: UnitDef) -> Result<UnitDeclId, UnitError> {
        def.validate_laws()?;
        if let Some(&existing_id) = self.decl_by_name.get(&def.name) {
            if self.decls[existing_id.0 as usize] == def {
                return Ok(existing_id);
            }
            return Err(UnitError::ConflictingDeclaration { name: def.name });
        }
        self.preflight_def_collisions(&def)?;
        let base_id = self.insert_decl_record(def.clone());
        self.register_base_spellings(base_id, &def);
        self.register_prefixed_defs(&def);
        self.expanded = false;
        Ok(base_id)
    }

    /// Registers a `UnitSpelling` (`§4.3`), supporting identical diamond imports
    /// and rejecting conflicting spellings.
    pub fn register_spelling(&mut self, sp: UnitSpelling) -> Result<usize, UnitError> {
        if !is_valid_unit_name(&sp.spelling) {
            return Err(UnitError::InvalidUnitName {
                decl: sp.spelling.clone(),
                name: sp.spelling,
            });
        }
        if let Some(&existing_idx) = self.spelling_by_name.get(&sp.spelling) {
            if self.spelling_exprs[existing_idx] == sp {
                return Ok(existing_idx);
            }
            return Err(UnitError::ConflictingDeclaration { name: sp.spelling });
        }
        if let Some(&existing) = self.spellings.get(&sp.spelling) {
            return Err(UnitError::SpellingCollision {
                spelling: sp.spelling.clone(),
                first: self.target_label(existing),
                second: sp.spelling,
            });
        }
        let idx = self.spelling_exprs.len();
        self.spellings
            .insert(sp.spelling.clone(), UnitSpellingTarget::SpellingExpr(idx));
        self.spelling_exprs.push(sp.clone());
        self.spelling_by_name.insert(sp.spelling, idx);
        self.resolved_spellings.push(None);
        self.expanded = false;
        Ok(idx)
    }

    /// Whole-name `O(name.len())` hash-table lookup with ZERO heap allocations (`§4.4`).
    #[must_use]
    pub fn lookup_name(&self, name: &str) -> Option<UnitSpellingTarget> {
        self.spellings.get(name).copied()
    }

    /// Total number of registered whole-name spellings in the lookup table.
    #[must_use]
    pub fn spelling_count(&self) -> usize {
        self.spellings.len()
    }

    /// Total number of declared `UnitDef` entries (including generated prefixed defs).
    #[must_use]
    pub fn decl_count(&self) -> usize {
        self.decls.len()
    }

    /// Total number of coordinate axes (`Base`, `Scaled`, and `Point`).
    #[must_use]
    pub fn axis_count(&self) -> usize {
        self.axes.len()
    }

    /// Returns the declaration metadata for `id`.
    #[must_use]
    pub fn decl(&self, id: UnitDeclId) -> Option<&UnitDef> {
        self.decls.get(id.0 as usize)
    }

    /// Returns the canonical primary symbol name for coordinate `axis`.
    #[must_use]
    pub fn axis_name(&self, axis: UnitAxisId) -> Option<&str> {
        let decl_id = *self.axes.get(axis.0 as usize)?;
        self.decls.get(decl_id.0 as usize).map(|d| d.name.as_str())
    }

    /// Returns the coordinate axis assigned to `decl_id`, if any (`None` for aliases).
    #[must_use]
    pub fn axis_of(&self, decl_id: UnitDeclId) -> Option<UnitAxisId> {
        self.axis_of_decl.get(decl_id.0 as usize).copied().flatten()
    }

    /// Returns the resolved declaration record for `decl_id` after expansion.
    #[must_use]
    pub fn resolved_decl(&self, decl_id: UnitDeclId) -> Option<&ResolvedUnitDef> {
        self.resolved_decls
            .get(decl_id.0 as usize)
            .and_then(Option::as_ref)
    }

    /// Returns the resolved declaration record owning coordinate `axis`.
    #[must_use]
    pub fn resolved_by_axis(&self, axis: UnitAxisId) -> Option<&ResolvedUnitDef> {
        let decl_id = *self.axes.get(axis.0 as usize)?;
        self.resolved_decl(decl_id)
    }

    /// Returns the [`UnitOpContext`] (`rad` axis & `#ratio` kind) for operator transfer rules.
    #[must_use]
    pub const fn op_context(&self) -> UnitOpContext {
        UnitOpContext {
            rad_axis: self.rad_axis,
            ratio_kind: self.ratio_kind,
        }
    }

    /// Verifies in `O(t log t)` time that no two spellings folding to the same
    /// Unicode lookalike string resolve to distinct semantic units (`§4.4` rule 3).
    pub fn verify_lookalike_collision_free(
        &mut self,
        interner: &mut Interner,
    ) -> Result<(), UnitError> {
        self.ensure_expanded(interner)?;
        let mut rows: Vec<(String, String, Unit)> = Vec::with_capacity(self.spellings.len());
        for (sp, &target) in &self.spellings {
            if let Some(unit) = self.target_unit(target) {
                rows.push((fold_unit_lookalikes(sp), sp.clone(), unit.clone()));
            }
        }
        rows.sort_by(|a, b| a.0.cmp(&b.0).then_with(|| a.1.cmp(&b.1)));
        for pair in rows.windows(2) {
            if pair[0].0 == pair[1].0 && pair[0].2 != pair[1].2 {
                return Err(UnitError::SpellingCollision {
                    spelling: pair[0].0.clone(),
                    first: pair[0].1.clone(),
                    second: pair[1].1.clone(),
                });
            }
        }
        Ok(())
    }

    fn insert_decl_record(&mut self, def: UnitDef) -> UnitDeclId {
        let id = UnitDeclId(self.decls.len() as u32);
        let axis = match def.classify() {
            UnitDeclKind::Base | UnitDeclKind::Scaled | UnitDeclKind::Point => {
                let ax = UnitAxisId(self.axes.len() as u32);
                self.axes.push(id);
                if def.name == "rad" && def.classify() == UnitDeclKind::Base {
                    self.rad_axis = Some(ax);
                }
                Some(ax)
            }
            UnitDeclKind::Alias => None,
        };
        self.decl_by_name.insert(def.name.clone(), id);
        self.decls.push(def);
        self.axis_of_decl.push(axis);
        self.resolved_decls.push(None);
        id
    }

    fn preflight_def_collisions(&self, def: &UnitDef) -> Result<(), UnitError> {
        let mut local: FastHashMap<String, String> = FastHashMap::default();
        let base_syms = def.base_symbols();
        for s in base_syms.iter().chain(def.words.iter()) {
            self.check_preflight_spelling(&mut local, s, &def.name)?;
        }
        let mut seen_prefixes: FastHashSet<&'static str> = FastHashSet::default();
        for p_sym in &def.prefixes {
            if let Some(pdef) = lookup_prefix(p_sym) {
                let pref_name = format!("{}{}", pdef.symbol, def.name);
                if !seen_prefixes.insert(pdef.symbol) {
                    return Err(UnitError::ConflictingDeclaration { name: pref_name });
                }
                for sp in collect_prefix_spellings(pdef, &base_syms, &def.words) {
                    self.check_preflight_spelling(&mut local, &sp, &pref_name)?;
                }
            }
        }
        Ok(())
    }

    fn check_preflight_spelling(
        &self,
        local: &mut FastHashMap<String, String>,
        spelling: &str,
        owner: &str,
    ) -> Result<(), UnitError> {
        if let Some(&existing) = self.spellings.get(spelling) {
            return Err(UnitError::SpellingCollision {
                spelling: spelling.to_owned(),
                first: self.target_label(existing),
                second: owner.to_owned(),
            });
        }
        if let Some(prev_owner) = local.get(spelling)
            && prev_owner != owner
        {
            return Err(UnitError::SpellingCollision {
                spelling: spelling.to_owned(),
                first: prev_owner.clone(),
                second: owner.to_owned(),
            });
        }
        local.insert(spelling.to_owned(), owner.to_owned());
        Ok(())
    }

    fn register_base_spellings(&mut self, id: UnitDeclId, def: &UnitDef) {
        let target = UnitSpellingTarget::Decl(id);
        for s in def.base_symbols() {
            self.spellings.insert(s, target);
        }
        for w in &def.words {
            self.spellings.insert(w.clone(), target);
        }
    }

    fn register_prefixed_defs(&mut self, def: &UnitDef) {
        let base_syms = def.base_symbols();
        for p_sym in &def.prefixes {
            if let Some(pdef) = lookup_prefix(p_sym) {
                let pref_name = format!("{}{}", pdef.symbol, def.name);
                let mut p_unit = UnitDef::derived(pref_name, def.name.clone());
                p_unit.factor = pdef.factor();
                let pid = self.insert_decl_record(p_unit);
                let target = UnitSpellingTarget::Decl(pid);
                for sp in collect_prefix_spellings(pdef, &base_syms, &def.words) {
                    self.spellings.insert(sp, target);
                }
            }
        }
    }

    pub(crate) fn target_label(&self, target: UnitSpellingTarget) -> String {
        match target {
            UnitSpellingTarget::Decl(id) => self
                .decls
                .get(id.0 as usize)
                .map_or_else(String::new, |d| d.name.clone()),
            UnitSpellingTarget::SpellingExpr(idx) => self
                .spelling_exprs
                .get(idx)
                .map_or_else(String::new, |s| s.spelling.clone()),
        }
    }

    pub(crate) fn target_unit(&self, target: UnitSpellingTarget) -> Option<&Unit> {
        match target {
            UnitSpellingTarget::Decl(id) => self.resolved_decl(id).map(|r| &r.unit),
            UnitSpellingTarget::SpellingExpr(idx) => {
                self.resolved_spellings.get(idx).and_then(Option::as_ref)
            }
        }
    }
}
