//! Iterative `O(|decls| + |spellings|)` memoized DFS alias expansion, cycle
//! reporting, and `UnitText` resolution (`§4.2`–`§4.6`, `§4.8`).

use zed_intern::Interner;
use zed_num::Rat;

use crate::units::parse::{ParsedUnitFactor, ParsedUnitLinear, ParsedUnitText, parse_unit_text};
use crate::units::registry::{
    ResolvedUnitDef, UnitDeclKind, UnitDefTarget, UnitRegistry, UnitSpellingTarget,
};
pub use crate::units::repairs::BaseExpansion;
use crate::units::repairs::suggest_undeclared_repairs;
use crate::units::{Unit, UnitAxisId, UnitDeclId, UnitError, UnitForm, UnitVec};

/// Resolution result for a `UnitText` string containing both the canonical [`Unit`]
/// and its full `#base`-expanded [`BaseExpansion`].
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct UnitResolveResult {
    /// Canonical resolved unit (aliases expanded, scaled coordinates & kinds preserved).
    pub unit: Unit,
    /// Full `#base`-expanded vector and exact scale factor.
    pub base_expansion: BaseExpansion,
}

#[derive(Clone, Copy, PartialEq, Eq)]
enum VisitState {
    Unvisited,
    Visiting,
    Done,
}

#[derive(Clone, Copy, PartialEq, Eq)]
enum NodeKey {
    Decl(UnitDeclId),
    Spelling(usize),
}

enum DfsStep {
    Enter(NodeKey),
    Finish(NodeKey, ParsedUnitText),
}

impl UnitRegistry {
    /// Runs iterative `O(|decls| + |spellings|)` memoized DFS alias expansion across
    /// all registered declarations and `UnitSpelling` entries, rejecting cycles with
    /// the full cycle chain (`§4.3`).
    pub fn ensure_expanded(&mut self, interner: &mut Interner) -> Result<(), UnitError> {
        if self.expanded {
            return Ok(());
        }
        self.ratio_kind = Some(interner.intern("ratio"));
        let n_decls = self.decls.len();
        let n_spellings = self.spelling_exprs.len();
        let mut decl_state = vec![VisitState::Unvisited; n_decls];
        let mut spell_state = vec![VisitState::Unvisited; n_spellings];
        for i in 0..n_decls {
            if decl_state[i] == VisitState::Unvisited {
                self.dfs_expand_from(
                    NodeKey::Decl(UnitDeclId(i as u32)),
                    &mut decl_state,
                    &mut spell_state,
                    interner,
                )?;
            }
        }
        for i in 0..n_spellings {
            if spell_state[i] == VisitState::Unvisited {
                self.dfs_expand_from(
                    NodeKey::Spelling(i),
                    &mut decl_state,
                    &mut spell_state,
                    interner,
                )?;
            }
        }
        self.expanded = true;
        Ok(())
    }

    /// Parses and resolves a `UnitText` string into its canonical [`Unit`] (`§4.1`–`§4.6`).
    pub fn resolve_text(&mut self, text: &str, interner: &mut Interner) -> Result<Unit, UnitError> {
        self.ensure_expanded(interner)?;
        let parsed = parse_unit_text(text)?;
        self.eval_parsed_text(&parsed, interner).map(|r| r.unit)
    }

    /// Parses and resolves a `UnitText` string into BOTH its canonical [`Unit`] and
    /// its full [`BaseExpansion`].
    pub fn resolve_text_full(
        &mut self,
        text: &str,
        interner: &mut Interner,
    ) -> Result<UnitResolveResult, UnitError> {
        self.ensure_expanded(interner)?;
        let parsed = parse_unit_text(text)?;
        self.eval_parsed_text(&parsed, interner)
    }

    /// Expands an already-resolved [`UnitVec`] (which may contain scaled axes such as
    /// `km`, `h`, `kB`, `°`) into its full `#base`-only [`BaseExpansion`].
    #[must_use]
    pub fn expand_vec_to_base(&self, vec: &UnitVec) -> BaseExpansion {
        let mut acc = BaseExpansion::one();
        for (axis, exp) in vec.entries() {
            if let Some(res) = self.resolved_by_axis(*axis) {
                acc = acc.mul_pow(&res.base_expansion, exp);
            } else {
                acc = acc.mul_pow(&BaseExpansion::from_base_axis(*axis), exp);
            }
        }
        acc
    }

    fn dfs_expand_from(
        &mut self,
        start: NodeKey,
        decl_state: &mut [VisitState],
        spell_state: &mut [VisitState],
        interner: &mut Interner,
    ) -> Result<(), UnitError> {
        let mut active_path: Vec<NodeKey> = Vec::new();
        let mut stack = vec![DfsStep::Enter(start)];
        while let Some(step) = stack.pop() {
            match step {
                DfsStep::Enter(key) => {
                    if get_state(key, decl_state, spell_state) == VisitState::Done {
                        continue;
                    }
                    let expr_str = match key {
                        NodeKey::Decl(id) => match &self.decls[id.0 as usize].unit {
                            UnitDefTarget::Base => {
                                self.resolve_base_decl(id);
                                set_state(key, VisitState::Done, decl_state, spell_state);
                                continue;
                            }
                            UnitDefTarget::Expr(s) => s.clone(),
                        },
                        NodeKey::Spelling(idx) => self.spelling_exprs[idx].means.clone(),
                    };
                    let parsed = parse_unit_text(&expr_str)?;
                    set_state(key, VisitState::Visiting, decl_state, spell_state);
                    active_path.push(key);
                    let deps = self.collect_parsed_deps(&parsed)?;
                    stack.push(DfsStep::Finish(key, parsed));
                    for dep in deps.into_iter().rev() {
                        match get_state(dep, decl_state, spell_state) {
                            VisitState::Visiting => {
                                return Err(self.build_cycle_error(&active_path, dep));
                            }
                            VisitState::Unvisited => stack.push(DfsStep::Enter(dep)),
                            VisitState::Done => {}
                        }
                    }
                }
                DfsStep::Finish(key, parsed) => {
                    let evaluated = self.eval_parsed_text(&parsed, interner)?;
                    self.store_resolved(key, evaluated)?;
                    active_path.pop();
                    set_state(key, VisitState::Done, decl_state, spell_state);
                }
            }
        }
        Ok(())
    }

    fn resolve_base_decl(&mut self, id: UnitDeclId) {
        let axis = self.axis_of_decl[id.0 as usize].unwrap_or(UnitAxisId(0));
        let unit = Unit::axis(axis, None);
        let base_expansion = BaseExpansion::from_base_axis(axis);
        self.resolved_decls[id.0 as usize] = Some(ResolvedUnitDef {
            decl_id: id,
            kind: UnitDeclKind::Base,
            axis: Some(axis),
            unit: unit.clone(),
            underlying_linear: unit,
            base_expansion,
        });
    }

    fn store_resolved(&mut self, key: NodeKey, target: UnitResolveResult) -> Result<(), UnitError> {
        let id = match key {
            NodeKey::Decl(id) => id,
            NodeKey::Spelling(idx) => {
                self.resolved_spellings[idx] = Some(target.unit);
                return Ok(());
            }
        };
        let def = &self.decls[id.0 as usize];
        let decl_kind = def.classify();
        let resolved = match decl_kind {
            UnitDeclKind::Base | UnitDeclKind::Alias => ResolvedUnitDef {
                decl_id: id,
                kind: UnitDeclKind::Alias,
                axis: None,
                unit: target.unit.clone(),
                underlying_linear: target.unit,
                base_expansion: target.base_expansion,
            },
            UnitDeclKind::Scaled | UnitDeclKind::Point => {
                let ax = self.axis_of_decl[id.0 as usize].unwrap_or(UnitAxisId(0));
                if !target.unit.is_linear() {
                    return Err(non_linear_unit_err(&target.unit, &def.name));
                }
                let unit = if decl_kind == UnitDeclKind::Point {
                    Unit::point(ax, def.offset.clone(), target.unit.kind)
                } else {
                    Unit::axis(ax, target.unit.kind)
                };
                ResolvedUnitDef {
                    decl_id: id,
                    kind: decl_kind,
                    axis: Some(ax),
                    unit,
                    underlying_linear: target.unit,
                    base_expansion: target.base_expansion.scaled(&def.factor, def.pi_power),
                }
            }
        };
        self.resolved_decls[id.0 as usize] = Some(resolved);
        Ok(())
    }

    fn eval_parsed_text(
        &self,
        parsed: &ParsedUnitText,
        interner: &mut Interner,
    ) -> Result<UnitResolveResult, UnitError> {
        match parsed {
            ParsedUnitText::Empty => Ok(UnitResolveResult {
                unit: Unit::one(),
                base_expansion: BaseExpansion::one(),
            }),
            ParsedUnitText::KindOnly { kind } => Ok(UnitResolveResult {
                unit: Unit::linear(UnitVec::one(), Some(interner.intern(kind))),
                base_expansion: BaseExpansion::one(),
            }),
            ParsedUnitText::Linear { linear, kind } => {
                let mut res = self.eval_linear(linear, false)?;
                if let Some(k_str) = kind {
                    let k_sym = interner.intern(k_str);
                    if let Some(existing) = res.unit.kind
                        && existing != k_sym
                    {
                        return Err(UnitError::ConflictingKinds);
                    }
                    res.unit.kind = Some(k_sym);
                }
                Ok(res)
            }
            ParsedUnitText::Log { base, inner } => {
                let inner_res = self.eval_linear(inner, true)?;
                if inner_res.unit.kind.is_some() {
                    return Err(UnitError::InvalidOp {
                        op: "log",
                        reason: "logarithmic unit cannot wrap a kinded unit".to_owned(),
                    });
                }
                Ok(UnitResolveResult {
                    unit: Unit::log(*base, inner_res.unit.vec),
                    base_expansion: inner_res.base_expansion,
                })
            }
        }
    }

    fn eval_linear(
        &self,
        linear: &ParsedUnitLinear,
        forbid_non_linear: bool,
    ) -> Result<UnitResolveResult, UnitError> {
        let total = linear.numerator.len() + linear.denominator.len();
        if total == 0 {
            return Ok(UnitResolveResult {
                unit: Unit::one(),
                base_expansion: BaseExpansion::one(),
            });
        }
        if total == 1 && linear.denominator.is_empty() && linear.numerator[0].power == Rat::one() {
            let f = &linear.numerator[0];
            let res = self.lookup_resolved_factor(&f.name)?;
            if forbid_non_linear && !res.unit.is_linear() {
                return Err(non_linear_unit_err(&res.unit, &f.name));
            }
            return Ok(res);
        }
        let mut vec = UnitVec::one();
        let mut base_exp = BaseExpansion::one();
        self.accum_factors(&linear.numerator, false, &mut vec, &mut base_exp)?;
        self.accum_factors(&linear.denominator, true, &mut vec, &mut base_exp)?;
        Ok(UnitResolveResult {
            unit: Unit::linear(vec, None),
            base_expansion: base_exp,
        })
    }

    fn accum_factors(
        &self,
        factors: &[ParsedUnitFactor],
        negate: bool,
        vec: &mut UnitVec,
        base_exp: &mut BaseExpansion,
    ) -> Result<(), UnitError> {
        for f in factors {
            let resolved = self.lookup_resolved_factor(&f.name)?;
            if !resolved.unit.is_linear() {
                return Err(non_linear_unit_err(&resolved.unit, &f.name));
            }
            let power = if negate {
                f.power.neg()
            } else {
                f.power.clone()
            };
            *vec = vec.add_scaled(&resolved.unit.vec, &power);
            *base_exp = base_exp.mul_pow(&resolved.base_expansion, &power);
        }
        Ok(())
    }

    fn lookup_resolved_factor(&self, name: &str) -> Result<UnitResolveResult, UnitError> {
        let Some(target) = self.lookup_name(name) else {
            return Err(self.undeclared_error(name));
        };
        match target {
            UnitSpellingTarget::Decl(id) => {
                let Some(res) = self.resolved_decl(id) else {
                    return Err(self.undeclared_error(name));
                };
                Ok(UnitResolveResult {
                    unit: res.unit.clone(),
                    base_expansion: res.base_expansion.clone(),
                })
            }
            UnitSpellingTarget::SpellingExpr(idx) => {
                let Some(unit) = self.resolved_spellings.get(idx).and_then(Option::as_ref) else {
                    return Err(self.undeclared_error(name));
                };
                let base_expansion = self.expand_unit_to_base(unit);
                Ok(UnitResolveResult {
                    unit: unit.clone(),
                    base_expansion,
                })
            }
        }
    }

    fn expand_unit_to_base(&self, unit: &Unit) -> BaseExpansion {
        match unit.form {
            UnitForm::Point { axis, .. } => self
                .resolved_by_axis(axis)
                .map_or_else(BaseExpansion::one, |r| r.base_expansion.clone()),
            UnitForm::Linear | UnitForm::Log { .. } => self.expand_vec_to_base(&unit.vec),
        }
    }

    fn collect_parsed_deps(&self, parsed: &ParsedUnitText) -> Result<Vec<NodeKey>, UnitError> {
        let mut out = Vec::new();
        let factors: Vec<&ParsedUnitFactor> = match parsed {
            ParsedUnitText::Empty | ParsedUnitText::KindOnly { .. } => Vec::new(),
            ParsedUnitText::Linear { linear, .. } | ParsedUnitText::Log { inner: linear, .. } => {
                linear
                    .numerator
                    .iter()
                    .chain(linear.denominator.iter())
                    .collect()
            }
        };
        for f in factors {
            let Some(target) = self.lookup_name(&f.name) else {
                return Err(self.undeclared_error(&f.name));
            };
            let key = match target {
                UnitSpellingTarget::Decl(id) => NodeKey::Decl(id),
                UnitSpellingTarget::SpellingExpr(idx) => NodeKey::Spelling(idx),
            };
            out.push(key);
        }
        Ok(out)
    }

    fn build_cycle_error(&self, active_path: &[NodeKey], repeated: NodeKey) -> UnitError {
        let start = active_path.iter().position(|&k| k == repeated).unwrap_or(0);
        let mut cycle: Vec<String> = active_path[start..]
            .iter()
            .map(|&k| self.node_key_label(k))
            .collect();
        cycle.push(self.node_key_label(repeated));
        UnitError::AliasCycle { cycle }
    }

    fn node_key_label(&self, key: NodeKey) -> String {
        match key {
            NodeKey::Decl(id) => self.target_label(UnitSpellingTarget::Decl(id)),
            NodeKey::Spelling(idx) => self.target_label(UnitSpellingTarget::SpellingExpr(idx)),
        }
    }

    fn undeclared_error(&self, name: &str) -> UnitError {
        UnitError::UndeclaredUnit {
            name: name.to_owned(),
            repairs: suggest_undeclared_repairs(self, name),
        }
    }
}

fn non_linear_unit_err(unit: &Unit, name: &str) -> UnitError {
    if unit.is_log() {
        UnitError::LogUnitInCompound {
            name: name.to_owned(),
        }
    } else {
        UnitError::PointUnitInCompound {
            name: name.to_owned(),
        }
    }
}

fn get_state(key: NodeKey, decl_state: &[VisitState], spell_state: &[VisitState]) -> VisitState {
    match key {
        NodeKey::Decl(id) => decl_state[id.0 as usize],
        NodeKey::Spelling(idx) => spell_state[idx],
    }
}

fn set_state(
    key: NodeKey,
    st: VisitState,
    decl_state: &mut [VisitState],
    spell_state: &mut [VisitState],
) {
    match key {
        NodeKey::Decl(id) => decl_state[id.0 as usize] = st,
        NodeKey::Spelling(idx) => spell_state[idx] = st,
    }
}
