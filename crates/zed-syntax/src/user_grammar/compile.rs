//! Flat arena compiler lowering a verified [`UserGrammarSpec`] into a compact
//! executable [`CompiledUserGrammar`] for both iterative Squirrel-LR text
//! parsing/printing and binary wire parsing/printing.

#![forbid(unsafe_code)]

use zed_intern::{Interner, SymId};

use super::charset::CharSet256;
use super::error::GrammarVerifyError;
use super::ir::{
    BitOrder, CharClass, Endianness, GrammarMode, RelationalConstraint, RuleKind, ScalarType,
    UserGrammarSpec,
};
use super::verify::{GrammarVerifyReport, verify_user_grammar};

/// Compact `Copy` handle for a compiled user grammar rule.
#[derive(Clone, Copy, Debug, PartialEq, Eq, PartialOrd, Ord, Hash)]
pub struct UserRuleId(pub u32);

/// Compact `Copy` handle for a compiled user grammar clause.
#[derive(Clone, Copy, Debug, PartialEq, Eq, PartialOrd, Ord, Hash)]
pub struct UserClauseId(pub u32);

/// Execution telemetry from an iterative Squirrel-LR parse run.
#[derive(Clone, Copy, Debug, Default, PartialEq, Eq)]
pub struct UserParseStats {
    /// Number of rule-body evaluations performed.
    pub rule_evals: u64,
    /// Number of `O(1)` packrat memo cache hits.
    pub cache_hits: u64,
    /// Number of `O(1)` Squirrel left-recursion cycle closures.
    pub cycles_closed: u64,
    /// Number of bottom-up Squirrel left-recursion expansions.
    pub lr_expansions: u64,
}

/// Flattened clause stored inside [`CompiledUserGrammar`].
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub(crate) enum CompiledUserClause {
    Choice {
        start: u32,
        len: u32,
        record_alt: bool,
    },
    Seq {
        start: u32,
        len: u32,
        skip_ws: bool,
    },
    Capture {
        field: SymId,
        inner: UserClauseId,
    },
    Repeat {
        inner: UserClauseId,
        min: u32,
        sep: Option<UserClauseId>,
        skip_ws: bool,
    },
    Optional(UserClauseId),
    RuleRef(UserRuleId),
    Literal {
        start: u32,
        len: u32,
    },
    CharClass(CharClass),
    Scalar(ScalarType),
    BytesLit {
        start: u32,
        len: u32,
    },
}

/// Metadata for one compiled rule.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct CompiledUserRule {
    /// Interned rule name.
    pub name: SymId,
    /// Verified declaration flavor.
    pub kind: RuleKind,
    /// Root clause handle.
    pub(crate) body: UserClauseId,
    /// Whether the rule can match empty input.
    pub nullable: bool,
    /// Whether the rule belongs to a guarded left-recursive SCC.
    pub is_left_recursive: bool,
    /// Static fixed bit width (binary mode), if constant.
    pub fixed_bit_width: Option<u64>,
    /// Whether this binary rule is fixed-width and contains only unconstrained
    /// scalar or pure-rule bits (enabling `O(1)` bit-skipping in `validate_bytes`).
    pub is_pure_unconstrained_bits: bool,
    /// Precomputed leading character/byte set.
    pub first_set: CharSet256,
    /// Precomputed greedy continuation character set.
    pub can_continue: CharSet256,
}

/// Pre-lowered binary item plan for direct iterative `O(N)` binary execution.
#[derive(Clone, Debug, PartialEq, Eq)]
pub(crate) enum BinaryItemPlan {
    /// Fixed byte literal sequence.
    BytesLit { start: u32, len: u32 },
    /// Scalar value with resolved bit width, endianness, and bitorder.
    Scalar {
        field: SymId,
        scalar: ScalarType,
        bits: u16,
        endian: Endianness,
        bitorder: BitOrder,
        record_in_scope: bool,
    },
    /// Nested binary struct/rule reference.
    RuleRef { field: SymId, rule: UserRuleId },
    /// Fixed-width field-counted repetition (`length(f)`) with `O(1)` suffix bound.
    CountedRepeat {
        field: SymId,
        count_field: SymId,
        min_count: usize,
        elem_bit_width: u64,
        elem: Box<BinaryItemPlan>,
    },
    /// Constant-tag union (`tagged(f, ...)`) with pre-sorted `O(log k)` tag table.
    TaggedUnion {
        field: SymId,
        tag_field: SymId,
        sorted_tags: Vec<(i64, u32)>,
        alts: Vec<BinaryItemPlan>,
    },
    /// Sentinel-byte-terminated raw byte sequence (`with terminated(byte)`).
    TerminatedBytes { field: SymId, sentinel: u8 },
    /// Optional fixed offset assertion (`with at(offset)`) wrapping an inner plan.
    AtOffset {
        byte_offset: u64,
        inner: Box<BinaryItemPlan>,
    },
}

/// Pre-lowered binary rule plan.
#[derive(Clone, Debug, PartialEq, Eq)]
pub(crate) enum BinaryRulePlan {
    /// Struct sequence of binary items.
    Struct(Vec<BinaryItemPlan>),
    /// Ordered union of binary member rules.
    Union(Vec<UserRuleId>),
}

/// Flat arena compiled user grammar ready for text or binary parsing and printing.
#[derive(Clone, Debug)]
pub struct CompiledUserGrammar {
    pub(crate) mode: GrammarMode,
    pub(crate) interner: Interner,
    sym_to_rule: Vec<u32>,
    pub(crate) rules: Vec<CompiledUserRule>,
    pub(crate) clauses: Vec<CompiledUserClause>,
    pub(crate) clause_first: Vec<CharSet256>,
    pub(crate) clause_nullable: Vec<bool>,
    pub(crate) clause_continue: Vec<CharSet256>,
    pub(crate) clause_has_rule_ref: Vec<bool>,
    pub(crate) children: Vec<UserClauseId>,
    pub(crate) lit_bytes: Vec<u8>,
    pub(crate) binary_plans: Vec<Option<BinaryRulePlan>>,
    pub(crate) constraints: Vec<RelationalConstraint>,
    pub(crate) use_memo: bool,
}

impl CompiledUserGrammar {
    /// Verifies and compiles a [`UserGrammarSpec`] into flat arena tables.
    pub fn compile(spec: &UserGrammarSpec) -> Result<Self, GrammarVerifyError> {
        let report = verify_user_grammar(spec)?;
        Self::compile_with_report(spec, &report)
    }

    /// Compiles a [`UserGrammarSpec`] using an already-computed [`GrammarVerifyReport`].
    pub fn compile_with_report(
        spec: &UserGrammarSpec,
        report: &GrammarVerifyReport,
    ) -> Result<Self, GrammarVerifyError> {
        if report.rules.len() != spec.rules.len()
            || report.expr_first.len() != spec.exprs.len()
            || report.expr_nullable.len() != spec.exprs.len()
            || report.expr_continue.len() != spec.exprs.len()
        {
            return Err(GrammarVerifyError::InvalidFacet {
                rule: String::new(),
                reason: "verification report does not match grammar specification",
            });
        }
        let interner = spec.interner.clone();
        let mut sym_to_rule = Vec::new();
        for (idx, rule) in spec.rules.iter().enumerate() {
            let slot = rule.name.0 as usize;
            if slot >= sym_to_rule.len() {
                sym_to_rule.resize(slot + 1, u32::MAX);
            }
            sym_to_rule[slot] = u32::try_from(idx).unwrap_or(u32::MAX);
        }

        let mut compiled = Self {
            mode: report.mode,
            interner,
            sym_to_rule,
            rules: Vec::with_capacity(spec.rules.len()),
            clauses: Vec::new(),
            clause_first: Vec::new(),
            clause_nullable: Vec::new(),
            clause_continue: Vec::new(),
            clause_has_rule_ref: Vec::new(),
            children: Vec::new(),
            lit_bytes: Vec::new(),
            binary_plans: vec![None; spec.rules.len()],
            constraints: report.constraints.clone(),
            use_memo: !report.left_recursive_sccs.is_empty(),
        };

        for (ri, rule) in spec.rules.iter().enumerate() {
            let info = &report.rules[ri];
            let is_phrase = info.kind == RuleKind::StructPhrase;
            let record_top_alt = matches!(info.kind, RuleKind::StructPhrase | RuleKind::Union);
            let body =
                compiled.lower_expr_iterative(spec, report, rule.body, is_phrase, record_top_alt);
            compiled.rules.push(CompiledUserRule {
                name: rule.name,
                kind: info.kind,
                body,
                nullable: info.nullable,
                is_left_recursive: info.left_recursive,
                fixed_bit_width: info.fixed_bit_width,
                is_pure_unconstrained_bits: false,
                first_set: info.first_set,
                can_continue: info.can_continue,
            });
        }

        if report.mode == GrammarMode::Binary {
            for (ri, rule) in spec.rules.iter().enumerate() {
                let rname = spec.sym_str(rule.name);
                let plan = compiled.lower_binary_rule(
                    spec,
                    report,
                    rname,
                    rule.body,
                    report.rules[ri].kind,
                )?;
                compiled.binary_plans[ri] = Some(plan);
            }
            compiled.compute_pure_binary_rules();
        }
        Ok(compiled)
    }

    /// Returns the strict grammar mode (`Text` or `Binary`).
    #[must_use]
    pub const fn mode(&self) -> GrammarMode {
        self.mode
    }

    /// Returns the number of compiled rules.
    #[must_use]
    pub fn rule_count(&self) -> usize {
        self.rules.len()
    }

    /// Borrows all compiled rules.
    #[must_use]
    pub fn rules(&self) -> &[CompiledUserRule] {
        &self.rules
    }

    /// Borrows the derived relational constraints (`length(f)`, `tagged(f, ...)`).
    #[must_use]
    pub fn constraints(&self) -> &[RelationalConstraint] {
        &self.constraints
    }

    /// Looks up a rule handle by name in `O(1)`.
    #[must_use]
    pub fn rule_id(&self, name: &str) -> Option<UserRuleId> {
        let sym = self.interner.get(name)?;
        self.rule_id_by_sym(sym)
    }

    /// Looks up a rule handle by interned symbol in `O(1)`.
    #[must_use]
    pub fn rule_id_by_sym(&self, sym: SymId) -> Option<UserRuleId> {
        let idx = *self.sym_to_rule.get(sym.0 as usize)?;
        (idx != u32::MAX).then_some(UserRuleId(idx))
    }

    /// Returns the name of `rule`.
    #[must_use]
    pub fn rule_name(&self, rule: UserRuleId) -> &str {
        self.rules
            .get(rule.0 as usize)
            .and_then(|r| self.interner.resolve(r.name))
            .unwrap_or("")
    }

    /// Resolves a symbol in this grammar's interner.
    #[must_use]
    pub fn sym_str(&self, sym: SymId) -> &str {
        self.interner.resolve(sym).unwrap_or("")
    }

    pub(super) fn push_clause(
        &mut self,
        clause: CompiledUserClause,
        first: CharSet256,
        nullable: bool,
        cont: CharSet256,
    ) -> UserClauseId {
        let has_ref = match clause {
            CompiledUserClause::RuleRef(_) => true,
            CompiledUserClause::Choice { start, len, .. }
            | CompiledUserClause::Seq { start, len, .. } => {
                let s = start as usize;
                let e = s + len as usize;
                self.children[s..e]
                    .iter()
                    .any(|c| self.clause_has_rule_ref[c.0 as usize])
            }
            CompiledUserClause::Capture { inner, .. } | CompiledUserClause::Optional(inner) => {
                self.clause_has_rule_ref[inner.0 as usize]
            }
            CompiledUserClause::Repeat { inner, sep, .. } => {
                self.clause_has_rule_ref[inner.0 as usize]
                    || sep.is_some_and(|s| self.clause_has_rule_ref[s.0 as usize])
            }
            CompiledUserClause::Literal { .. }
            | CompiledUserClause::CharClass(_)
            | CompiledUserClause::Scalar(_)
            | CompiledUserClause::BytesLit { .. } => false,
        };
        let id = UserClauseId(u32::try_from(self.clauses.len()).unwrap_or(u32::MAX));
        self.clauses.push(clause);
        self.clause_first.push(first);
        self.clause_nullable.push(nullable);
        self.clause_continue.push(cont);
        self.clause_has_rule_ref.push(has_ref);
        id
    }

    pub(super) fn push_bytes(&mut self, bytes: &[u8]) -> (u32, u32) {
        let start = u32::try_from(self.lit_bytes.len()).unwrap_or(u32::MAX);
        let len = u32::try_from(bytes.len()).unwrap_or(u32::MAX);
        self.lit_bytes.extend_from_slice(bytes);
        (start, len)
    }
}
