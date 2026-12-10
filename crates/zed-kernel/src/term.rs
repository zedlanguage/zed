//! Pure 7-generator kernel IR, arena storage with parallel source spans, and
//! iterative free-variable analysis.

use zed_intern::SymId;
use zed_span::Span;

pub use crate::term_prim::{ClassesMode, Prim};
use crate::value::Value;

/// Compact `Copy` arena handle for a kernel [`Term`] inside [`TermArena`].
#[derive(Clone, Copy, Debug, PartialEq, Eq, PartialOrd, Ord, Hash)]
pub struct TermId(pub u32);

/// Witness attached to a [`Term::Reindex`] node.
///
/// The reference evaluator records the witness for inspection and law checks
/// but always verifies keypath injectivity dynamically on collision.
#[derive(Clone, Copy, Debug, PartialEq, Eq, Hash)]
pub enum ReindexWitness {
    /// Key map is the identity `(k, v) -> k` (pure value `map`).
    Identity,
    /// Injectivity is established by a written residue key.
    Residue,
    /// Injectivity is established by a named catalog witness.
    Catalog(SymId),
}

/// Selection mode for [`Term::Discard`].
#[derive(Clone, Copy, Debug, PartialEq, Eq, Hash)]
pub enum DiscardMode {
    /// Single-level lazy filter (`where(p)`).
    Shallow,
    /// Multi-level top-down prefix-closed selector preserving emptied inner levels.
    TopDown,
}

/// Binary reduction operator for [`Term::Fold`].
#[derive(Clone, Copy, Debug, PartialEq, Eq, Hash)]
pub enum FoldOp {
    /// Built-in kernel binary primitive.
    Prim(Prim),
    /// User-defined binary function term (`(a, b) -> r`).
    Func {
        /// Function term evaluating to a 2-argument closure.
        func: TermId,
        /// When `true`, loose failure atoms are passed directly into `func`.
        consumes_atoms: bool,
    },
}

/// Reduction evaluation policy for [`Term::Fold`].
#[derive(Clone, Copy, Debug, PartialEq, Eq, Hash)]
pub enum FoldPolicy {
    /// Default policy: canonical balanced tree for floats, exact fold for exact carriers.
    Default,
    /// Explicit canonical balanced binary-decomposition tree for any carrier.
    CanonicalTree,
    /// Neumaier compensated summation on the canonical tree (for float addition).
    Compensated,
    /// Opt-in reordering; the reference evaluator folds deterministically in key order.
    Unordered,
    /// Exact 34-limb superaccumulator rounded once to nearest-even (for `f64` addition).
    Exact,
}

impl FoldPolicy {
    /// Returns the stable discriminant tag used in canonical term hashing.
    #[must_use]
    pub const fn to_tag(self) -> u8 {
        match self {
            Self::Default => 0,
            Self::CanonicalTree => 1,
            Self::Compensated => 2,
            Self::Unordered => 3,
            Self::Exact => 4,
        }
    }
}

/// Kind of fixpoint represented by [`Term::Fix`].
#[derive(Clone, Copy, Debug, PartialEq, Eq, Hash)]
pub enum FixKind {
    /// Monotone join-semilattice ascent `x := join(x, step(x))` from `init`.
    Lattice {
        /// Binary join closure term `(a, b) -> join(a, b)`.
        join: TermId,
    },
    /// Definedness lattice over partial maps (general recursion / multi-D recurrences).
    Definedness {
        /// Bound key variable inside `step`.
        key_var: SymId,
        /// Optional domain term (an `IntRange` yields `#outOfBounds` outside; a map yields `#notFound`).
        domain: Option<TermId>,
    },
}

/// Guard placement for [`Term::Gen`].
#[derive(Clone, Copy, Debug, PartialEq, Eq, Hash)]
pub enum GuardPos {
    /// `while` loop: guard tested on previous committed frame before running step `t`.
    Before,
    /// `until` loop: guard tested on frame `t` after committing step `t`.
    After,
}

/// Parallel boolean operator kind for [`Term::ParBool`].
#[derive(Clone, Copy, Debug, PartialEq, Eq, Hash)]
pub enum ParBoolOp {
    /// Flat N-ary parallel conjunction (`&&&`).
    And,
    /// Flat N-ary parallel disjunction (`|||`).
    Or,
}

/// Join / cancellation semantics for [`Term::ParFork`].
#[repr(u8)]
#[derive(Clone, Copy, Debug, PartialEq, Eq, Hash)]
pub enum ParForkJoinMode {
    /// Evaluate every branch and return a tuple of results in branch order.
    All = 0,
    /// Conjunction short-circuit on `false` (or failure atom).
    CancelOnFalse = 1,
    /// Disjunction short-circuit on `true` (or failure atom).
    CancelOnTrue = 2,
    /// Evaluate `branches[0]` (condition), then select arm `branches[1 + idx]`
    /// while suppressing non-taken arm failures.
    SpeculativeSelect = 3,
}

impl ParForkJoinMode {
    /// Returns the canonical hash tag byte.
    #[must_use]
    pub const fn to_tag(self) -> u8 {
        self as u8
    }
}

/// One topologically ordered coarsened chunk in [`Term::DagSchedule`].
#[derive(Clone, Copy, Debug, PartialEq, Eq, Hash)]
pub struct KernelDagChunk {
    /// Binding symbol receiving this chunk's output value for downstream chunks.
    pub bind: SymId,
    /// Body term evaluated for this chunk.
    pub body: TermId,
}

/// Port boundary operation for [`Term::Port`].
#[derive(Clone, Copy, Debug, PartialEq, Eq, Hash)]
pub enum PortOp {
    /// Read the whole value of an input port.
    Read {
        /// Interned port name.
        port: SymId,
    },
    /// Look up a single key in a lookup port.
    Lookup {
        /// Interned port name.
        port: SymId,
        /// Key term.
        key: TermId,
    },
    /// Push a value (and optional explicit key) to an output port.
    Push {
        /// Interned port name.
        port: SymId,
        /// Optional key term (for `#distinctKeys` or keyed stores).
        key: Option<TermId>,
        /// Value term to push.
        value: TermId,
    },
    /// Synchronous port/store/policy call `(port, op, args_tuple) -> Value`.
    Sync {
        /// Interned port domain symbol (`fs`, `net`, `proc`, `log`, `store`, `policy`, `clock`, `stdin`).
        port: SymId,
        /// Canonical `PortOp::Sync` sub-operation code (`zed_zir::port_ops::OP_*`).
        op: u32,
        /// Tuple term (or `Unit` for 0-arg calls) holding evaluated call arguments.
        args: TermId,
    },
}

/// Pattern for [`Term::Match`].
#[derive(Clone, Debug, PartialEq, Eq)]
pub enum Pattern {
    /// Matches any value without binding.
    Wildcard,
    /// Matches any value and binds it to `SymId`.
    Bind(SymId),
    /// Matches a literal value under surface equality.
    Lit(Value),
    /// Matches an atom with exact name and payload sub-patterns.
    Atom {
        /// Expected atom name.
        name: SymId,
        /// Sub-patterns for each payload item.
        payload: Vec<Pattern>,
    },
    /// Matches any atom (binding it if `Some`).
    AnyAtom(Option<SymId>),
    /// Matches a fixed-length tuple elementwise.
    Tuple(Vec<Pattern>),
}

impl Pattern {
    /// Projects a multi-argument atom as a tuple when matching a single source pattern.
    pub(crate) fn match_payload<'a>(
        patterns: &'a [Self],
        values: &'a [Value],
        bindings: &mut Vec<(SymId, Value)>,
        work: &mut Vec<(&'a Self, &'a Value)>,
    ) -> bool {
        let patterns = match (patterns, values) {
            ([Self::Tuple(parts)], [_, _, ..]) => parts.as_slice(),
            ([Self::Bind(sym)], [_, _, ..]) => {
                bindings.push((*sym, Value::Tuple(values.to_vec())));
                return true;
            }
            ([Self::Wildcard], [_, _, ..]) => return true,
            _ => patterns,
        };
        if patterns.len() != values.len() {
            return false;
        }
        work.extend(patterns.iter().zip(values).rev());
        true
    }
}

/// Single arm of a [`Term::Match`] expression.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct MatchArm {
    /// Pattern matched against the scrutinee.
    pub pattern: Pattern,
    /// Arm body evaluated when `pattern` matches.
    pub body: TermId,
}

/// Core term AST including all seven Zed kernel generators.
#[derive(Clone, Debug, PartialEq, Eq)]
pub enum Term {
    /// Constant semantic value.
    Lit(Value),
    /// Variable lookup.
    Var(SymId),
    /// Local binding `let name = value in body`.
    Let {
        /// Bound variable symbol.
        name: SymId,
        /// Value term.
        value: TermId,
        /// Body term.
        body: TermId,
    },
    /// First-class lambda `(params...) -> body`.
    Lambda {
        /// Parameter symbols.
        params: Vec<SymId>,
        /// Lambda body term.
        body: TermId,
    },
    /// Function application `callee(args...)`.
    App {
        /// Callee term evaluating to a closure or failure atom.
        callee: TermId,
        /// Argument terms.
        args: Vec<TermId>,
    },
    /// Tuple construction `(a, b, ...)`.
    Tuple(Vec<TermId>),
    /// Record construction `{ field: expr, ... }`.
    Record(Vec<(SymId, TermId)>),
    /// Functional record update `target with { field = expr, ... }`, preserving
    /// all unmodified fields and passing through loose failure atoms.
    RecordWith {
        /// Base record (or loose atom) term.
        target: TermId,
        /// Replacement `(field, value)` pairs evaluated left-to-right.
        updates: Vec<(SymId, TermId)>,
    },
    /// Dynamic atom construction `#name(payload...)`.
    Atom {
        /// Interned atom name.
        name: SymId,
        /// Payload argument terms (atoms are kept as data).
        payload: Vec<TermId>,
    },
    /// Keypath construction `[k0, k1, ...]`.
    KeyPath(Vec<TermId>),
    /// Record field access `target.field`.
    Field {
        /// Record term.
        target: TermId,
        /// Field name.
        field: SymId,
    },
    /// Integer range expression (`start ..`, `start ..< end`, or `start ..= end`).
    Range {
        /// Lower bound term.
        start: TermId,
        /// Optional upper bound term (`None` for open range `start ..`).
        end: Option<TermId>,
        /// Inclusive upper bound (`..=`) when `true`.
        inclusive: bool,
    },
    /// Primitive application.
    Prim {
        /// Primitive operator.
        prim: Prim,
        /// Operand terms.
        args: Vec<TermId>,
    },
    /// Conditional branch `if cond { then_br } else { else_br }`.
    If {
        /// Condition term.
        cond: TermId,
        /// True branch.
        then_br: TermId,
        /// False branch.
        else_br: TermId,
    },
    /// Explicit named failure-atom handler `expr else (#a | #b) -> fallback`.
    Else {
        /// Scrutinee expression.
        expr: TermId,
        /// Atom names absorbed by this handler.
        atoms: Vec<SymId>,
        /// Optional variable bound to the matched atom inside `fallback`.
        bind: Option<SymId>,
        /// Replacement term evaluated when one of `atoms` matches.
        fallback: TermId,
    },
    /// Exhaustive pattern match inspecting values and atoms.
    Match {
        /// Scrutinee expression.
        scrutinee: TermId,
        /// Ordered match arms.
        arms: Vec<MatchArm>,
    },
    /// Generator 1: build a demand-driven morphism over a domain.
    Fam {
        /// Domain term evaluating to a family or range.
        domain: TermId,
        /// Bound key variable.
        key_var: SymId,
        /// Value body term.
        body: TermId,
    },
    /// Generator 2: reindex keys and/or transform values with an injectivity witness.
    Reindex {
        /// Source morphism.
        source: TermId,
        /// Key-transform bound key variable.
        key_var: SymId,
        /// Optional bound value variable.
        val_var: Option<SymId>,
        /// New key or keypath expression.
        new_key: TermId,
        /// Optional new value expression (keeps original value when `None`).
        new_val: Option<TermId>,
        /// Recorded injectivity witness (verified dynamically on collisions).
        witness: ReindexWitness,
    },
    /// Generator 3: filter a morphism domain by a selector predicate.
    Discard {
        /// Source morphism.
        source: TermId,
        /// Bound key variable.
        key_var: SymId,
        /// Bound value variable.
        val_var: SymId,
        /// Selector predicate returning `bool` or `#boundary`.
        pred: TermId,
        /// Shallow level filter vs recursive top-down prefix-closed selector.
        mode: DiscardMode,
    },
    /// Generator 4: collapse a level with a binary operator and reduction policy.
    Fold {
        /// Source morphism.
        source: TermId,
        /// Binary reduction operator.
        op: FoldOp,
        /// Optional explicit identity term for an empty level.
        identity: Option<TermId>,
        /// Nesting depth of the level to collapse (`1` for innermost flat family).
        depth: u32,
        /// Canonical tree, compensated, or default reduction policy.
        policy: FoldPolicy,
    },
    /// Generator 5: fixpoint over a monotone lattice or definedness partial map.
    Fix {
        /// Self variable bound inside `step`.
        self_var: SymId,
        /// Initial seed value or boundary family term.
        init: TermId,
        /// Step body term.
        step: TermId,
        /// Lattice ascent vs definedness partial-map fixpoint.
        kind: FixKind,
    },
    /// Generator 6: generation sequence `(init, step, guard)`.
    Gen {
        /// Bound previous-frame state variable.
        state_var: SymId,
        /// Optional bound generation index variable `t` (`0, 1, ...`).
        step_var: Option<SymId>,
        /// Initial sentinel frame (`-1`) term.
        init: TermId,
        /// Next-frame step term.
        step: TermId,
        /// Guard term (`while` for `Before`, `until` for `After`).
        guard: TermId,
        /// Whether `guard` is checked before or after each step.
        guard_pos: GuardPos,
    },
    /// Generator 7: named external port boundary operation.
    Port(PortOp),
    /// Flat N-ary parallel boolean expression (`&&&` / `|||`).
    ParBool {
        /// Conjunction (`And`) or disjunction (`Or`).
        op: ParBoolOp,
        /// When `true` (`@cryptosafe`), evaluates all operands eagerly without short-circuiting.
        full_scan: bool,
        /// Ordered operand terms.
        operands: Vec<TermId>,
    },
    /// Work-stealing parallel fork oracle (`ParFork`, `R7-02b`).
    ParFork {
        /// Join / cancellation / speculative-select semantics.
        join_mode: ParForkJoinMode,
        /// Ordered branch terms (`[cond, arm0, arm1, ...]` for `SpeculativeSelect`).
        branches: Vec<TermId>,
    },
    /// Partial-order DAG schedule oracle (`DagSchedule`, `R7-02b`).
    DagSchedule {
        /// Topologically ordered chunks binding intermediate results by symbol.
        chunks: Vec<KernelDagChunk>,
        /// Output binding symbols returned (single value when len == 1, else tuple).
        outputs: Vec<SymId>,
    },
}

/// Host-supplied pure implementation of a configured codec instruction.
pub type CodecEvaluator = fn(i64, i64, Value, crate::BuiltinAtoms) -> Value;
/// Host-supplied pure implementation of a DBSP stream/Z-set operation.
pub type DbspEvaluator = fn(i64, Value, Value, Value, crate::BuiltinAtoms) -> Value;

/// Flat owning arena of kernel terms with parallel source spans.
#[derive(Clone, Debug, Default)]
pub struct TermArena {
    /// Pure codec evaluator installed by the host.
    pub codec_eval: Option<CodecEvaluator>,
    /// Pure DBSP evaluator installed by the host.
    pub dbsp_eval: Option<DbspEvaluator>,
    terms: Vec<Term>,
    spans: Vec<Span>,
}

impl TermArena {
    /// Creates an empty term arena.
    #[must_use]
    pub const fn new() -> Self {
        Self {
            codec_eval: None,
            dbsp_eval: None,
            terms: Vec::new(),
            spans: Vec::new(),
        }
    }
    /// Allocates `term` with a synthetic span and returns its [`TermId`].
    pub fn alloc(&mut self, term: Term) -> TermId {
        self.alloc_spanned(term, Span::synthetic())
    }
    /// Allocates `term` with an explicit source `span` and returns its [`TermId`].
    pub fn alloc_spanned(&mut self, term: Term, span: Span) -> TermId {
        let id = TermId(u32::try_from(self.terms.len()).unwrap_or(u32::MAX));
        self.terms.push(term);
        self.spans.push(span);
        id
    }
    /// Borrows the term at `id`.
    #[must_use]
    pub fn get(&self, id: TermId) -> Option<&Term> {
        self.terms.get(id.0 as usize)
    }
    /// Returns the source [`Span`] associated with `id`.
    #[must_use]
    pub fn span(&self, id: TermId) -> Option<Span> {
        self.spans.get(id.0 as usize).copied()
    }
    /// Returns the number of allocated terms.
    #[must_use]
    pub fn len(&self) -> usize {
        self.terms.len()
    }
    /// Returns `true` when the arena is empty.
    #[must_use]
    pub fn is_empty(&self) -> bool {
        self.terms.is_empty()
    }
}
