//! Pure 7-generator kernel IR, arena storage with parallel source spans, and
//! iterative free-variable analysis.

use zed_intern::SymId;
use zed_span::Span;

use crate::value::Value;

/// Compact `Copy` arena handle for a kernel [`Term`] inside [`TermArena`].
#[derive(Clone, Copy, Debug, PartialEq, Eq, PartialOrd, Ord, Hash)]
pub struct TermId(pub u32);

/// Core primitive operations in the kernel.
#[derive(Clone, Copy, Debug, PartialEq, Eq, Hash)]
pub enum Prim {
    /// Exact integer, rational, or IEEE `f64` addition.
    Add,
    /// Exact integer, rational, or IEEE `f64` subtraction.
    Sub,
    /// Exact integer, rational, or IEEE `f64` multiplication.
    Mul,
    /// Floor integer division (returns `#divByZero` atom on 0).
    Div,
    /// Positive-modulus Euclidean remainder (returns `#divByZero` on <= 0).
    Mod,
    /// Exact rational or IEEE `f64` division.
    FDiv,
    /// Numeric negation `-a`.
    Neg,
    /// Absolute value `abs(a)`.
    Abs,
    /// Exponentiation `a ^ b` (exact for `Int`, accurate for `F64 ^ Int`).
    Pow,
    /// Surface equality `==` (IEEE float equality; compares atoms as data).
    Eq,
    /// Surface inequality `!=`.
    Ne,
    /// Surface less-than `<`.
    Lt,
    /// Surface less-than-or-equal `<=`.
    Le,
    /// Surface greater-than `>`.
    Gt,
    /// Surface greater-than-or-equal `>=`.
    Ge,
    /// IEEE 754-2019 `minimum` on numbers and numeric tuples.
    Min,
    /// IEEE 754-2019 `maximum` on numbers and numeric tuples.
    Max,
    /// Boolean negation `!a`.
    Not,
    /// Strict kernel boolean conjunction (evaluates both operands).
    And,
    /// Strict kernel boolean disjunction (evaluates both operands).
    Or,
    /// Bitwise AND on unbounded integers (two's complement).
    BitAnd,
    /// Bitwise OR on unbounded integers.
    BitOr,
    /// Bitwise XOR on unbounded integers.
    BitXor,
    /// Bitwise NOT on unbounded integers (`-x - 1`).
    BitNot,
    /// String concatenation `a ++ b`.
    Concat,
    /// String code-point length.
    StrLen,
    /// Family lookup `f[k]` (`#outOfBounds` on interval domains, `#notFound` otherwise).
    At,
    /// Family membership test `k in f`.
    ContainsKey,
    /// Family cardinality `f.count`.
    Count,
    /// Disjoint keypath union `a ⊎ b`.
    Union,
    /// First value of a family in key order, or `#none`.
    First,
    /// Last value of a family in key order, or `#none`.
    Last,
    /// Lazy prefix `f.take(n)` of the first `n` entries in key order.
    Take,
    /// Lazy suffix `f.drop(n)` skipping the first `n` entries in key order.
    Drop,
    /// Lazy rank slice `f.slice(lo, hi)` keeping ranks in `lo ..< hi`.
    Slice,
    /// Short-circuiting search `f.find(pred)` in key order, or `#none`.
    Find,
    /// Short-circuiting existential `f.any(pred)` in key order.
    Any,
    /// Short-circuiting universal `f.all(pred)` in key order.
    All,
    /// Bijective rank pass `f.orderedValues` onto `0 ..< n`.
    OrderedValues,
    /// Widen grouping `f.group(key_fn)` returning nested `K2 -> (K1 -> V)`.
    Group,
    /// Sum reduction over a family (uses canonical balanced tree for `f64`).
    Sum,
    /// Tuple component projection `t[i]`.
    TupleGet,
    /// Keypath component projection `p[i]` (returns `UnboundKey` if past end).
    PathGet,
    /// Keypath component count.
    PathLen,
    /// Atom tag test `x is #atom`.
    IsAtom,
    /// Refinement check `x.refine(pred)` (returns `x` if true, `#invalid` if false).
    Refine,
}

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
}

/// Flat owning arena of kernel terms with parallel source spans.
///
/// Storing spans in a parallel `Vec<Span>` indexed by [`TermId`] eliminates
/// heap-pointer side tables and keeps every term handle a 4-byte `Copy` ID.
#[derive(Clone, Debug, Default)]
pub struct TermArena {
    terms: Vec<Term>,
    spans: Vec<Span>,
}

impl TermArena {
    /// Creates an empty term arena.
    #[must_use]
    pub const fn new() -> Self {
        Self {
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
