//! Immutable keypath provenance descriptors, content-addressed [`FactAddr`],
//! and opaque diagnostic [`Origin`] metadata for the reference kernel.
//!
//! Enforces the normative rules of Zed's provenance model:
//! - Every coordinate in a [`KeyPath`] is an explicit semantic [`KeyStep`]
//!   (no hidden pointer addresses, hash bucket indices, or insertion counters).
//! - [`FactAddr`] pairs an α-invariant static node [`Digest`] with a dynamic
//!   [`KeyPath`], unifying failure forensics, memoization keys, and deterministic
//!   keypath-prefix sharding / seeded PRNG derivation.
//! - [`Origin`] (`::origin`) is strictly opaque diagnostic metadata (no
//!   `PartialEq`/`Eq`/`Ord`/`Hash`), preventing programs from branching on
//!   provenance while exposing diagnostic inspection via [`Origin::show`].

use std::fmt::Write as _;

use zed_hash::{Digest, Domain, Hasher};
use zed_intern::{Interner, SymId};
use zed_span::Span;

use crate::keypath_hash::{format_value_diag, hash_key_step};
use crate::value::Value;

/// Single semantic coordinate in a [`KeyPath`].
///
/// Every variant represents an explicit program or kernel coordinate — never
/// a hidden pointer address, hash slot, or insertion-order counter.
#[derive(Clone, Debug, PartialEq, Eq, PartialOrd, Ord, Hash)]
pub enum KeyStep {
    /// Collection key `k` from `fam`, `map`, `reindex`, `discard`, or `fix`.
    Key(Value),
    /// Dense positional rank in `0..<n` (arrays, tuples, `.orderedValues`, `.sort`).
    Rank(u64),
    /// Generation frame index `t` (`-1` sentinel or `0, 1, ...` from `gen` / `loop`).
    Gen(i64),
    /// Hierarchical stream wave stamp `(epoch, coords...)`.
    Wave {
        /// Monotone outer wave epoch.
        epoch: u64,
        /// Nested intra-wave coordinates.
        coords: Vec<u64>,
    },
    /// Record field label.
    Field(SymId),
    /// Static call/site rank for ordered output port writes and logs.
    SiteRank(u32),
    /// Explicit `Seq` origin key.
    SeqKey(u64),
}

impl KeyStep {
    /// Formats this coordinate step as a human-readable diagnostic fragment.
    #[must_use]
    pub fn show(&self, interner: &Interner) -> String {
        let mut out = String::new();
        self.write_diag(&mut out, interner);
        out
    }

    pub(crate) fn write_diag(&self, out: &mut String, interner: &Interner) {
        match self {
            Self::Key(v) => format_value_diag(out, v, interner),
            Self::Rank(r) => {
                let _ = write!(out, "@{r}");
            }
            Self::Gen(t) => {
                let _ = write!(out, "gen({t})");
            }
            Self::Wave { epoch, coords } => {
                let _ = write!(out, "wave({epoch}");
                for c in coords {
                    let _ = write!(out, ",{c}");
                }
                out.push(')');
            }
            Self::Field(sym) => {
                out.push('.');
                out.push_str(interner.resolve_or_empty(*sym));
            }
            Self::SiteRank(rank) => {
                let _ = write!(out, "site({rank})");
            }
            Self::SeqKey(seq) => {
                let _ = write!(out, "seq({seq})");
            }
        }
    }
}

/// Immutable sequence of [`KeyStep`] coordinates identifying an element's
/// exact position inside nested collections, loops, records, or calls.
///
/// The empty path `[]` ([`KeyPath::root`]) denotes a top-level scalar or root binding.
#[derive(Clone, Debug, Default, PartialEq, Eq, PartialOrd, Ord, Hash)]
pub struct KeyPath {
    steps: Vec<KeyStep>,
}

impl KeyPath {
    /// Returns the empty top-level keypath `[]`.
    #[must_use]
    pub const fn root() -> Self {
        Self { steps: Vec::new() }
    }

    /// Constructs an immutable keypath from an ordered sequence of [`KeyStep`]s.
    #[must_use]
    pub const fn from_steps(steps: Vec<KeyStep>) -> Self {
        Self { steps }
    }

    /// Constructs a keypath from a kernel [`Value`], flattening [`Value::KeyPath`]
    /// into individual [`KeyStep::Key`] coordinates.
    #[must_use]
    pub fn from_value(value: &Value) -> Self {
        match value {
            Value::KeyPath(parts) => Self {
                steps: parts.iter().cloned().map(KeyStep::Key).collect(),
            },
            other => Self {
                steps: vec![KeyStep::Key(other.clone())],
            },
        }
    }

    /// Converts a keypath consisting solely of [`KeyStep::Key`] steps back into
    /// a kernel [`Value`] (`Value::KeyPath` for length != 1, or the sole key value).
    #[must_use]
    pub fn to_key_value(&self) -> Option<Value> {
        let mut keys = Vec::with_capacity(self.steps.len());
        for step in &self.steps {
            match step {
                KeyStep::Key(v) => keys.push(v.clone()),
                _ => return None,
            }
        }
        if keys.len() == 1 {
            keys.pop()
        } else {
            Some(Value::KeyPath(keys))
        }
    }

    /// Borrows the ordered coordinate steps.
    #[must_use]
    pub fn as_slice(&self) -> &[KeyStep] {
        &self.steps
    }

    /// Returns the nesting depth (number of coordinate steps).
    #[must_use]
    pub fn len(&self) -> usize {
        self.steps.len()
    }

    /// Returns `true` when this is the empty root keypath `[]`.
    #[must_use]
    pub fn is_empty(&self) -> bool {
        self.steps.is_empty()
    }

    /// Returns the innermost coordinate step, if non-empty.
    #[must_use]
    pub fn last(&self) -> Option<&KeyStep> {
        self.steps.last()
    }

    /// Returns a new keypath with `step` appended as the innermost coordinate.
    #[must_use]
    pub fn child(&self, step: KeyStep) -> Self {
        let mut steps = Vec::with_capacity(self.steps.len() + 1);
        steps.extend(self.steps.iter().cloned());
        steps.push(step);
        Self { steps }
    }

    /// Returns a new keypath concatenating `self` followed by `suffix`.
    #[must_use]
    pub fn concat(&self, suffix: &Self) -> Self {
        let mut steps = Vec::with_capacity(self.steps.len() + suffix.steps.len());
        steps.extend(self.steps.iter().cloned());
        steps.extend(suffix.steps.iter().cloned());
        Self { steps }
    }

    /// Returns the immediate parent keypath (dropping the innermost step), or `None` if root.
    #[must_use]
    pub fn parent(&self) -> Option<Self> {
        if self.steps.is_empty() {
            return None;
        }
        Some(Self {
            steps: self.steps[..self.steps.len() - 1].to_vec(),
        })
    }

    /// Returns the prefix containing at most `prefix_len` leading steps.
    #[must_use]
    pub fn prefix(&self, prefix_len: usize) -> Self {
        let keep = prefix_len.min(self.steps.len());
        Self {
            steps: self.steps[..keep].to_vec(),
        }
    }

    /// Returns `true` iff `self` begins with `prefix`.
    #[must_use]
    pub fn starts_with(&self, prefix: &Self) -> bool {
        self.steps.starts_with(&prefix.steps)
    }

    /// Strips a leading `prefix`, returning the remaining inner suffix if matched.
    #[must_use]
    pub fn strip_prefix(&self, prefix: &Self) -> Option<Self> {
        let rest = self.steps.strip_prefix(prefix.steps.as_slice())?;
        Some(Self {
            steps: rest.to_vec(),
        })
    }

    /// Legal remap **Widen** move: prepends derived outer key `outer` while
    /// preserving the entire source keypath as the inner residue (`k -> (outer, k)`).
    #[must_use]
    pub fn widen(&self, outer: KeyStep) -> Self {
        let mut steps = Vec::with_capacity(self.steps.len() + 1);
        steps.push(outer);
        steps.extend(self.steps.iter().cloned());
        Self { steps }
    }

    /// Legal remap **Repack** move: permutes coordinates by bijection `perm`
    /// where output position `i` receives `self[perm[i]]`.
    ///
    /// Returns `None` if `perm` is not a strict bijection over `0..self.len()`.
    #[must_use]
    pub fn repack(&self, perm: &[usize]) -> Option<Self> {
        let n = self.steps.len();
        if perm.len() != n {
            return None;
        }
        let mut seen = vec![false; n];
        let mut steps = Vec::with_capacity(n);
        for &src in perm {
            let slot = seen.get_mut(src)?;
            if *slot {
                return None;
            }
            *slot = true;
            steps.push(self.steps[src].clone());
        }
        Some(Self { steps })
    }

    /// Legal remap **Truncate** move: keeps the outer `keep_levels` coordinates,
    /// dropping inner coordinates (valid under cardinality `<= 1` or explicit `fold`).
    #[must_use]
    pub fn truncate(&self, keep_levels: usize) -> Self {
        self.prefix(keep_levels)
    }

    /// Computes the canonical, interner-independent BLAKE3-256 digest of this keypath.
    #[must_use]
    pub fn digest(&self, interner: &Interner) -> Digest {
        let mut h = Hasher::new(Domain::Value);
        h.write_tag(0xA1);
        h.write_u64(self.steps.len() as u64);
        for step in &self.steps {
            hash_key_step(&mut h, step, interner);
        }
        h.finish()
    }

    /// Assigns a deterministic shard index in `0..shard_count` using only the
    /// first `prefix_len` coordinates (yielding identical partitioning across core counts).
    ///
    /// Returns `0` when `shard_count == 0`.
    #[must_use]
    pub fn shard_for_prefix(
        &self,
        prefix_len: usize,
        shard_count: u64,
        interner: &Interner,
    ) -> u64 {
        if shard_count == 0 {
            return 0;
        }
        let d = self.prefix(prefix_len).digest(interner);
        let b = d.as_bytes();
        let raw = u64::from_le_bytes([b[0], b[1], b[2], b[3], b[4], b[5], b[6], b[7]]);
        raw % shard_count
    }

    /// Derives a schedule-independent deterministic PRNG seed from `(base_seed, self)`.
    #[must_use]
    pub fn derive_prng_seed(&self, base_seed: Digest, interner: &Interner) -> Digest {
        let mut h = Hasher::new(Domain::Value);
        h.write_tag(0xA2);
        h.write_digest(base_seed);
        h.write_digest(self.digest(interner));
        h.finish()
    }

    /// Formats this keypath in canonical diagnostic notation (`[]`, `[42, .x]`).
    #[must_use]
    pub fn show(&self, interner: &Interner) -> String {
        let mut out = String::from("[");
        for (idx, step) in self.steps.iter().enumerate() {
            if idx > 0 {
                out.push_str(", ");
            }
            step.write_diag(&mut out, interner);
        }
        out.push(']');
        out
    }
}

/// Content-addressed fact identity pairing a static node digest with a dynamic [`KeyPath`].
///
/// `FactAddr = (static_node_addr, dynamic_keypath)` uniquely identifies every
/// computed entry across failure forensics, incremental `@memoized` / DBSP caches,
/// and deterministic parallel execution.
#[derive(Clone, Debug, PartialEq, Eq, PartialOrd, Ord, Hash)]
pub struct FactAddr {
    /// α-invariant BLAKE3 content address of the defining kernel/ZIR node.
    pub static_node_addr: Digest,
    /// Dynamic runtime keypath of the computed entry.
    pub dynamic_keypath: KeyPath,
}

impl FactAddr {
    /// Constructs a [`FactAddr`] from `(static_node_addr, dynamic_keypath)`.
    #[must_use]
    pub const fn new(static_node_addr: Digest, dynamic_keypath: KeyPath) -> Self {
        Self {
            static_node_addr,
            dynamic_keypath,
        }
    }

    /// Constructs a root-level [`FactAddr`] with empty keypath `[]`.
    #[must_use]
    pub const fn root(static_node_addr: Digest) -> Self {
        Self {
            static_node_addr,
            dynamic_keypath: KeyPath::root(),
        }
    }

    /// Derives a child [`FactAddr`] beneath the same static node at `step`.
    #[must_use]
    pub fn child(&self, step: KeyStep) -> Self {
        Self {
            static_node_addr: self.static_node_addr,
            dynamic_keypath: self.dynamic_keypath.child(step),
        }
    }

    /// Computes the canonical BLAKE3-256 cache digest of `(static_node_addr, dynamic_keypath)`.
    #[must_use]
    pub fn digest(&self, interner: &Interner) -> Digest {
        let mut h = Hasher::new(Domain::Value);
        h.write_tag(0xA3);
        h.write_digest(self.static_node_addr);
        h.write_digest(self.dynamic_keypath.digest(interner));
        h.finish()
    }

    /// Formats this fact address for diagnostics (`"<short-hex>@[...]"`).
    #[must_use]
    pub fn show(&self, interner: &Interner) -> String {
        let hex = self.static_node_addr.to_hex();
        let short = &hex[..12];
        format!("{short}@{}", self.dynamic_keypath.show(interner))
    }
}

/// Provenance construction kind recorded inside opaque [`Origin`] diagnostics.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum OriginKind {
    /// Top-level root evaluation result.
    Root,
    /// Entry evaluated by a `fam` generator.
    FamEntry,
    /// Entry transformed by identity-key `map`.
    MapEntry,
    /// Entry remapped by key-transforming `reindex`.
    ReindexEntry,
    /// Entry preserved through a `discard` selector.
    DiscardEntry,
    /// Frame produced by a `gen` generation loop.
    GenFrame,
    /// Result produced by a `fold` fan-in reduction.
    FoldResult,
    /// Entry solved inside a definedness `fix` region.
    FixEntry,
    /// Loose `#atom` failure captured for forensics.
    FailureAtom,
}

impl OriginKind {
    /// Returns a concise diagnostic label for this provenance kind.
    #[must_use]
    pub const fn label(self) -> &'static str {
        match self {
            Self::Root => "root",
            Self::FamEntry => "fam",
            Self::MapEntry => "map",
            Self::ReindexEntry => "reindex",
            Self::DiscardEntry => "discard",
            Self::GenFrame => "gen",
            Self::FoldResult => "fold",
            Self::FixEntry => "fix",
            Self::FailureAtom => "failure",
        }
    }
}

/// Opaque diagnostic provenance metadata (`v::origin`).
///
/// Intentionally does **not** implement `PartialEq`, `Eq`, `PartialOrd`, `Ord`,
/// or `Hash`, and keeps all fields private so user programs cannot semantically
/// branch or pattern-match on `::origin` (preserving referential transparency).
/// Diagnostic tooling inspects provenance via [`Origin::show`], [`Origin::keypath`],
/// [`Origin::fact_addr`], and [`Origin::span`].
#[derive(Clone, Debug)]
pub struct Origin {
    fact_addr: FactAddr,
    span: Span,
    source_path: Option<KeyPath>,
    kind: OriginKind,
}

impl Origin {
    /// Constructs a new opaque [`Origin`] diagnostic record.
    #[must_use]
    pub const fn new(
        fact_addr: FactAddr,
        span: Span,
        source_path: Option<KeyPath>,
        kind: OriginKind,
    ) -> Self {
        Self {
            fact_addr,
            span,
            source_path,
            kind,
        }
    }

    /// Returns the entry's dynamic [`KeyPath`] (`v::keypath`).
    #[must_use]
    pub const fn keypath(&self) -> &KeyPath {
        &self.fact_addr.dynamic_keypath
    }

    /// Returns the entry's [`FactAddr`].
    #[must_use]
    pub const fn fact_addr(&self) -> &FactAddr {
        &self.fact_addr
    }

    /// Returns the source [`Span`] associated with this provenance site.
    #[must_use]
    pub const fn span(&self) -> Span {
        self.span
    }

    /// Returns the immediate upstream source [`KeyPath`], if derived from another keypath.
    #[must_use]
    pub const fn source_keypath(&self) -> Option<&KeyPath> {
        self.source_path.as_ref()
    }

    /// Returns the provenance [`OriginKind`].
    #[must_use]
    pub const fn kind(&self) -> OriginKind {
        self.kind
    }

    /// Formats `v::origin.show` as a build-dependent diagnostic string.
    #[must_use]
    pub fn show(&self, interner: &Interner) -> String {
        let mut out = format!("{}:{}", self.kind.label(), self.fact_addr.show(interner));
        if let Some(src) = &self.source_path {
            let _ = write!(out, "<-{}", src.show(interner));
        }
        out
    }
}
