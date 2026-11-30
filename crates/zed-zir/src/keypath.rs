//! Immutable keypath provenance descriptors and content-addressed fact addresses for ZIR.
//!
//! Every keypath step is strictly value-domain or deterministic structural metadata
//! (collection keys, ranks, generator steps, wave coordinates, record fields, site ranks,
//! and sequence keys). Pointers, hash slots, and hidden mutable counters never appear.

use std::fmt::Write as _;

use zed_hash::{Digest, Domain, Hasher};
use zed_intern::{Interner, SymId};
use zed_span::Span;

use crate::facts::FactAddress;
use crate::ir::{ConstVal, ValueId};
use crate::keypath_hash::{hash_key_step, write_const_diag};

const TAG_STATIC_KEYPATH: u8 = 0x61;
const TAG_STATIC_FACT_ADDR: u8 = 0x62;

/// Single immutable structural coordinate in a ZIR [`KeyPath`].
#[derive(Clone, Debug, PartialEq, Eq)]
pub enum KeyStep {
    /// Constant collection key literal (e.g. map key or constant index).
    ConstKey(ConstVal),
    /// Dynamic SSA value supplying a collection key (must lexically dominate the annotated value).
    DynamicKey(ValueId),
    /// Positional rank inside a tuple, array, or positional sequence.
    Rank(u64),
    /// Generator step index produced by a `gen` recurrence.
    Gen(i64),
    /// Multi-axis wave or fixed-point convergence coordinate.
    Wave {
        /// Monotonic wave epoch.
        epoch: u64,
        /// Axis coordinates within the wave.
        coords: Vec<u64>,
    },
    /// Record field step (hashed via interned UTF-8 text, never raw `SymId`).
    Field(SymId),
    /// Static lowering or call-site rank distinguishing siblings at the same node.
    SiteRank(u32),
    /// Ordered sequence element key step.
    SeqKey(u64),
}

impl KeyStep {
    /// Returns the referenced SSA [`ValueId`] if this step is [`KeyStep::DynamicKey`].
    #[must_use]
    pub const fn dynamic_value(&self) -> Option<ValueId> {
        match self {
            Self::DynamicKey(vid) => Some(*vid),
            Self::ConstKey(_)
            | Self::Rank(_)
            | Self::Gen(_)
            | Self::Wave { .. }
            | Self::Field(_)
            | Self::SiteRank(_)
            | Self::SeqKey(_) => None,
        }
    }

    /// Formats this step for human-readable diagnostics using `interner`.
    #[must_use]
    pub fn show(&self, interner: &Interner) -> String {
        let mut out = String::new();
        self.write_diag(&mut out, interner);
        out
    }

    pub(crate) fn write_diag(&self, out: &mut String, interner: &Interner) {
        match self {
            Self::ConstKey(val) => {
                out.push_str("key:");
                write_const_diag(out, val, interner);
            }
            Self::DynamicKey(vid) => {
                let _ = write!(out, "dyn:v{}", vid.0);
            }
            Self::Rank(rank) => {
                let _ = write!(out, "@{rank}");
            }
            Self::Gen(step) => {
                let _ = write!(out, "gen:{step}");
            }
            Self::Wave { epoch, coords } => {
                let _ = write!(out, "wave:{epoch}[");
                for (i, c) in coords.iter().enumerate() {
                    if i > 0 {
                        out.push(',');
                    }
                    let _ = write!(out, "{c}");
                }
                out.push(']');
            }
            Self::Field(sym) => {
                out.push('.');
                out.push_str(interner.resolve_or_empty(*sym));
            }
            Self::SiteRank(rank) => {
                let _ = write!(out, "site:{rank}");
            }
            Self::SeqKey(idx) => {
                let _ = write!(out, "seq:{idx}");
            }
        }
    }
}

/// Immutable sequence of [`KeyStep`]s describing where an SSA value sits in keypath space.
#[derive(Clone, Debug, Default, PartialEq, Eq)]
pub struct KeyPath {
    steps: Vec<KeyStep>,
}

impl KeyPath {
    /// Returns the empty root keypath (`/`).
    #[must_use]
    pub const fn root() -> Self {
        Self { steps: Vec::new() }
    }

    /// Constructs a keypath from an owned sequence of steps.
    #[must_use]
    pub const fn from_steps(steps: Vec<KeyStep>) -> Self {
        Self { steps }
    }

    /// Borrows the underlying step slice.
    #[must_use]
    pub fn as_slice(&self) -> &[KeyStep] {
        &self.steps
    }

    /// Returns the number of steps in this keypath.
    #[must_use]
    pub fn len(&self) -> usize {
        self.steps.len()
    }

    /// Returns `true` when this keypath is the empty root path.
    #[must_use]
    pub fn is_empty(&self) -> bool {
        self.steps.is_empty()
    }

    /// Returns the deepest step in this keypath, or `None` for the root path.
    #[must_use]
    pub fn last(&self) -> Option<&KeyStep> {
        self.steps.last()
    }

    /// Returns a new keypath formed by appending `step`.
    #[must_use]
    pub fn child(&self, step: KeyStep) -> Self {
        let mut steps = Vec::with_capacity(self.steps.len() + 1);
        steps.extend(self.steps.iter().cloned());
        steps.push(step);
        Self { steps }
    }

    /// Returns a new keypath formed by concatenating `suffix` onto `self`.
    #[must_use]
    pub fn concat(&self, suffix: &Self) -> Self {
        let mut steps = Vec::with_capacity(self.steps.len() + suffix.steps.len());
        steps.extend(self.steps.iter().cloned());
        steps.extend(suffix.steps.iter().cloned());
        Self { steps }
    }

    /// Returns the parent keypath with the final step removed, or `None` at root.
    #[must_use]
    pub fn parent(&self) -> Option<Self> {
        if self.steps.is_empty() {
            return None;
        }
        Some(Self {
            steps: self.steps[..self.steps.len() - 1].to_vec(),
        })
    }

    /// Returns the prefix containing at most `depth` leading steps.
    #[must_use]
    pub fn prefix(&self, depth: usize) -> Self {
        let end = depth.min(self.steps.len());
        Self {
            steps: self.steps[..end].to_vec(),
        }
    }

    /// Returns `true` when `prefix` is a leading prefix of `self`.
    #[must_use]
    pub fn starts_with(&self, prefix: &Self) -> bool {
        self.steps.starts_with(&prefix.steps)
    }

    /// Strips a leading `prefix`, returning the relative remainder if matched.
    #[must_use]
    pub fn strip_prefix(&self, prefix: &Self) -> Option<Self> {
        self.steps
            .strip_prefix(prefix.steps.as_slice())
            .map(|rest| Self {
                steps: rest.to_vec(),
            })
    }

    /// Structural widen move: prepends derived outer key `outer` while preserving
    /// the entire source keypath as the inner residue (`k -> (outer, k)`).
    #[must_use]
    pub fn widen(&self, outer: KeyStep) -> Self {
        let mut steps = Vec::with_capacity(self.steps.len() + 1);
        steps.push(outer);
        steps.extend(self.steps.iter().cloned());
        Self { steps }
    }

    /// Structural repack move: permutes steps according to bijection `perm`.
    ///
    /// Returns `None` if `perm.len() != self.len()` or `perm` is not a bijection on `0..self.len()`.
    #[must_use]
    pub fn repack(&self, perm: &[u32]) -> Option<Self> {
        if perm.len() != self.steps.len() || !LineageTransform::is_valid_bijection(perm) {
            return None;
        }
        let mut steps = Vec::with_capacity(self.steps.len());
        for &src_idx in perm {
            steps.push(self.steps[src_idx as usize].clone());
        }
        Some(Self { steps })
    }

    /// Structural truncate move: retains only the leading `kept_levels` steps.
    #[must_use]
    pub fn truncate(&self, kept_levels: usize) -> Self {
        self.prefix(kept_levels)
    }

    /// Returns `true` if any step references a dynamic SSA [`ValueId`].
    #[must_use]
    pub fn has_dynamic_steps(&self) -> bool {
        self.steps.iter().any(|s| s.dynamic_value().is_some())
    }

    /// Computes a deterministic BLAKE3 digest for a fully static keypath.
    ///
    /// Returns `None` when any step is [`KeyStep::DynamicKey`], because dynamic steps
    /// require enclosing module value digests for α-invariant addressing.
    #[must_use]
    pub fn static_digest(&self, interner: &Interner) -> Option<Digest> {
        let mut h = Hasher::new(Domain::Zir);
        h.write_tag(TAG_STATIC_KEYPATH);
        h.write_u64(self.steps.len() as u64);
        for step in &self.steps {
            hash_key_step(&mut h, step, interner, |_, _| Err(())).ok()?;
        }
        Some(h.finish())
    }

    /// Formats this keypath for diagnostic output (e.g. `/` or `/key:1/@0/.x`).
    #[must_use]
    pub fn show(&self, interner: &Interner) -> String {
        if self.steps.is_empty() {
            return String::from("/");
        }
        let mut out = String::new();
        for step in &self.steps {
            out.push('/');
            step.write_diag(&mut out, interner);
        }
        out
    }
}

/// Content-addressed ZIR fact address pairing an α-invariant static node digest with a [`KeyPath`].
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct FactAddr {
    /// α-invariant BLAKE3 digest of the defining ZIR value or node.
    pub static_node_addr: Digest,
    /// Dynamic or static keypath coordinate at that defining node.
    pub dynamic_keypath: KeyPath,
}

impl FactAddr {
    /// Constructs a [`FactAddr`] from a static BLAKE3 digest and keypath.
    #[must_use]
    pub const fn new(static_node_addr: Digest, dynamic_keypath: KeyPath) -> Self {
        Self {
            static_node_addr,
            dynamic_keypath,
        }
    }

    /// Constructs a [`FactAddr`] from an existing [`FactAddress`] and keypath.
    #[must_use]
    pub const fn from_address(addr: FactAddress, dynamic_keypath: KeyPath) -> Self {
        Self {
            static_node_addr: addr.0,
            dynamic_keypath,
        }
    }

    /// Returns the static node portion as a compact [`FactAddress`].
    #[must_use]
    pub const fn static_address(&self) -> FactAddress {
        FactAddress(self.static_node_addr)
    }

    /// Computes a combined BLAKE3 digest when `dynamic_keypath` has no dynamic SSA steps.
    #[must_use]
    pub fn digest(&self, interner: &Interner) -> Option<Digest> {
        let kp_digest = self.dynamic_keypath.static_digest(interner)?;
        let mut h = Hasher::new(Domain::Zir);
        h.write_tag(TAG_STATIC_FACT_ADDR);
        h.write_digest(self.static_node_addr);
        h.write_digest(kp_digest);
        Some(h.finish())
    }

    /// Formats this fact address for diagnostic display.
    #[must_use]
    pub fn show(&self, interner: &Interner) -> String {
        let hex = self.static_node_addr.to_hex();
        let short = hex.get(..16).unwrap_or(&hex);
        format!("zir:{short}{}", self.dynamic_keypath.show(interner))
    }
}

/// Diagnostic origin descriptor carried on [`ValueKeyPath`].
///
/// Preserved losslessly by text and binary codecs and excluded completely from
/// α-invariant BLAKE3 content addressing.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct OriginDescriptor {
    label: Option<SymId>,
    span: Span,
}

impl OriginDescriptor {
    /// Creates an origin descriptor with an optional diagnostic label and source span.
    #[must_use]
    pub const fn new(label: Option<SymId>, span: Span) -> Self {
        Self { label, span }
    }

    /// Creates a synthetic origin descriptor with no label and a synthetic span.
    #[must_use]
    pub const fn synthetic() -> Self {
        Self {
            label: None,
            span: Span::synthetic(),
        }
    }

    /// Creates an unlabeled origin descriptor at `span`.
    #[must_use]
    pub const fn with_span(span: Span) -> Self {
        Self { label: None, span }
    }

    /// Returns the optional diagnostic label symbol.
    #[must_use]
    pub const fn label(self) -> Option<SymId> {
        self.label
    }

    /// Returns the source [`Span`].
    #[must_use]
    pub const fn span(self) -> Span {
        self.span
    }

    /// Formats this origin descriptor for human-readable diagnostics.
    #[must_use]
    pub fn show(self, interner: &Interner) -> String {
        let label = self
            .label
            .map_or("<unnamed>", |s| interner.resolve_or_empty(s));
        if self.span.is_synthetic() {
            format!("{label}@synthetic")
        } else {
            format!(
                "{label}@f{}:{}..{}",
                self.span.file.0, self.span.start.0, self.span.end.0
            )
        }
    }
}

impl Default for OriginDescriptor {
    fn default() -> Self {
        Self::synthetic()
    }
}

/// Structural lineage transformation relating a derived ZIR value to its source.
#[derive(Clone, Debug, PartialEq, Eq)]
pub enum LineageTransform {
    /// Root producer with no upstream provenance source.
    Root,
    /// Value preserves its upstream keypath coordinate (e.g. `map`, `discard`).
    Preserve,
    /// Value widens its upstream keypath by appending a new key level.
    Widen,
    /// Value permutes keypath levels by a bijection over `0..perm.len()`.
    Repack(Vec<u32>),
    /// Value projects/truncates its upstream keypath to `kept_levels` (e.g. `fold`).
    Truncate {
        /// Number of leading keypath levels preserved.
        kept_levels: u32,
    },
    /// Value advances a generator recurrence by one step.
    GenStep,
}

impl LineageTransform {
    /// Returns `true` when `perm` is a strict bijection over `0..perm.len()`.
    #[must_use]
    pub fn is_valid_bijection(perm: &[u32]) -> bool {
        let n = perm.len();
        let mut seen = vec![false; n];
        for &idx in perm {
            let slot = idx as usize;
            if slot >= n || seen[slot] {
                return false;
            }
            seen[slot] = true;
        }
        true
    }
}

/// Optional keypath and lineage attachment bound to one SSA [`ValueId`] in a [`crate::ZirModule`].
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct ValueKeyPath {
    /// Annotated SSA value.
    pub value: ValueId,
    /// Optional upstream SSA value from which this value derives.
    pub source: Option<ValueId>,
    /// Structural lineage move linking `source` to `value`.
    pub transform: LineageTransform,
    /// Keypath coordinate associated with `value`.
    pub keypath: KeyPath,
    /// Diagnostic origin metadata (excluded from operational α-hashing).
    pub origin: OriginDescriptor,
}

impl ValueKeyPath {
    /// Constructs a root keypath attachment with no upstream source.
    #[must_use]
    pub const fn root(value: ValueId, keypath: KeyPath, origin: OriginDescriptor) -> Self {
        Self {
            value,
            source: None,
            transform: LineageTransform::Root,
            keypath,
            origin,
        }
    }

    /// Constructs a derived keypath attachment referencing upstream `source`.
    #[must_use]
    pub const fn derived(
        value: ValueId,
        source: ValueId,
        transform: LineageTransform,
        keypath: KeyPath,
        origin: OriginDescriptor,
    ) -> Self {
        Self {
            value,
            source: Some(source),
            transform,
            keypath,
            origin,
        }
    }
}
