//! Canonical `OrderRelation` / `SeqOrderFact` complete bounded lattice and
//! interner-independent framed BLAKE3 digests (`R3-02b2`).
//!
//! Lattice ordering (`a <= b` means `a` is at least as precise as `b`):
//! `Trivial <= Ordered { strict: true, stable: true } <= Ordered { strict: false, stable: true }`
//! `<= Ordered { strict: false, stable: false } <= Unknown`.

use zed_hash::{ContentAddress, Domain, Hasher};

const KEY_HASH_TAG: &str = "zed.order.key.v1";
const FACT_HASH_TAG: &str = "zed.order.fact.v1";

/// Direction of a total key order relation (`asc` or `desc`).
#[derive(Clone, Copy, Debug, PartialEq, Eq, PartialOrd, Ord, Hash)]
pub enum OrderDir {
    /// Non-decreasing (or strictly increasing when `strict == true`).
    Asc,
    /// Non-increasing (or strictly decreasing when `strict == true`).
    Desc,
}

impl OrderDir {
    /// Returns the opposite ordering direction (`Asc <-> Desc`).
    #[must_use]
    pub const fn flip(self) -> Self {
        match self {
            Self::Asc => Self::Desc,
            Self::Desc => Self::Asc,
        }
    }

    /// Returns the canonical lowercase spelling (`"asc"` or `"desc"`).
    #[must_use]
    pub const fn as_str(self) -> &'static str {
        match self {
            Self::Asc => "asc",
            Self::Desc => "desc",
        }
    }

    pub(crate) const fn hash_tag(self) -> u8 {
        match self {
            Self::Asc => 1,
            Self::Desc => 2,
        }
    }
}

/// Canonical, alpha-equivalent, interner-independent identifier for an order
/// key extractor (e.g., `x -> x`, `x -> x.userId`, `x -> 2 * x + 1`).
#[derive(Clone, Debug, PartialEq, Eq, PartialOrd, Ord, Hash)]
pub struct OrderKeyId {
    /// Canonical structural description invariant to lambda binder names and `SymId` slots.
    pub canonical: String,
    /// Framed BLAKE3-256 digest (`Domain::Cert`) of [`Self::canonical`].
    pub digest: ContentAddress,
}

impl OrderKeyId {
    /// Builds a canonical key ID from its normalized structural description.
    #[must_use]
    pub fn from_canonical(canonical: impl Into<String>) -> Self {
        let canonical = canonical.into();
        let digest = hash_order_key(&canonical);
        Self { canonical, digest }
    }

    /// Canonical identity key (`x -> x`).
    #[must_use]
    pub fn identity() -> Self {
        Self::from_canonical("id")
    }

    /// Canonical dotted record/struct field projection (`x -> x.a.b`).
    #[must_use]
    pub fn field_path(segments: &[&str]) -> Self {
        if segments.is_empty() {
            Self::identity()
        } else {
            Self::from_canonical(format!("field:{}", segments.join(".")))
        }
    }

    /// Canonical tuple index projection chain (`x -> x[0][1]`).
    #[must_use]
    pub fn tuple_index(indices: &[usize]) -> Self {
        if indices.is_empty() {
            Self::identity()
        } else {
            let joined = indices
                .iter()
                .map(usize::to_string)
                .collect::<Vec<_>>()
                .join(".");
            Self::from_canonical(format!("tuple_idx:{joined}"))
        }
    }

    /// Canonical named key-extractor function (`sortBy(score)`).
    #[must_use]
    pub fn named_fn(name: &str) -> Self {
        Self::from_canonical(format!("fn:{name}"))
    }

    /// Canonical composite lexicographic tuple key (`(k1, k2, ...)`).
    #[must_use]
    pub fn tuple_composite(parts: &[Self]) -> Self {
        let joined = parts
            .iter()
            .map(|p| p.canonical.as_str())
            .collect::<Vec<_>>()
            .join(",");
        Self::from_canonical(format!("tuple:({joined})"))
    }

    /// Canonical chunk-representative key for the outer sequence of chunks
    /// produced by `chunkBy(inner)`.
    #[must_use]
    pub fn chunk_key(inner: &Self) -> Self {
        Self::from_canonical(format!("chunk({})", inner.canonical))
    }

    /// Returns `true` iff this key is the bare identity projection (`x -> x`).
    #[must_use]
    pub fn is_identity(&self) -> bool {
        self.canonical == "id"
    }

    /// Extracts the field path segments if this key is a `field:a.b` projection.
    #[must_use]
    pub fn as_field_path(&self) -> Option<Vec<&str>> {
        self.canonical
            .strip_prefix("field:")
            .map(|rest| rest.split('.').collect())
    }

    /// Renders a human-readable surface lambda hint for diagnostics and repairs.
    #[must_use]
    pub fn surface_lambda_hint(&self) -> String {
        if self.is_identity() {
            return "x -> x".to_owned();
        }
        if let Some(rest) = self.canonical.strip_prefix("field:") {
            return format!("x -> x.{rest}");
        }
        if let Some(rest) = self.canonical.strip_prefix("fn:") {
            return rest.split('#').next().unwrap_or(rest).to_owned();
        }
        if let Some(rest) = self.canonical.strip_prefix("tuple_idx:") {
            let mut out = String::from("x");
            for seg in rest.split('.') {
                out.push('[');
                out.push_str(seg);
                out.push(']');
            }
            return format!("x -> {out}");
        }
        "x -> x".to_owned()
    }

    /// Verifies that [`Self::digest`] matches [`Self::canonical`].
    #[must_use]
    pub fn verify_digest(&self) -> bool {
        hash_order_key(&self.canonical) == self.digest
    }
}

/// Static ordering relation proven on a sequence or ordered collection level.
#[derive(Clone, Debug, PartialEq, Eq, Hash)]
pub struct OrderRelation {
    /// Canonical key projection under which elements are ordered.
    pub key_id: OrderKeyId,
    /// Ordering direction (`Asc` or `Desc`).
    pub dir: OrderDir,
    /// `true` when adjacent keys are strictly ordered (`k_i < k_{i+1}` / `k_i > k_{i+1}`,
    /// proving pairwise distinct keys).
    pub strict: bool,
    /// `true` when equal-key ties preserve source order (Zed Sort Stability Theorem).
    pub stable: bool,
}

impl OrderRelation {
    /// Constructs an [`OrderRelation`].
    #[must_use]
    pub const fn new(key_id: OrderKeyId, dir: OrderDir, strict: bool, stable: bool) -> Self {
        Self {
            key_id,
            dir,
            strict,
            stable,
        }
    }

    /// Constructs a strictly ascending, stably ordered relation on `key_id`.
    #[must_use]
    pub const fn strict_asc(key_id: OrderKeyId) -> Self {
        Self::new(key_id, OrderDir::Asc, true, true)
    }

    /// Constructs a strictly descending, stably ordered relation on `key_id`.
    #[must_use]
    pub const fn strict_desc(key_id: OrderKeyId) -> Self {
        Self::new(key_id, OrderDir::Desc, true, true)
    }

    /// Constructs a non-strict ascending, stably ordered relation on `key_id`.
    #[must_use]
    pub const fn stable_asc(key_id: OrderKeyId) -> Self {
        Self::new(key_id, OrderDir::Asc, false, true)
    }

    /// Constructs a non-strict descending, stably ordered relation on `key_id`.
    #[must_use]
    pub const fn stable_desc(key_id: OrderKeyId) -> Self {
        Self::new(key_id, OrderDir::Desc, false, true)
    }

    /// Returns the order relation obtained after reversing the sequence.
    ///
    /// Reversing flips `dir` and preserves `strict`, while preserving `stable`
    /// only when `strict` holds (no equal-key ties can be inverted).
    #[must_use]
    pub fn reversed(&self) -> Self {
        Self {
            key_id: self.key_id.clone(),
            dir: self.dir.flip(),
            strict: self.strict,
            stable: self.strict,
        }
    }

    /// Partial order on relations: `self <= other` iff every runtime sequence
    /// satisfying `self` also satisfies `other`.
    #[must_use]
    pub fn le(&self, other: &Self) -> bool {
        self.key_id == other.key_id
            && self.dir == other.dir
            && (self.strict || !other.strict)
            && (self.stable || !other.stable)
    }

    /// Formats a concise human-readable description for diagnostics and rationales.
    #[must_use]
    pub fn describe(&self) -> String {
        let strictness = if self.strict { "strict " } else { "" };
        let stability = if self.stable { ", stable" } else { "" };
        format!(
            "{strictness}{} by `{}`{stability}",
            self.dir.as_str(),
            self.key_id.canonical
        )
    }
}

/// Complete bounded lattice tracking static sequence ordering knowledge.
#[derive(Clone, Debug, Default, PartialEq, Eq, Hash)]
pub enum SeqOrderFact {
    /// Lattice bottom: statically proved empty or singleton (`len <= 1`),
    /// vacuously satisfying every [`OrderRelation`].
    Trivial,
    /// Statically proved ordered under a concrete [`OrderRelation`].
    Ordered(OrderRelation),
    /// Lattice top: no static ordering guarantee.
    #[default]
    Unknown,
}

impl SeqOrderFact {
    /// Returns lattice top (`Unknown`).
    #[must_use]
    pub const fn top() -> Self {
        Self::Unknown
    }

    /// Returns lattice bottom (`Trivial`, `len <= 1`).
    #[must_use]
    pub const fn bottom() -> Self {
        Self::Trivial
    }

    /// Convenience constructor for [`Self::Ordered`].
    #[must_use]
    pub const fn ordered(key_id: OrderKeyId, dir: OrderDir, strict: bool, stable: bool) -> Self {
        Self::Ordered(OrderRelation::new(key_id, dir, strict, stable))
    }

    /// Returns `true` iff this fact is [`Self::Trivial`].
    #[must_use]
    pub const fn is_trivial(&self) -> bool {
        matches!(self, Self::Trivial)
    }

    /// Returns `true` iff this fact is [`Self::Unknown`].
    #[must_use]
    pub const fn is_unknown(&self) -> bool {
        matches!(self, Self::Unknown)
    }

    /// Returns the inner [`OrderRelation`] when [`Self::Ordered`].
    #[must_use]
    pub const fn relation(&self) -> Option<&OrderRelation> {
        match self {
            Self::Ordered(rel) => Some(rel),
            Self::Trivial | Self::Unknown => None,
        }
    }

    /// Lattice partial order (`self <= other` iff `self` is at least as precise as `other`).
    #[must_use]
    pub fn le(&self, other: &Self) -> bool {
        match (self, other) {
            (Self::Trivial, _) | (_, Self::Unknown) => true,
            (Self::Ordered(a), Self::Ordered(b)) => a.le(b),
            (Self::Unknown, Self::Trivial | Self::Ordered(_))
            | (Self::Ordered(_), Self::Trivial) => false,
        }
    }

    /// Least upper bound (`join`) across control-flow branches (`if` / `match` / `else`).
    #[must_use]
    pub fn join(&self, other: &Self) -> Self {
        match (self, other) {
            (Self::Trivial, x) | (x, Self::Trivial) => x.clone(),
            (Self::Unknown, _) | (_, Self::Unknown) => Self::Unknown,
            (Self::Ordered(a), Self::Ordered(b)) => {
                if a.key_id == b.key_id && a.dir == b.dir {
                    Self::Ordered(OrderRelation {
                        key_id: a.key_id.clone(),
                        dir: a.dir,
                        strict: a.strict && b.strict,
                        stable: a.stable && b.stable,
                    })
                } else {
                    Self::Unknown
                }
            }
        }
    }

    /// Greatest lower bound (`meet`) combining two static order facts on the same sequence.
    #[must_use]
    pub fn meet(&self, other: &Self) -> Self {
        match (self, other) {
            (Self::Unknown, x) | (x, Self::Unknown) => x.clone(),
            (Self::Trivial, _) | (_, Self::Trivial) => Self::Trivial,
            (Self::Ordered(a), Self::Ordered(b)) => {
                if a.key_id == b.key_id && a.dir == b.dir {
                    Self::Ordered(OrderRelation {
                        key_id: a.key_id.clone(),
                        dir: a.dir,
                        strict: a.strict || b.strict,
                        stable: a.stable || b.stable,
                    })
                } else {
                    Self::Trivial
                }
            }
        }
    }

    /// Transfer rule for `reverse` / `rev`: flips direction and preserves strictness.
    #[must_use]
    pub fn reverse(&self) -> Self {
        match self {
            Self::Trivial => Self::Trivial,
            Self::Unknown => Self::Unknown,
            Self::Ordered(rel) => Self::Ordered(rel.reversed()),
        }
    }

    /// Transfer rule for subsequence-extracting operations (`where`, `filter`,
    /// `take`, `drop`, `slice`, `sliceByKey`): preserves exact key, direction,
    /// strictness, and stability.
    #[must_use]
    pub fn preserve_subsequence(&self) -> Self {
        self.clone()
    }

    /// Refines `self` to [`Self::Trivial`] when static length bounds prove `len <= 1`.
    #[must_use]
    pub fn refine_trivial(self, is_len_le_one: bool) -> Self {
        if is_len_le_one { Self::Trivial } else { self }
    }

    /// Computes a deterministic framed BLAKE3-256 digest of this fact under `Domain::Cert`.
    #[must_use]
    pub fn digest(&self) -> ContentAddress {
        let mut h = Hasher::new(Domain::Cert);
        h.write_str(FACT_HASH_TAG);
        write_order_fact(&mut h, self);
        h.finish()
    }

    /// Formats a human-readable summary for diagnostics and witness rationales.
    #[must_use]
    pub fn describe(&self) -> String {
        match self {
            Self::Trivial => "trivial (length <= 1)".to_owned(),
            Self::Ordered(rel) => rel.describe(),
            Self::Unknown => "unknown (unordered)".to_owned(),
        }
    }
}

#[must_use]
pub(crate) fn hash_order_key(canonical: &str) -> ContentAddress {
    let mut h = Hasher::new(Domain::Cert);
    h.write_str(KEY_HASH_TAG);
    h.write_str(canonical);
    h.finish()
}

pub(crate) fn write_order_key(h: &mut Hasher, key: &OrderKeyId) {
    h.write_str(&key.canonical);
    h.write_bytes(key.digest.as_bytes());
}

pub(crate) fn write_order_fact(h: &mut Hasher, fact: &SeqOrderFact) {
    match fact {
        SeqOrderFact::Trivial => h.write_u8(0),
        SeqOrderFact::Unknown => h.write_u8(1),
        SeqOrderFact::Ordered(rel) => {
            h.write_u8(2);
            write_order_key(h, &rel.key_id);
            h.write_u8(rel.dir.hash_tag());
            h.write_u8(u8::from(rel.strict));
            h.write_u8(u8::from(rel.stable));
        }
    }
}
