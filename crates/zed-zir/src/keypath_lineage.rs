//! On-demand ZIR provenance lineage maps, opaque diagnostic origins, and α-invariant keypath hashing.
//!
//! [`ZirOrigin`] deliberately omits `PartialEq`, `Eq`, `Ord`, and `Hash` so provenance
//! remains strictly diagnostic and cannot leak into operational comparisons or keying.

use zed_ds::{BitSet, DenseMap, Id};
use zed_hash::Digest;
use zed_intern::{Interner, SymId};
use zed_span::Span;

use crate::error::ZirError;
use crate::hash::compute_module_value_digests;
use crate::ir::{ValueId, ZirModule};
use crate::keypath::{FactAddr, KeyPath, LineageTransform, OriginDescriptor, ValueKeyPath};
use crate::validate::validate_module;

/// Strictly opaque diagnostic provenance handle for a ZIR SSA value.
///
/// Intentionally does not implement `PartialEq`, `Eq`, `Ord`, or `Hash`.
#[derive(Clone, Debug)]
pub struct ZirOrigin {
    fact_addr: FactAddr,
    transform: LineageTransform,
    descriptor: OriginDescriptor,
}

impl ZirOrigin {
    pub(crate) const fn new(
        fact_addr: FactAddr,
        transform: LineageTransform,
        descriptor: OriginDescriptor,
    ) -> Self {
        Self {
            fact_addr,
            transform,
            descriptor,
        }
    }

    /// Returns the content-addressed [`FactAddr`] for this origin.
    #[must_use]
    pub const fn fact_addr(&self) -> &FactAddr {
        &self.fact_addr
    }

    /// Returns the keypath component of this origin.
    #[must_use]
    pub const fn keypath(&self) -> &KeyPath {
        &self.fact_addr.dynamic_keypath
    }

    /// Returns the structural lineage transformation that produced this value.
    #[must_use]
    pub const fn transform(&self) -> &LineageTransform {
        &self.transform
    }

    /// Returns the source [`Span`] recorded on this origin.
    #[must_use]
    pub const fn span(&self) -> Span {
        self.descriptor.span()
    }

    /// Returns the optional diagnostic label symbol recorded on this origin.
    #[must_use]
    pub const fn label(&self) -> Option<SymId> {
        self.descriptor.label()
    }

    /// Formats a human-readable diagnostic summary using `interner`.
    #[must_use]
    pub fn show(&self, interner: &Interner) -> String {
        format!(
            "{} ({})",
            self.fact_addr.show(interner),
            self.descriptor.show(interner)
        )
    }
}

/// One resolved provenance entry in a [`ZirLineageMap`].
#[derive(Clone, Debug)]
pub struct ZirLineageEntry {
    /// Annotated SSA value.
    pub value: ValueId,
    /// Optional upstream SSA source value.
    pub source: Option<ValueId>,
    /// Structural lineage move linking `source` to `value`.
    pub transform: LineageTransform,
    /// Content-addressed `(static_node_addr, dynamic_keypath)` pair.
    pub fact_addr: FactAddr,
    descriptor: OriginDescriptor,
}

impl ZirLineageEntry {
    /// Returns an opaque diagnostic [`ZirOrigin`] handle for this value.
    #[must_use]
    pub fn origin(&self) -> ZirOrigin {
        ZirOrigin::new(
            self.fact_addr.clone(),
            self.transform.clone(),
            self.descriptor,
        )
    }

    /// Returns the keypath coordinate for this value.
    #[must_use]
    pub const fn keypath(&self) -> &KeyPath {
        &self.fact_addr.dynamic_keypath
    }

    /// Returns the diagnostic source [`Span`].
    #[must_use]
    pub const fn span(&self) -> Span {
        self.descriptor.span()
    }
}

/// On-demand forward and reverse provenance index built for a [`ZirModule`].
///
/// Constructed only when explicitly requested via [`build_zir_lineage`]; modules without
/// provenance incur zero memory or CPU cost.
#[derive(Clone, Debug, Default)]
pub struct ZirLineageMap {
    entries: Vec<ZirLineageEntry>,
    by_value: DenseMap<ValueId, usize>,
    downstream: DenseMap<ValueId, Vec<ValueId>>,
    value_count: usize,
}

impl ZirLineageMap {
    /// Returns the number of tracked value keypaths.
    #[must_use]
    pub fn len(&self) -> usize {
        self.entries.len()
    }

    /// Returns `true` when no keypaths are recorded.
    #[must_use]
    pub fn is_empty(&self) -> bool {
        self.entries.is_empty()
    }

    /// Looks up the lineage entry for `value`.
    #[must_use]
    pub fn get(&self, value: ValueId) -> Option<&ZirLineageEntry> {
        let &idx = self.by_value.get(value)?;
        self.entries.get(idx)
    }

    /// Looks up the content-addressed [`FactAddr`] for `value`.
    #[must_use]
    pub fn fact_addr_of(&self, value: ValueId) -> Option<&FactAddr> {
        self.get(value).map(|e| &e.fact_addr)
    }

    /// Returns an opaque [`ZirOrigin`] handle for `value`.
    #[must_use]
    pub fn origin_of(&self, value: ValueId) -> Option<ZirOrigin> {
        self.get(value).map(ZirLineageEntry::origin)
    }

    /// Returns the deterministically sorted downstream values derived directly from `source`.
    #[must_use]
    pub fn downstream_of(&self, source: ValueId) -> &[ValueId] {
        self.downstream.get(source).map_or(&[], Vec::as_slice)
    }

    /// Iteratively traces `value` back through its upstream `source` ancestry chain.
    ///
    /// Returns `[value, parent, grandparent, ...]` without native recursion and guards
    /// against cycles via a [`BitSet`].
    #[must_use]
    pub fn trace_back(&self, value: ValueId) -> Vec<ValueId> {
        let mut chain = Vec::new();
        let mut visited = BitSet::with_capacity(self.value_count);
        let mut cursor = Some(value);
        while let Some(vid) = cursor {
            if !visited.insert(vid.index()) {
                break;
            }
            let Some(entry) = self.get(vid) else {
                break;
            };
            chain.push(vid);
            cursor = entry.source;
        }
        chain
    }

    /// Iterates over all lineage entries in canonical [`ValueId`] order.
    pub fn iter(&self) -> impl Iterator<Item = &ZirLineageEntry> {
        self.entries.iter()
    }
}

/// Validates `module` and builds an on-demand [`ZirLineageMap`] with α-invariant static digests.
pub fn build_zir_lineage(
    module: &ZirModule,
    interner: &Interner,
) -> Result<ZirLineageMap, ZirError> {
    validate_module(module)?;
    if module.keypaths.is_empty() {
        return Ok(ZirLineageMap::default());
    }
    let value_digests = compute_module_value_digests(module, interner)?;
    let mut ordered: Vec<&ValueKeyPath> = module.keypaths.iter().collect();
    ordered.sort_unstable_by_key(|kp| kp.value);

    let mut entries = Vec::with_capacity(ordered.len());
    let mut by_value = DenseMap::with_capacity(module.values.len());
    let mut downstream: DenseMap<ValueId, Vec<ValueId>> =
        DenseMap::with_capacity(module.values.len());

    for kp in ordered {
        let static_node_addr = lookup_value_digest(&value_digests, kp.value, module.values.len())?;
        let idx = entries.len();
        by_value.insert(kp.value, idx);
        if let Some(src) = kp.source {
            if let Some(list) = downstream.get_mut(src) {
                list.push(kp.value);
            } else {
                downstream.insert(src, vec![kp.value]);
            }
        }
        entries.push(ZirLineageEntry {
            value: kp.value,
            source: kp.source,
            transform: kp.transform.clone(),
            fact_addr: FactAddr::new(static_node_addr, kp.keypath.clone()),
            descriptor: kp.origin,
        });
    }
    Ok(ZirLineageMap {
        entries,
        by_value,
        downstream,
        value_count: module.values.len(),
    })
}

/// Precomputed `O(V + E)` index resolving any [`ValueId`]'s α-invariant
/// [`FactAddr`] in `O(1)` time without re-validating or re-hashing the module
/// (`S4-22`).
#[derive(Clone, Debug)]
pub struct ValueFactIndex {
    value_digests: DenseMap<ValueId, Digest>,
    keypaths: DenseMap<ValueId, KeyPath>,
    value_count: usize,
}

impl ValueFactIndex {
    /// Validates `module`, computes all α-invariant value digests once, and
    /// indexes all attached keypaths in `O(V + E)` time.
    pub fn build(module: &ZirModule, interner: &Interner) -> Result<Self, ZirError> {
        validate_module(module)?;
        let value_digests = compute_module_value_digests(module, interner)?;
        let mut keypaths: DenseMap<ValueId, KeyPath> = if module.keypaths.is_empty() {
            DenseMap::new()
        } else {
            DenseMap::with_capacity(module.values.len())
        };
        for kp in &module.keypaths {
            keypaths.insert(kp.value, kp.keypath.clone());
        }
        Ok(Self {
            value_digests,
            keypaths,
            value_count: module.values.len(),
        })
    }

    /// Resolves the α-invariant [`FactAddr`] for `value` in `O(1)` time.
    ///
    /// Uses the value's attached [`KeyPath`] when present, or [`KeyPath::root`]
    /// otherwise.
    pub fn fact_addr(&self, value: ValueId) -> Result<FactAddr, ZirError> {
        let static_node_addr = lookup_value_digest(&self.value_digests, value, self.value_count)?;
        let keypath = self
            .keypaths
            .get(value)
            .cloned()
            .unwrap_or_else(KeyPath::root);
        Ok(FactAddr::new(static_node_addr, keypath))
    }

    /// Resolves only the α-invariant static node digest for `value` in `O(1)` time.
    pub fn static_node_addr(&self, value: ValueId) -> Result<Digest, ZirError> {
        lookup_value_digest(&self.value_digests, value, self.value_count)
    }

    /// Returns the total number of SSA values indexed from the module.
    #[must_use]
    pub const fn value_count(&self) -> usize {
        self.value_count
    }
}

/// Computes the α-invariant [`FactAddr`] for each value in `values` in a single
/// `O(V + E + |values|)` pass using [`ValueFactIndex`].
pub fn value_fact_addrs(
    module: &ZirModule,
    values: &[ValueId],
    interner: &Interner,
) -> Result<Vec<FactAddr>, ZirError> {
    let index = ValueFactIndex::build(module, interner)?;
    let mut out = Vec::with_capacity(values.len());
    for &value in values {
        out.push(index.fact_addr(value)?);
    }
    Ok(out)
}

/// Computes the α-invariant [`FactAddr`] for a single SSA `value` in `module`.
///
/// Uses the value's attached [`KeyPath`] when present, or [`KeyPath::root`] otherwise.
/// Callers resolving multiple values from the same module should build a
/// [`ValueFactIndex`] (or call [`value_fact_addrs`]) once to avoid repeated
/// module validation and hashing.
pub fn value_fact_addr(
    module: &ZirModule,
    value: ValueId,
    interner: &Interner,
) -> Result<FactAddr, ZirError> {
    let index = ValueFactIndex::build(module, interner)?;
    index.fact_addr(value)
}

fn lookup_value_digest(
    digests: &DenseMap<ValueId, Digest>,
    value: ValueId,
    count: usize,
) -> Result<Digest, ZirError> {
    digests
        .get(value)
        .copied()
        .ok_or(ZirError::ValueOutOfBounds { value, count })
}
