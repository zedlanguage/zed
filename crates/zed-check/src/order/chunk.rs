//! Static `chunkBy` order-certificate synthesis proving global unique-key
//! grouping (hash-grouping elision) vs contiguous-runs-only grouping (`R3-02b2`).

use zed_hash::{ContentAddress, Domain, Hasher};

use crate::order::lattice::{
    OrderDir, OrderKeyId, OrderRelation, SeqOrderFact, write_order_fact, write_order_key,
};
use crate::order::mono_alg::Monotonicity;

const CHUNK_CERT_TAG: &str = "zed.order.chunk_by_cert.v1";

/// Proven grouping guarantee synthesized for `xs.chunkBy(key)`.
#[derive(Clone, Copy, Debug, PartialEq, Eq, Hash)]
pub enum ChunkByGrouping {
    /// Input is already key-ordered (or trivial `len <= 1`): every distinct key
    /// appears in at most ONE contiguous chunk, eliminating hash grouping.
    GlobalUniqueKeys {
        /// Direction in which chunk representative keys are strictly ordered
        /// (`None` only for vacuous `Trivial` input).
        chunk_order_dir: Option<OrderDir>,
        /// Always `true` when globally unique: streaming `O(n)` chunking suffices.
        hash_group_elided: bool,
    },
    /// Input is not proven ordered on the chunk key: `chunkBy` groups
    /// contiguous equivalent-key runs only (keys may reappear in later runs).
    ContiguousRunsOnly,
}

/// Content-addressed order certificate synthesized for `xs.chunkBy(key)`.
#[derive(Clone, Debug, PartialEq, Eq, Hash)]
pub struct ChunkByCertificate {
    /// Canonical chunking key projection.
    pub key_id: OrderKeyId,
    /// Input sequence order fact observed at the `chunkBy` call site.
    pub input_order: SeqOrderFact,
    /// Proven output order fact on the outer sequence of non-empty chunks.
    pub output_order: SeqOrderFact,
    /// Proven grouping guarantee (`GlobalUniqueKeys` vs `ContiguousRunsOnly`).
    pub grouping: ChunkByGrouping,
    /// Optional monotonicity witness when `key_id` is a monotone derivation of `input_order`.
    pub monotonicity_witness: Option<Monotonicity>,
    /// Deterministic human-readable justification.
    pub rationale: String,
    /// Framed BLAKE3-256 certificate digest (`Domain::Cert`).
    pub digest: ContentAddress,
}

impl ChunkByCertificate {
    /// Returns `true` iff `chunkBy` is proved to yield globally unique keys per chunk.
    #[must_use]
    pub const fn is_global_unique(&self) -> bool {
        matches!(self.grouping, ChunkByGrouping::GlobalUniqueKeys { .. })
    }

    /// Recomputes and verifies [`Self::digest`] against all semantic fields.
    #[must_use]
    pub fn verify_digest(&self) -> bool {
        hash_chunk_cert(
            &self.key_id,
            &self.input_order,
            &self.output_order,
            self.grouping,
            self.monotonicity_witness,
        ) == self.digest
    }
}

/// Synthesizes a [`ChunkByCertificate`] proving whether `xs.chunkBy(req_key)`
/// groups globally with unique keys per chunk (eliding hash grouping) or
/// contiguously only.
#[must_use]
pub fn synthesize_chunk_by_cert(
    input_order: &SeqOrderFact,
    req_key: &OrderKeyId,
    derived_from: Option<(&OrderKeyId, Monotonicity)>,
) -> ChunkByCertificate {
    let (grouping, output_order, mono_witness, rationale) = match input_order {
        SeqOrderFact::Trivial => (
            ChunkByGrouping::GlobalUniqueKeys {
                chunk_order_dir: None,
                hash_group_elided: true,
            },
            SeqOrderFact::Trivial,
            None,
            "input has static length <= 1; `chunkBy` trivially yields unique keys with no hash grouping"
                .to_owned(),
        ),
        SeqOrderFact::Ordered(rel) => classify_ordered_chunk_by(rel, req_key, derived_from),
        SeqOrderFact::Unknown => classify_unknown_chunk_by(req_key, derived_from),
    };

    let digest = hash_chunk_cert(req_key, input_order, &output_order, grouping, mono_witness);
    ChunkByCertificate {
        key_id: req_key.clone(),
        input_order: input_order.clone(),
        output_order,
        grouping,
        monotonicity_witness: mono_witness,
        rationale,
        digest,
    }
}

fn classify_ordered_chunk_by(
    rel: &OrderRelation,
    req_key: &OrderKeyId,
    derived_from: Option<(&OrderKeyId, Monotonicity)>,
) -> (ChunkByGrouping, SeqOrderFact, Option<Monotonicity>, String) {
    if rel.key_id == *req_key {
        let chunk_key = OrderKeyId::chunk_key(req_key);
        let out = SeqOrderFact::Ordered(OrderRelation::new(chunk_key, rel.dir, true, true));
        let reason = format!(
            "input is already {} on matching key `{}`; `chunkBy` produces globally unique keys per chunk without hash grouping",
            rel.dir.as_str(),
            req_key.canonical,
        );
        return (
            ChunkByGrouping::GlobalUniqueKeys {
                chunk_order_dir: Some(rel.dir),
                hash_group_elided: true,
            },
            out,
            None,
            reason,
        );
    }
    if let Some((base_key, mono)) = derived_from
        && *base_key == rel.key_id
        && mono.is_monotone()
    {
        let chunk_dir = match mono {
            Monotonicity::StrictIncreasing | Monotonicity::WeakIncreasing => rel.dir,
            Monotonicity::StrictDecreasing | Monotonicity::WeakDecreasing => rel.dir.flip(),
            Monotonicity::Constant => OrderDir::Asc,
            Monotonicity::NonMonotone => rel.dir,
        };
        let chunk_key = OrderKeyId::chunk_key(req_key);
        let out = SeqOrderFact::Ordered(OrderRelation::new(chunk_key, chunk_dir, true, true));
        let reason = format!(
            "chunk key `{}` is {} in ordered key `{}` ({}); equivalent keys are contiguous so `chunkBy` produces globally unique keys without hash grouping",
            req_key.canonical,
            mono.as_str(),
            rel.key_id.canonical,
            rel.dir.as_str(),
        );
        return (
            ChunkByGrouping::GlobalUniqueKeys {
                chunk_order_dir: Some(chunk_dir),
                hash_group_elided: true,
            },
            out,
            Some(mono),
            reason,
        );
    }
    let reason = format!(
        "input is ordered by `{}` rather than `{}`; `chunkBy` groups contiguous runs only",
        rel.key_id.canonical, req_key.canonical,
    );
    (
        ChunkByGrouping::ContiguousRunsOnly,
        SeqOrderFact::Unknown,
        None,
        reason,
    )
}

fn classify_unknown_chunk_by(
    req_key: &OrderKeyId,
    derived_from: Option<(&OrderKeyId, Monotonicity)>,
) -> (ChunkByGrouping, SeqOrderFact, Option<Monotonicity>, String) {
    if let Some((_, Monotonicity::Constant)) = derived_from {
        let chunk_key = OrderKeyId::chunk_key(req_key);
        let out = SeqOrderFact::Ordered(OrderRelation::strict_asc(chunk_key));
        (
            ChunkByGrouping::GlobalUniqueKeys {
                chunk_order_dir: Some(OrderDir::Asc),
                hash_group_elided: true,
            },
            out,
            Some(Monotonicity::Constant),
            format!(
                "constant chunk key `{}` yields at most one contiguous chunk with no hash grouping",
                req_key.canonical
            ),
        )
    } else {
        (
            ChunkByGrouping::ContiguousRunsOnly,
            SeqOrderFact::Unknown,
            None,
            format!(
                "input order is unknown; `chunkBy({})` groups contiguous runs only",
                req_key.canonical
            ),
        )
    }
}

fn hash_chunk_cert(
    key_id: &OrderKeyId,
    input: &SeqOrderFact,
    output: &SeqOrderFact,
    grouping: ChunkByGrouping,
    mono: Option<Monotonicity>,
) -> ContentAddress {
    let mut h = Hasher::new(Domain::Cert);
    h.write_str(CHUNK_CERT_TAG);
    write_order_key(&mut h, key_id);
    write_order_fact(&mut h, input);
    write_order_fact(&mut h, output);
    match grouping {
        ChunkByGrouping::GlobalUniqueKeys {
            chunk_order_dir,
            hash_group_elided,
        } => {
            h.write_u8(1);
            h.write_u8(chunk_order_dir.map_or(0, OrderDir::hash_tag));
            h.write_u8(u8::from(hash_group_elided));
        }
        ChunkByGrouping::ContiguousRunsOnly => h.write_u8(2),
    }
    h.write_u8(mono.map_or(0, Monotonicity::hash_tag));
    h.finish()
}
