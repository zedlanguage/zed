//! Content addressing, domain-separated framed BLAKE3 hashing, and deterministic utility hashers.
//!
//! # Structured Content Hashing
//!
//! All content-addressed hashes use [`Hasher`] (also exported as [`FramedHasher`]),
//! initialized with a typed [`Domain`] tag (`Source`, `Ast`, `Type`, `Value`,
//! `KernelTerm`, `Zir`, `Module`, `Cert`). Every structured write is type-tagged
//! and every variable-length payload is framed with its 64-bit little-endian
//! length so distinct sequences cannot collide.
//!
//! # Deterministic Unordered Maps
//!
//! [`FxHashMap`] / [`FxHashSet`] (and backwards-compatible [`FastHashMap`] /
//! [`FastHashSet`]) are provided solely for lookup-only sparse tables. Never
//! iterate over an unordered hash map or set in order-sensitive code without
//! sorting by a canonical key first.

mod det;
mod digest;
mod domain;
mod error;
mod hasher;
mod util;

pub use det::{
    DEFAULT_SEED, DetBuildHasher, DetHasher, FastHashMap, FastHashSet, FxHashMap, FxHashSet,
};
pub use digest::{ContentAddress, Digest};
pub use domain::Domain;
pub use error::DigestParseError;
pub use hasher::{FramedHasher, Hasher};
pub use util::{SplitMix64, fnv1a_64};
