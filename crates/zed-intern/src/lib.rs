//! Arena-backed deterministic string interner, dense symbol collections, and
//! `O(L)` prefix-hash spelling index.
//!
//! # Architecture
//!
//! - [`StringInterner`] (also exported as [`Interner`]) stores every unique
//!   symbol in one contiguous UTF-8 buffer indexed by `Copy` [`SymId`] (`u32`)
//!   handles and deduplicated via `hashbrown::HashTable<SymId>` with fixed-seed
//!   `FxBuildHasher`. Iteration is always deterministic insertion order.
//! - [`SymSet`] and [`SymMap`] provide `O(1)` dense bitset and `Vec<Option<V>>`
//!   side-tables indexed directly by [`SymId`], with strictly ascending iteration.
//! - [`SpellingIndex`] provides `O(L)` prefix-hash deletion-neighborhood typo
//!   suggestions ranked deterministically by `(distance, text, sym)`.

mod error;
mod interner;
mod rolling;
mod spelling;
mod sym_map;
mod sym_set;

pub use error::InternError;
pub use interner::{Interner, Iter, StringInterner, SymId};
pub use rolling::{matches_folded, osa_distance_le_one};
pub use spelling::{MatchKind, SpellingIndex, SpellingScope, Suggestion};
pub use sym_map::{SymMap, SymMapIntoIter, SymMapIter, SymMapIterMut};
pub use sym_set::{SymSet, SymSetIter};
