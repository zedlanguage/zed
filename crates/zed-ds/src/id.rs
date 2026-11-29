//! Typed `Copy` `u32` handle trait and canonical graph [`NodeId`].

use std::fmt;
use std::hash::Hash;

/// Trait implemented by compact, typed `u32`-backed arena and graph handles.
pub trait Id: Copy + Eq + Ord + Hash + fmt::Debug + 'static {
    /// Constructs a handle from its raw zero-based `u32` representation.
    fn from_u32(raw: u32) -> Self;

    /// Returns the raw zero-based `u32` representation.
    fn to_u32(self) -> u32;

    /// Returns the zero-based `usize` index for dense `Vec` addressing.
    #[inline]
    fn index(self) -> usize {
        self.to_u32() as usize
    }
}

impl Id for u32 {
    #[inline]
    fn from_u32(raw: u32) -> Self {
        raw
    }

    #[inline]
    fn to_u32(self) -> u32 {
        self
    }
}

/// Compact zero-based vertex identifier for [`crate::DiGraph`] and graph algorithms.
#[derive(Clone, Copy, Debug, Default, PartialEq, Eq, PartialOrd, Ord, Hash)]
pub struct NodeId(pub u32);

impl NodeId {
    /// Constructs a [`NodeId`] from a `usize` when it fits in `u32`.
    #[must_use]
    pub fn from_index(idx: usize) -> Option<Self> {
        u32::try_from(idx).ok().map(Self)
    }

    /// Returns the zero-based `usize` index.
    #[must_use]
    pub const fn index(self) -> usize {
        self.0 as usize
    }
}

impl Id for NodeId {
    #[inline]
    fn from_u32(raw: u32) -> Self {
        Self(raw)
    }

    #[inline]
    fn to_u32(self) -> u32 {
        self.0
    }
}

impl fmt::Display for NodeId {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        write!(f, "n{}", self.0)
    }
}
