//! Consuming accessors that extract owned payloads from a [`Value`].
//!
//! [`Value`] implements [`Drop`] (iterative heap-worklist destruction), so
//! payloads cannot be moved out by pattern destructuring. These helpers swap
//! the payload out in `O(1)` and return the original value on a variant
//! mismatch so callers can keep handling it.

use std::collections::BTreeMap;

use zed_intern::SymId;
use zed_num::{Int, Rat};

use crate::value::{Closure, IntRange, Value};

impl Value {
    /// Extracts the integer payload, or returns `self` unchanged.
    pub fn into_int(mut self) -> Result<Int, Self> {
        if let Self::Int(n) = &mut self {
            return Ok(std::mem::take(n));
        }
        Err(self)
    }

    /// Extracts the rational payload, or returns `self` unchanged.
    pub fn into_rat(mut self) -> Result<Rat, Self> {
        if let Self::Rat(r) = &mut self {
            return Ok(std::mem::take(r));
        }
        Err(self)
    }

    /// Extracts the string payload, or returns `self` unchanged.
    pub fn into_str(mut self) -> Result<String, Self> {
        if let Self::Str(s) = &mut self {
            return Ok(std::mem::take(s));
        }
        Err(self)
    }

    /// Extracts the byte payload, or returns `self` unchanged.
    pub fn into_bytes(mut self) -> Result<Vec<u8>, Self> {
        if let Self::Bytes(b) = &mut self {
            return Ok(std::mem::take(b));
        }
        Err(self)
    }

    /// Extracts the tuple elements, or returns `self` unchanged.
    pub fn into_tuple(mut self) -> Result<Vec<Self>, Self> {
        if let Self::Tuple(xs) = &mut self {
            return Ok(std::mem::take(xs));
        }
        Err(self)
    }

    /// Extracts the keypath components, or returns `self` unchanged.
    pub fn into_keypath(mut self) -> Result<Vec<Self>, Self> {
        if let Self::KeyPath(xs) = &mut self {
            return Ok(std::mem::take(xs));
        }
        Err(self)
    }

    /// Extracts the record fields, or returns `self` unchanged.
    pub fn into_record(mut self) -> Result<BTreeMap<SymId, Self>, Self> {
        if let Self::Record(fields) = &mut self {
            return Ok(std::mem::take(fields));
        }
        Err(self)
    }

    /// Extracts the materialized family entries, or returns `self` unchanged.
    pub fn into_family(mut self) -> Result<BTreeMap<Self, Self>, Self> {
        if let Self::Family(entries) = &mut self {
            return Ok(std::mem::take(entries));
        }
        Err(self)
    }

    /// Extracts the closure, or returns `self` unchanged.
    pub fn into_closure(mut self) -> Result<Closure, Self> {
        if let Self::Closure(cl) = &mut self {
            return Ok(take_closure(cl));
        }
        Err(self)
    }

    /// Extracts the integer range, or returns `self` unchanged.
    pub fn into_range(mut self) -> Result<IntRange, Self> {
        if let Self::Range(r) = &mut self {
            return Ok(std::mem::replace(r, IntRange::open(Int::zero())));
        }
        Err(self)
    }

    /// Extracts `(name, payload)` from an atom, or returns `self` unchanged.
    pub fn into_atom(mut self) -> Result<(SymId, Vec<Self>), Self> {
        if let Self::Atom { name, payload } = &mut self {
            return Ok((*name, std::mem::take(payload)));
        }
        Err(self)
    }
}

/// Moves the contents out of `cl`, leaving an empty closure with the same body.
pub(crate) fn take_closure(cl: &mut Closure) -> Closure {
    Closure {
        params: std::mem::take(&mut cl.params),
        body: cl.body,
        captures: std::mem::take(&mut cl.captures),
    }
}
