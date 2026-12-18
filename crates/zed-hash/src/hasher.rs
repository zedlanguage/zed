//! Domain-separated, length-framed BLAKE3-256 structured hasher.
//!
//! Every write method prefixes its payload with an explicit kind byte, and every
//! variable-length item (`bytes`, `str`, `slice`) is prefixed with its 64-bit
//! little-endian length. This guarantees injectivity across arbitrary sequences
//! of structured writes:
//! - `("ab", "c") != ("a", "bc")`
//! - `b"a" != b"a\0"`
//! - `write_str("x") != write_bytes(b"x")`
//! - `Hasher::new(Domain::Ast)` cannot collide with `Hasher::new(Domain::Type)`
//!   or `Hasher::with_domain(...)`.

use crate::digest::{ContentAddress, Digest};
use crate::domain::Domain;

const KIND_CUSTOM_DOMAIN: u8 = 0x00;
const KIND_TAG: u8 = 0x01;
const KIND_BOOL: u8 = 0x02;
const KIND_U8: u8 = 0x03;
const KIND_U32: u8 = 0x04;
const KIND_U64: u8 = 0x05;
const KIND_I64: u8 = 0x06;
const KIND_U128: u8 = 0x07;
const KIND_I128: u8 = 0x08;
const KIND_BYTES: u8 = 0x09;
const KIND_STR: u8 = 0x0a;
const KIND_DIGEST: u8 = 0x0b;
const KIND_SLICE: u8 = 0x0c;
const KIND_OPTION: u8 = 0x0d;
const KIND_VARIANT: u8 = 0x0e;
/// Unambiguous closing sentinel for callback-framed payloads (`slice` elements,
/// `Option::Some`, and enum variants). No primitive write can emit `0x0f` at a
/// token boundary, making every sequence of structured writes LL(1)-injective.
const KIND_END: u8 = 0x0f;

/// Domain-separated, length-framed BLAKE3-256 hasher.
#[derive(Clone, Debug)]
pub struct Hasher {
    inner: blake3::Hasher,
}

/// Backwards-compatible alias for [`Hasher`].
pub type FramedHasher = Hasher;

impl Hasher {
    /// Creates a structured hasher initialized under a typed [`Domain`].
    ///
    /// Uses BLAKE3's built-in key-derivation mode so each [`Domain`] occupies a
    /// cryptographically independent hash space disjoint from other domains and
    /// from [`Hasher::with_domain`].
    #[must_use]
    pub fn new(domain: Domain) -> Self {
        Self {
            inner: blake3::Hasher::new_derive_key(domain.as_str()),
        }
    }

    /// Creates a framed hasher under a custom string domain separation tag.
    #[must_use]
    #[inline]
    pub fn with_domain(domain: &str) -> Self {
        let mut hasher = Self {
            inner: blake3::Hasher::new(),
        };
        hasher.write_framed_bytes(KIND_CUSTOM_DOMAIN, domain.as_bytes());
        hasher
    }

    /// One-shot helper hashing a single byte slice under `domain`.
    #[must_use]
    #[inline]
    pub fn hash_bytes(domain: Domain, bytes: &[u8]) -> Digest {
        let mut hasher = Self::new(domain);
        hasher.write_bytes(bytes);
        hasher.finish()
    }

    /// One-shot helper hashing a single UTF-8 string under `domain`.
    #[must_use]
    #[inline]
    pub fn hash_str(domain: Domain, text: &str) -> Digest {
        let mut hasher = Self::new(domain);
        hasher.write_str(text);
        hasher.finish()
    }

    /// Writes a single discriminant tag byte.
    #[inline]
    pub fn write_tag(&mut self, tag: u8) {
        self.inner.update(&[KIND_TAG, tag]);
    }

    /// Writes a boolean flag (`0` for `false`, `1` for `true`).
    #[inline]
    pub fn write_bool(&mut self, value: bool) {
        self.inner.update(&[KIND_BOOL, u8::from(value)]);
    }

    /// Writes a single unsigned byte value.
    #[inline]
    pub fn write_u8(&mut self, value: u8) {
        self.inner.update(&[KIND_U8, value]);
    }

    /// Writes a 32-bit unsigned integer in little-endian order.
    #[inline]
    pub fn write_u32(&mut self, value: u32) {
        let le = value.to_le_bytes();
        self.inner.update(&[KIND_U32, le[0], le[1], le[2], le[3]]);
    }

    /// Writes a 64-bit unsigned integer in little-endian order.
    #[inline]
    pub fn write_u64(&mut self, value: u64) {
        self.write_kind_u64(KIND_U64, value);
    }

    /// Writes a 64-bit signed integer in little-endian order.
    #[inline]
    pub fn write_i64(&mut self, value: i64) {
        self.write_kind_u64(KIND_I64, value as u64);
    }

    /// Writes a 128-bit unsigned integer in little-endian order.
    #[inline]
    pub fn write_u128(&mut self, value: u128) {
        let mut buf = [0u8; 17];
        buf[0] = KIND_U128;
        buf[1..].copy_from_slice(&value.to_le_bytes());
        self.inner.update(&buf);
    }

    /// Writes a 128-bit signed integer in little-endian order.
    #[inline]
    pub fn write_i128(&mut self, value: i128) {
        let mut buf = [0u8; 17];
        buf[0] = KIND_I128;
        buf[1..].copy_from_slice(&value.to_le_bytes());
        self.inner.update(&buf);
    }

    /// Writes a length-framed byte slice.
    #[inline]
    pub fn write_bytes(&mut self, bytes: &[u8]) {
        self.write_framed_bytes(KIND_BYTES, bytes);
    }

    /// Writes a length-framed UTF-8 string.
    #[inline]
    pub fn write_str(&mut self, text: &str) {
        self.write_framed_bytes(KIND_STR, text.as_bytes());
    }

    /// Writes a nested [`Digest`] value.
    #[inline]
    pub fn write_digest(&mut self, digest: Digest) {
        let mut buf = [0u8; 33];
        buf[0] = KIND_DIGEST;
        buf[1..].copy_from_slice(digest.as_bytes());
        self.inner.update(&buf);
    }

    /// Writes a nested [`ContentAddress`] by reference (backwards-compatible helper).
    #[inline]
    pub fn write_address(&mut self, addr: &ContentAddress) {
        self.write_digest(*addr);
    }

    /// Writes a length-framed slice, encoding each item in slice order with an
    /// explicit closing frame marker per item so nested multi-write callbacks
    /// (`[[1], [2, 3]]` vs `[[1, 2], [3]]`) can never collide.
    #[inline]
    pub fn write_slice<T>(&mut self, items: &[T], mut encode: impl FnMut(&mut Self, &T)) {
        let len64 = u64::try_from(items.len()).unwrap_or(u64::MAX);
        self.write_kind_u64(KIND_SLICE, len64);
        for item in items {
            encode(self, item);
            self.inner.update(&[KIND_END]);
        }
    }

    /// Writes a tagged optional value (`0` for `None`, `1` followed by the
    /// encoded payload and closing frame marker for `Some`).
    #[inline]
    pub fn write_option<T>(&mut self, item: Option<&T>, encode: impl FnOnce(&mut Self, &T)) {
        match item {
            None => {
                self.inner.update(&[KIND_OPTION, 0]);
            }
            Some(value) => {
                self.inner.update(&[KIND_OPTION, 1]);
                encode(self, value);
                self.inner.update(&[KIND_END]);
            }
        }
    }

    /// Writes an enum variant tag paired with its structured payload encoder
    /// and a closing frame marker.
    ///
    /// Pairing the discriminant and framed payload callback prevents both
    /// discriminant-only collisions and cross-boundary payload shifts.
    #[inline]
    pub fn write_variant(&mut self, tag: u8, encode_payload: impl FnOnce(&mut Self)) {
        self.inner.update(&[KIND_VARIANT, tag]);
        encode_payload(self);
        self.inner.update(&[KIND_END]);
    }

    /// Computes the current [`Digest`] without consuming the hasher.
    #[must_use]
    #[inline]
    pub fn snapshot(&self) -> Digest {
        Digest(*self.inner.finalize().as_bytes())
    }

    /// Finalizes the framed stream into a 256-bit [`Digest`].
    #[must_use]
    #[inline]
    pub fn finish(self) -> Digest {
        Digest(*self.inner.finalize().as_bytes())
    }

    #[inline]
    fn write_kind_u64(&mut self, kind: u8, value: u64) {
        let mut buf = [0u8; 9];
        buf[0] = kind;
        buf[1..].copy_from_slice(&value.to_le_bytes());
        self.inner.update(&buf);
    }

    #[inline]
    fn write_framed_bytes(&mut self, kind: u8, bytes: &[u8]) {
        let len64 = u64::try_from(bytes.len()).unwrap_or(u64::MAX);
        if bytes.len() <= 55 {
            let mut buf = [0u8; 64];
            buf[0] = kind;
            buf[1..9].copy_from_slice(&len64.to_le_bytes());
            buf[9..9 + bytes.len()].copy_from_slice(bytes);
            self.inner.update(&buf[..9 + bytes.len()]);
        } else {
            self.write_kind_u64(kind, len64);
            self.inner.update(bytes);
        }
    }
}

#[cfg(test)]
mod tests {
    use std::collections::BTreeSet;

    use super::*;

    #[test]
    fn domains_are_mutually_disjoint_and_separate_from_custom_domains() {
        let mut seen = BTreeSet::new();
        for domain in Domain::ALL {
            let d = Hasher::hash_str(domain, "same payload");
            assert!(seen.insert(d));

            let mut custom = Hasher::with_domain(domain.as_str());
            custom.write_str("same payload");
            assert!(seen.insert(custom.finish()));
        }
        assert_eq!(seen.len(), Domain::ALL.len() * 2);
    }

    #[test]
    fn length_framing_prevents_concatenation_and_zero_padding_collisions() {
        let mut h1 = Hasher::new(Domain::Source);
        h1.write_str("ab");
        h1.write_str("c");

        let mut h2 = Hasher::new(Domain::Source);
        h2.write_str("a");
        h2.write_str("bc");
        assert_ne!(h1.finish(), h2.finish());

        // Regression test for tail-zero padding collision: b"a" vs b"a\0".
        assert_ne!(
            Hasher::hash_bytes(Domain::Value, b"a"),
            Hasher::hash_bytes(Domain::Value, b"a\0")
        );

        // Empty slice is distinct from writing nothing.
        let empty_only = Hasher::new(Domain::Value).finish();
        let with_empty = Hasher::hash_bytes(Domain::Value, b"");
        assert_ne!(empty_only, with_empty);

        // String and raw bytes with identical UTF-8 octets remain distinct.
        assert_ne!(
            Hasher::hash_str(Domain::Value, "alpha"),
            Hasher::hash_bytes(Domain::Value, b"alpha")
        );
    }

    #[test]
    fn structured_helpers_distinguish_types_slices_options_and_variants() {
        let mut u64_h = Hasher::new(Domain::KernelTerm);
        u64_h.write_u64(42);
        let mut i64_h = Hasher::new(Domain::KernelTerm);
        i64_h.write_i64(42);
        assert_ne!(u64_h.finish(), i64_h.finish());

        let mut s1 = Hasher::new(Domain::Ast);
        s1.write_slice(&[1u64, 2], |h, &v| h.write_u64(v));
        s1.write_slice(&[3u64], |h, &v| h.write_u64(v));

        let mut s2 = Hasher::new(Domain::Ast);
        s2.write_slice(&[1u64], |h, &v| h.write_u64(v));
        s2.write_slice(&[2u64, 3], |h, &v| h.write_u64(v));
        assert_ne!(s1.finish(), s2.finish());

        let mut opt_none = Hasher::new(Domain::Type);
        opt_none.write_option::<u32>(None, |h, &v| h.write_u32(v));
        let mut opt_some = Hasher::new(Domain::Type);
        opt_some.write_option(Some(&0u32), |h, &v| h.write_u32(v));
        assert_ne!(opt_none.finish(), opt_some.finish());

        // Regression test against discriminant-only hashing: same tag, distinct payloads.
        let mut v1 = Hasher::new(Domain::Value);
        v1.write_variant(3, |h| h.write_str("hello"));
        let mut v2 = Hasher::new(Domain::Value);
        v2.write_variant(3, |h| h.write_str("world"));
        let mut v3 = Hasher::new(Domain::Value);
        v3.write_variant(4, |h| h.write_str("hello"));
        let d1 = v1.finish();
        let d2 = v2.finish();
        let d3 = v3.finish();
        assert_ne!(d1, d2);
        assert_ne!(d1, d3);
        assert_ne!(d2, d3);

        // A1-02: moving a write across slice-element, option, or variant callback
        // boundaries must always yield distinct digests.
        let mut nested_a = Hasher::new(Domain::Ast);
        nested_a.write_slice(&[&[1u8][..], &[2, 3][..]], |h, group| {
            for &b in *group {
                h.write_u8(b);
            }
        });
        let mut nested_b = Hasher::new(Domain::Ast);
        nested_b.write_slice(&[&[1u8, 2][..], &[3][..]], |h, group| {
            for &b in *group {
                h.write_u8(b);
            }
        });
        assert_ne!(nested_a.finish(), nested_b.finish());

        let mut opt_a = Hasher::new(Domain::Ast);
        opt_a.write_option(Some(&()), |h, ()| h.write_u8(1));
        opt_a.write_u8(2);
        let mut opt_b = Hasher::new(Domain::Ast);
        opt_b.write_option(Some(&()), |h, ()| {
            h.write_u8(1);
            h.write_u8(2);
        });
        assert_ne!(opt_a.finish(), opt_b.finish());

        let mut var_a = Hasher::new(Domain::Ast);
        var_a.write_variant(7, |h| h.write_u8(1));
        var_a.write_u8(2);
        let mut var_b = Hasher::new(Domain::Ast);
        var_b.write_variant(7, |h| {
            h.write_u8(1);
            h.write_u8(2);
        });
        assert_ne!(var_a.finish(), var_b.finish());
    }

    #[test]
    fn snapshot_matches_finish_and_covers_all_primitives() {
        let mut h = Hasher::new(Domain::Cert);
        h.write_tag(7);
        h.write_bool(true);
        h.write_bool(false);
        h.write_u8(255);
        h.write_u32(123_456);
        h.write_u64(u64::MAX);
        h.write_i64(i64::MIN);
        h.write_u128(u128::MAX);
        h.write_i128(i128::MIN);
        h.write_str("café 🦀");
        h.write_bytes(&[0, 1, 2, 3]);
        let nested = Hasher::hash_str(Domain::Module, "std.math");
        h.write_digest(nested);
        h.write_address(&nested);
        let snap = h.snapshot();
        assert_eq!(snap, h.finish());
    }
}
