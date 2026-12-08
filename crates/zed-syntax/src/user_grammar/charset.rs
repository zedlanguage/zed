//! Exact 256-bit ASCII/byte bitmap + non-ASCII flag for `O(1)` grammar first-set
//! and continuation-set checks.

#![forbid(unsafe_code)]

use super::ir::{CharClass, ScalarType};

/// Exact 256-bit ASCII/byte bitmap plus non-ASCII flag for `O(1)` set operations.
#[derive(Clone, Copy, Debug, Default, PartialEq, Eq, Hash)]
pub struct CharSet256 {
    /// Four 64-bit words covering bytes `0..=255`.
    pub words: [u64; 4],
    /// True when non-ASCII UTF-8 scalar values may match.
    pub non_ascii: bool,
}

impl CharSet256 {
    /// Empty character set.
    #[must_use]
    pub const fn empty() -> Self {
        Self {
            words: [0; 4],
            non_ascii: false,
        }
    }

    /// Inserts a single byte `b`.
    pub fn insert_byte(&mut self, b: u8) {
        self.words[(b >> 6) as usize] |= 1u64 << (b & 63);
    }

    /// Inserts the leading character/byte of a UTF-8 char.
    pub fn insert_char(&mut self, ch: char) {
        if ch.is_ascii() {
            self.insert_byte(ch as u8);
        } else {
            self.non_ascii = true;
        }
    }

    /// Tests whether byte `b` is present.
    #[must_use]
    pub const fn contains_byte(self, b: u8) -> bool {
        (self.words[(b >> 6) as usize] & (1u64 << (b & 63))) != 0
    }

    /// Tests whether character `ch` is present.
    #[must_use]
    pub const fn contains_char(self, ch: char) -> bool {
        if ch.is_ascii() {
            self.contains_byte(ch as u8)
        } else {
            self.non_ascii
        }
    }

    /// Tests whether a UTF-8 leading byte `b` could begin a character in this set
    /// (`non_ascii` for `b >= 0x80`, exact ASCII bitmap for `b < 0x80`).
    #[must_use]
    pub const fn may_match_utf8_lead_byte(self, b: u8) -> bool {
        if b >= 0x80 {
            self.non_ascii
        } else {
            self.contains_byte(b)
        }
    }

    /// Unions `other` into `self`; returns `true` if `self` changed.
    pub fn union_with(&mut self, other: Self) -> bool {
        let mut changed = false;
        for i in 0..4 {
            let next = self.words[i] | other.words[i];
            if next != self.words[i] {
                self.words[i] = next;
                changed = true;
            }
        }
        if other.non_ascii && !self.non_ascii {
            self.non_ascii = true;
            changed = true;
        }
        changed
    }

    /// Returns `true` if `self` and `other` share at least one character/byte.
    #[must_use]
    pub const fn intersects(self, other: Self) -> bool {
        ((self.words[0] & other.words[0])
            | (self.words[1] & other.words[1])
            | (self.words[2] & other.words[2])
            | (self.words[3] & other.words[3]))
            != 0
            || (self.non_ascii && other.non_ascii)
    }

    /// Number of ASCII bytes in this set.
    #[must_use]
    pub const fn ascii_count(self) -> u32 {
        self.words[0].count_ones()
            + self.words[1].count_ones()
            + self.words[2].count_ones()
            + self.words[3].count_ones()
    }

    /// Constructs the exact bitmap for a [`CharClass`].
    #[must_use]
    pub fn from_char_class(cc: CharClass) -> Self {
        let mut set = Self::empty();
        match cc {
            CharClass::Alpha => {
                for b in b'A'..=b'Z' {
                    set.insert_byte(b);
                }
                for b in b'a'..=b'z' {
                    set.insert_byte(b);
                }
            }
            CharClass::Digit => {
                for b in b'0'..=b'9' {
                    set.insert_byte(b);
                }
            }
            CharClass::Alnum => {
                set.union_with(Self::from_char_class(CharClass::Alpha));
                set.union_with(Self::from_char_class(CharClass::Digit));
            }
            CharClass::Space => {
                for b in *b" \t\r\n" {
                    set.insert_byte(b);
                }
            }
            CharClass::Any => {
                set.words = [u64::MAX; 4];
                set.non_ascii = true;
            }
        }
        set
    }

    /// First-character set for a text [`ScalarType`].
    #[must_use]
    pub fn from_text_scalar_first(sc: ScalarType) -> Self {
        let mut set = Self::empty();
        match sc {
            ScalarType::Int
            | ScalarType::U8
            | ScalarType::U16
            | ScalarType::U32
            | ScalarType::U64
            | ScalarType::I8
            | ScalarType::I16
            | ScalarType::I32
            | ScalarType::I64 => {
                set.insert_byte(b'-');
                set.union_with(Self::from_char_class(CharClass::Digit));
            }
            ScalarType::F64 | ScalarType::F32 => {
                set.insert_byte(b'-');
                set.insert_byte(b'i');
                set.insert_byte(b'n');
                set.union_with(Self::from_char_class(CharClass::Digit));
            }
            ScalarType::Bool => {
                set.insert_byte(b't');
                set.insert_byte(b'f');
            }
        }
        set
    }

    /// Continuation-character set that could extend a greedy text [`ScalarType`].
    #[must_use]
    pub fn from_text_scalar_continue(sc: ScalarType) -> Self {
        let mut set = Self::empty();
        match sc {
            ScalarType::Int
            | ScalarType::U8
            | ScalarType::U16
            | ScalarType::U32
            | ScalarType::U64
            | ScalarType::I8
            | ScalarType::I16
            | ScalarType::I32
            | ScalarType::I64 => {
                set.union_with(Self::from_char_class(CharClass::Digit));
            }
            ScalarType::F64 | ScalarType::F32 => {
                set.union_with(Self::from_char_class(CharClass::Digit));
                for b in *b".eE+-" {
                    set.insert_byte(b);
                }
            }
            ScalarType::Bool => {}
        }
        set
    }
}
