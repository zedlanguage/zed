//! Bit-level flag encoding shared by `zed-check`, `zed-opt`, and `zed-codegen`
//! for [`crate::PrimOp::ParFold`] `(coll, flags_const) -> scalar_or_atom`.
//!
//! Layout inside a non-negative `i64` / `u32` constant operand:
//! - bits `0..=3`: combiner op (`op::ADD..=op::PAR_OR`)
//! - bits `4..=5`: reduction policy (`policy::CANONICAL_TREE..=policy::EXACT_F64`)
//! - bits `6..=7`: carrier hint (`carrier::AUTO..=carrier::BOOL`)
//! - bit `8`: `FLAG_EMPTY_ATOM` (`1` = surface `><` returns `#empty` on empty input;
//!   `0` = monoid identity on empty input, e.g. `0`, `1`, `-0.0`, `true`, `false`).

#![forbid(unsafe_code)]

/// Combiner operation codes (bits `0..=3`, `1..=9`; `0` is reserved/invalid).
pub mod op {
    /// Addition (`+`).
    pub const ADD: u8 = 1;
    /// Multiplication (`*`).
    pub const MUL: u8 = 2;
    /// Minimum (`min` / IEEE 754-2019 `minimum`).
    pub const MIN: u8 = 3;
    /// Maximum (`max` / IEEE 754-2019 `maximum`).
    pub const MAX: u8 = 4;
    /// Boolean conjunction (`&&`).
    pub const AND: u8 = 5;
    /// Boolean disjunction (`||`).
    pub const OR: u8 = 6;
    /// Bitwise AND (`bitAnd`).
    pub const BIT_AND: u8 = 7;
    /// Bitwise OR (`bitOr`).
    pub const BIT_OR: u8 = 8;
    /// Bitwise XOR (`bitXor`).
    pub const BIT_XOR: u8 = 9;
    /// Parallel temporal short-circuit AND (`&&&`).
    pub const PAR_AND: u8 = 10;
    /// Parallel temporal short-circuit OR (`|||`).
    pub const PAR_OR: u8 = 11;
}

/// Evaluation policy codes (bits `4..=5`).
pub mod policy {
    /// Canonical balanced binary-decomposition tree.
    pub const CANONICAL_TREE: u8 = 0;
    /// Neumaier compensated `(sum, comp)` canonical tree (`f64` `+` only).
    pub const COMPENSATED_F64: u8 = 1;
    /// Exact 34-limb superaccumulator (`f64` `+` only).
    pub const EXACT_F64: u8 = 2;
}

/// Element carrier hint codes (bits `6..=7`).
pub mod carrier {
    /// Infer carrier dynamically from elements.
    pub const AUTO: u8 = 0;
    /// Exact integer (`int`).
    pub const INT: u8 = 1;
    /// IEEE 754 binary64 (`f64`).
    pub const F64: u8 = 2;
    /// Boolean (`bool`).
    pub const BOOL: u8 = 3;
}

/// Flag bit (`1 << 8`) instructing `PrimOp::ParFold` to return `#empty` on empty collections.
pub const FLAG_EMPTY_ATOM: u32 = 1 << 8;

/// Decoded [`crate::PrimOp::ParFold`] descriptor carried in operand 1.
#[derive(Clone, Copy, Debug, PartialEq, Eq, Hash)]
pub struct ParFoldFlags {
    /// Combiner opcode (`op::ADD..=op::PAR_OR`).
    pub op: u8,
    /// Reduction policy (`policy::CANONICAL_TREE..=policy::EXACT_F64`).
    pub policy: u8,
    /// Element carrier hint (`carrier::AUTO..=carrier::BOOL`).
    pub carrier: u8,
    /// When `true`, empty collections return `#empty`; otherwise monoid identity.
    pub empty_returns_atom: bool,
}

impl ParFoldFlags {
    /// Encodes this descriptor into a canonical `i64` constant value.
    #[must_use]
    pub const fn encode(self) -> i64 {
        let mut bits = (self.op as u32 & 0x0f)
            | ((self.policy as u32 & 0x03) << 4)
            | ((self.carrier as u32 & 0x03) << 6);
        if self.empty_returns_atom {
            bits |= FLAG_EMPTY_ATOM;
        }
        bits as i64
    }

    /// Decodes a canonical `i64` constant value, returning `None` if unknown bits are set.
    #[must_use]
    pub const fn decode(raw: i64) -> Option<Self> {
        if raw < 0 || (raw & !0x1ff) != 0 {
            return None;
        }
        let bits = raw as u32;
        let op = (bits & 0x0f) as u8;
        let policy = ((bits >> 4) & 0x03) as u8;
        let carrier = ((bits >> 6) & 0x03) as u8;
        if op < op::ADD || op > op::PAR_OR || policy > policy::EXACT_F64 {
            return None;
        }
        Some(Self {
            op,
            policy,
            carrier,
            empty_returns_atom: (bits & FLAG_EMPTY_ATOM) != 0,
        })
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn par_fold_flags_round_trip_and_reject_invalid() {
        for o in op::ADD..=op::PAR_OR {
            for p in policy::CANONICAL_TREE..=policy::EXACT_F64 {
                for c in carrier::AUTO..=carrier::BOOL {
                    for empty in [false, true] {
                        let f = ParFoldFlags {
                            op: o,
                            policy: p,
                            carrier: c,
                            empty_returns_atom: empty,
                        };
                        assert_eq!(ParFoldFlags::decode(f.encode()), Some(f));
                    }
                }
            }
        }
        assert_eq!(ParFoldFlags::decode(-1), None);
        assert_eq!(ParFoldFlags::decode(0), None);
        assert_eq!(ParFoldFlags::decode(0x200), None);
        assert_eq!(ParFoldFlags::decode(12), None);
        assert_eq!(ParFoldFlags::decode((3 << 4) | i64::from(op::ADD)), None);
    }
}
