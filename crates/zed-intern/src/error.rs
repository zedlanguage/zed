//! Typed error definitions for `zed-intern`.

use thiserror::Error;

/// Error returned when interning would exceed the 32-bit arena capacity.
#[derive(Clone, Copy, Debug, PartialEq, Eq, Error)]
pub enum InternError {
    /// The interner already holds `u32::MAX` distinct symbols.
    #[error("symbol table full: cannot allocate more than u32::MAX symbols")]
    SymbolTableFull,
    /// Appending the string would exceed `u32::MAX` UTF-8 bytes in the arena buffer.
    #[error("string arena overflow: {current_bytes} + {added_bytes} exceeds u32::MAX")]
    ArenaOverflow {
        /// Current UTF-8 byte length of the arena buffer.
        current_bytes: usize,
        /// Byte length of the string that could not be appended.
        added_bytes: usize,
    },
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn error_messages_describe_capacity_limits() {
        let full = InternError::SymbolTableFull;
        assert!(full.to_string().contains("symbol table full"));

        let ovf = InternError::ArenaOverflow {
            current_bytes: 100,
            added_bytes: 50,
        };
        assert!(ovf.to_string().contains("100 + 50"));
    }
}
