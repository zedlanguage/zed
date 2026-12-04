//! Exact base-byte offset composition across arbitrarily deep stacked `then`
//! codec layers (`design/03-03 §3.8`).
//!
//! Ensures `#badEncoding(at:, ...)`, `#syntaxError(pos:, open:, ...)`, and
//! `#parseError(pos:, open:, ...)` ALWAYS report byte offsets in `B` from the
//! base input stream, never local character indices or stripped-line offsets.

#![forbid(unsafe_code)]

use std::fmt;

use zed_intern::SymId;

/// Errors returned when constructing or applying a codec layer offset map.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum OffsetMapError {
    /// Piecewise offset table had zero segments.
    EmptySegments,
    /// Piecewise segments were not strictly increasing in `local_start` or
    /// non-decreasing in `base_start`.
    NonMonotoneSegments {
        /// Index of the offending segment (`>= 1`).
        index: usize,
    },
    /// `local_offset` fell before the first segment's `local_start`.
    LocalBeforeStart {
        /// Queried local offset.
        local: u64,
        /// Minimum covered `local_start`.
        first_start: u64,
    },
    /// Base-byte offset calculation overflowed `u64`.
    OffsetOverflow,
}

impl fmt::Display for OffsetMapError {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        match self {
            Self::EmptySegments => f.write_str("piecewise codec offset map must not be empty"),
            Self::NonMonotoneSegments { index } => {
                write!(f, "codec offset segment {index} violates monotonicity")
            }
            Self::LocalBeforeStart { local, first_start } => write!(
                f,
                "local offset {local} precedes first codec segment start {first_start}"
            ),
            Self::OffsetOverflow => f.write_str("base-byte codec offset overflowed u64"),
        }
    }
}

impl std::error::Error for OffsetMapError {}

/// One affine piece mapping local offsets `>= local_start` to parent offsets
/// `base_start + (local - local_start) * byte_stride`.
#[derive(Clone, Copy, Debug, PartialEq, Eq, Hash)]
pub struct OffsetSegment {
    /// Inclusive starting local offset in this layer's decoded stream.
    pub local_start: u64,
    /// Corresponding starting offset in the parent layer's wire stream.
    pub base_start: u64,
    /// Parent units per local unit inside this piece (e.g. `1` for ASCII, `3` for 3-byte UTF-8).
    pub byte_stride: u64,
}

/// Monotone position map from one codec layer's decoded coordinate space back
/// to its immediate parent layer's wire coordinate space.
#[derive(Clone, Debug, PartialEq, Eq)]
pub enum LayerOffsetMap {
    /// `O(1)` zero-allocation closed-form map: `parent = base_start + local * stride`.
    /// Covers identity (`0, 1`), `fixedSize(n)` (`0, n`), `utf32Text` (`0, 4`),
    /// and framed payload slices (`header_bytes, 1`).
    Affine {
        /// Starting offset in parent coordinates.
        base_start: u64,
        /// Constant stride in parent units per local unit.
        stride: u64,
    },
    /// `O(log S)` zero-allocation lookup over strictly sorted monotone segments.
    /// Covers variable-width layers (`utf8Text`, `lines()` stripping `\r\n`, `csv`, `escaped`).
    PiecewiseLinear {
        /// Strictly increasing `local_start`, non-decreasing `base_start` pieces.
        segments: Vec<OffsetSegment>,
    },
}

impl LayerOffsetMap {
    /// Identity map (`parent == local`).
    #[must_use]
    pub const fn identity() -> Self {
        Self::Affine {
            base_start: 0,
            stride: 1,
        }
    }

    /// Closed-form affine map (`parent = base_start + local * stride`).
    #[must_use]
    pub const fn affine(base_start: u64, stride: u64) -> Self {
        Self::Affine { base_start, stride }
    }

    /// Validates and constructs a piecewise-linear monotone offset map.
    pub fn piecewise(segments: Vec<OffsetSegment>) -> Result<Self, OffsetMapError> {
        if segments.is_empty() {
            return Err(OffsetMapError::EmptySegments);
        }
        for i in 1..segments.len() {
            let prev = segments[i - 1];
            let cur = segments[i];
            if cur.local_start <= prev.local_start {
                return Err(OffsetMapError::NonMonotoneSegments { index: i });
            }
            let prev_end_base = (cur.local_start - prev.local_start)
                .checked_mul(prev.byte_stride)
                .and_then(|d| prev.base_start.checked_add(d))
                .ok_or(OffsetMapError::OffsetOverflow)?;
            if cur.base_start < prev_end_base {
                return Err(OffsetMapError::NonMonotoneSegments { index: i });
            }
        }
        Ok(Self::PiecewiseLinear { segments })
    }

    /// Maps a `local` coordinate in this layer to its parent layer coordinate
    /// with zero heap allocation and checked `u64` arithmetic.
    pub fn map_to_parent(&self, local: u64) -> Result<u64, OffsetMapError> {
        match self {
            Self::Affine { base_start, stride } => local
                .checked_mul(*stride)
                .and_then(|scaled| base_start.checked_add(scaled))
                .ok_or(OffsetMapError::OffsetOverflow),
            Self::PiecewiseLinear { segments } => {
                let first = segments.first().ok_or(OffsetMapError::EmptySegments)?;
                if local < first.local_start {
                    return Err(OffsetMapError::LocalBeforeStart {
                        local,
                        first_start: first.local_start,
                    });
                }
                let idx = segments.partition_point(|s| s.local_start <= local) - 1;
                let seg = segments[idx];
                let delta = local - seg.local_start;
                delta
                    .checked_mul(seg.byte_stride)
                    .and_then(|scaled| seg.base_start.checked_add(scaled))
                    .ok_or(OffsetMapError::OffsetOverflow)
            }
        }
    }
}

/// One `#open(rule: Utf8String, pos: int)` diagnostic frame (`design/03-03 §3.8`).
#[derive(Clone, Copy, Debug, PartialEq, Eq, Hash)]
pub struct OpenRuleFrame {
    /// Interned grammar rule name.
    pub rule: SymId,
    /// Offset (local before remapping, base byte in `B` after remapping).
    pub pos: u64,
}

/// Structured codec failure position payload across the three fixed prelude atoms.
#[derive(Clone, Debug, PartialEq, Eq)]
pub enum CodecDiagnosticPos {
    /// `#badEncoding(at: int, layer: Utf8String, why: Utf8String)`.
    BadEncoding {
        /// Byte offset `at`.
        at: u64,
        /// Layer name.
        layer: SymId,
        /// Failure reason.
        why: SymId,
    },
    /// `#syntaxError(pos: int, expected: [Utf8String], open: [#open(...)])`.
    SyntaxError {
        /// Byte offset `pos`.
        pos: u64,
        /// Open grammar rule frames.
        open: Vec<OpenRuleFrame>,
    },
    /// `#parseError(pos: int, expected: [Utf8String], open: [#open(...)], msg: Utf8String)`.
    ParseError {
        /// Byte offset `pos`.
        pos: u64,
        /// Open grammar rule frames.
        open: Vec<OpenRuleFrame>,
    },
}

impl CodecDiagnosticPos {
    /// Returns the primary `at`/`pos` offset carried by this diagnostic.
    #[must_use]
    pub const fn offset(&self) -> u64 {
        match self {
            Self::BadEncoding { at, .. } => *at,
            Self::SyntaxError { pos, .. } | Self::ParseError { pos, .. } => *pos,
        }
    }
}

/// Ordered bottom-to-top stack of [`LayerOffsetMap`]s for composed `then` codecs.
///
/// Layer `0` sits directly on top of the base byte stream `B`; `layers.last()`
/// is the topmost decoded layer.
#[derive(Clone, Debug, Default, PartialEq, Eq)]
pub struct OffsetStack {
    layers: Vec<LayerOffsetMap>,
}

impl OffsetStack {
    /// Creates an empty (identity) offset stack.
    #[must_use]
    pub const fn new() -> Self {
        Self { layers: Vec::new() }
    }

    /// Creates a single-layer offset stack.
    #[must_use]
    pub fn single(layer: LayerOffsetMap) -> Self {
        Self {
            layers: vec![layer],
        }
    }

    /// Pushes a new outer codec layer onto the top of the stack.
    pub fn push_layer(&mut self, layer: LayerOffsetMap) {
        self.layers.push(layer);
    }

    /// Composes `bottom.then(top)` so `top` coordinates map through `top` then `bottom`
    /// all the way down to base bytes `B`.
    #[must_use]
    pub fn compose(&self, top: &Self) -> Self {
        let mut layers = Vec::with_capacity(self.layers.len() + top.layers.len());
        layers.extend_from_slice(&self.layers);
        layers.extend_from_slice(&top.layers);
        Self { layers }
    }

    /// Number of stacked offset layers.
    #[must_use]
    pub fn depth(&self) -> usize {
        self.layers.len()
    }

    /// Returns `true` when no layers are stacked (identity map).
    #[must_use]
    pub fn is_empty(&self) -> bool {
        self.layers.is_empty()
    }

    /// Maps `top_local` from the topmost codec layer back to its exact base byte
    /// offset in `B` with zero heap allocation.
    pub fn map_to_base_byte(&self, top_local: u64) -> Result<u64, OffsetMapError> {
        let mut cur = top_local;
        for layer in self.layers.iter().rev() {
            cur = layer.map_to_parent(cur)?;
        }
        Ok(cur)
    }

    /// Remaps every `#open(rule:, pos:)` frame in place with zero heap allocation.
    pub fn remap_open_frames_in_place(
        &self,
        frames: &mut [OpenRuleFrame],
    ) -> Result<(), OffsetMapError> {
        for frame in frames {
            frame.pos = self.map_to_base_byte(frame.pos)?;
        }
        Ok(())
    }

    /// Remaps a codec failure payload (`#badEncoding`, `#syntaxError`, `#parseError`)
    /// so `at`/`pos` and all `#open` frame positions are exact base byte offsets in `B`.
    pub fn remap_diagnostic_to_base(
        &self,
        diag: &CodecDiagnosticPos,
    ) -> Result<CodecDiagnosticPos, OffsetMapError> {
        match diag {
            CodecDiagnosticPos::BadEncoding { at, layer, why } => {
                Ok(CodecDiagnosticPos::BadEncoding {
                    at: self.map_to_base_byte(*at)?,
                    layer: *layer,
                    why: *why,
                })
            }
            CodecDiagnosticPos::SyntaxError { pos, open } => {
                let mut remapped = open.clone();
                self.remap_open_frames_in_place(&mut remapped)?;
                Ok(CodecDiagnosticPos::SyntaxError {
                    pos: self.map_to_base_byte(*pos)?,
                    open: remapped,
                })
            }
            CodecDiagnosticPos::ParseError { pos, open } => {
                let mut remapped = open.clone();
                self.remap_open_frames_in_place(&mut remapped)?;
                Ok(CodecDiagnosticPos::ParseError {
                    pos: self.map_to_base_byte(*pos)?,
                    open: remapped,
                })
            }
        }
    }
}
