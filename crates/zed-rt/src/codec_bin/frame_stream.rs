//! Chunk-invariant, anti-OOM incremental streaming frame decoders:
//! [`FixedSizeDecoder`], [`LengthPrefixedDecoder`], and [`DelimitedDecoder`]
//! (`R5-01b/bin-codecs`, `design/03-03 §3.8`).

#![forbid(unsafe_code)]

use crate::codec_bin::frame::{checked_frame_len, read_length_header};
use crate::codec_bin::{BinCodecError, Endian, LengthWidth, check_and_reserve};
use crate::heap::RtHeap;

/// Owned frame emitted by a chunk-boundary streaming decoder.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct OwnedFrame {
    /// Exact payload start byte offset in base byte stream `B`.
    pub base_offset: u64,
    /// Decoded frame payload bytes.
    pub payload: Vec<u8>,
}

/// Chunk-invariant streaming decoder for `fixedSize(size)`.
#[derive(Clone, Debug)]
pub struct FixedSizeDecoder {
    size: usize,
    buf: Vec<u8>,
    frame_start: u64,
    consumed: u64,
    failed: bool,
}

impl FixedSizeDecoder {
    /// Creates a streaming `fixedSize` decoder starting at `base_offset`.
    pub fn new(size: usize, base_offset: u64) -> Result<Self, BinCodecError> {
        if size == 0 {
            return Err(BinCodecError::InvalidConfig {
                layer: "fixedSize",
                why: "frame size must be >= 1",
            });
        }
        Ok(Self {
            size,
            buf: Vec::new(),
            frame_start: base_offset,
            consumed: base_offset,
            failed: false,
        })
    }

    /// Feeds an arbitrary chunk, pushing complete [`OwnedFrame`]s into `out`.
    pub fn push_chunk(
        &mut self,
        mut chunk: &[u8],
        heap: Option<&RtHeap>,
        out: &mut Vec<OwnedFrame>,
    ) -> Result<(), BinCodecError> {
        if self.failed {
            return Err(BinCodecError::BadEncoding {
                at: self.consumed,
                layer: "fixedSize",
                why: "decoder latched after prior error",
            });
        }
        while !chunk.is_empty() {
            let need = self.size - self.buf.len();
            let take = need.min(chunk.len());
            if let Err(err) =
                check_and_reserve(heap, &mut self.buf, take, self.consumed, "fixedSize")
            {
                self.failed = true;
                return Err(err);
            }
            self.buf.extend_from_slice(&chunk[..take]);
            chunk = &chunk[take..];
            self.consumed = self.consumed.saturating_add(take as u64);
            if self.buf.len() == self.size {
                let payload = std::mem::take(&mut self.buf);
                out.push(OwnedFrame {
                    base_offset: self.frame_start,
                    payload,
                });
                self.frame_start = self.consumed;
            }
        }
        Ok(())
    }

    /// Finalizes the stream, rejecting trailing incomplete frame bytes.
    pub fn finish(&mut self) -> Result<(), BinCodecError> {
        if self.failed {
            return Err(BinCodecError::BadEncoding {
                at: self.consumed,
                layer: "fixedSize",
                why: "decoder latched after prior error",
            });
        }
        if !self.buf.is_empty() {
            self.failed = true;
            return Err(BinCodecError::Truncated {
                at: self.frame_start,
                layer: "fixedSize",
                need: self.size,
                have: self.buf.len(),
            });
        }
        Ok(())
    }
}

/// Chunk-invariant anti-OOM streaming decoder for `lengthPrefixed(width, endian, max_frame_len)`.
///
/// Validates both `max_frame_len` and optional [`RtHeap`] budget on header arrival and
/// allocates payload bytes incrementally as chunks arrive (never eagerly reserving
/// an unverified declared length before payload bytes arrive).
#[derive(Clone, Debug)]
pub struct LengthPrefixedDecoder {
    width: LengthWidth,
    endian: Endian,
    max_frame_len: u64,
    hdr_buf: [u8; 8],
    hdr_len: usize,
    header_start: u64,
    target_len: Option<usize>,
    payload_start: u64,
    payload: Vec<u8>,
    consumed: u64,
    failed: bool,
}

impl LengthPrefixedDecoder {
    /// Creates a streaming `lengthPrefixed` decoder starting at `base_offset`.
    #[must_use]
    pub const fn new(
        width: LengthWidth,
        endian: Endian,
        max_frame_len: u64,
        base_offset: u64,
    ) -> Self {
        Self {
            width,
            endian,
            max_frame_len,
            hdr_buf: [0u8; 8],
            hdr_len: 0,
            header_start: base_offset,
            target_len: None,
            payload_start: base_offset,
            payload: Vec::new(),
            consumed: base_offset,
            failed: false,
        }
    }

    /// Feeds an arbitrary byte chunk, enforcing `max_frame_len` and optional [`RtHeap`]
    /// budget before allocating payload storage.
    pub fn push_chunk(
        &mut self,
        mut chunk: &[u8],
        heap: Option<&RtHeap>,
        out: &mut Vec<OwnedFrame>,
    ) -> Result<(), BinCodecError> {
        if self.failed {
            return Err(BinCodecError::BadEncoding {
                at: self.consumed,
                layer: "lengthPrefixed",
                why: "decoder latched after prior error",
            });
        }
        while !chunk.is_empty() {
            if let Some(target) = self.target_len {
                let need = target - self.payload.len();
                let take = need.min(chunk.len());
                if let Err(err) = check_and_reserve(
                    heap,
                    &mut self.payload,
                    take,
                    self.consumed,
                    "lengthPrefixed",
                ) {
                    self.failed = true;
                    return Err(err);
                }
                self.payload.extend_from_slice(&chunk[..take]);
                chunk = &chunk[take..];
                self.consumed = self.consumed.saturating_add(take as u64);
                if self.payload.len() == target {
                    self.emit_frame(out);
                }
            } else {
                let hdr_need = self.width.byte_len() - self.hdr_len;
                let take = hdr_need.min(chunk.len());
                self.hdr_buf[self.hdr_len..self.hdr_len + take].copy_from_slice(&chunk[..take]);
                self.hdr_len += take;
                chunk = &chunk[take..];
                self.consumed = self.consumed.saturating_add(take as u64);
                if self.hdr_len == self.width.byte_len() {
                    self.begin_payload(heap, out)?;
                }
            }
        }
        Ok(())
    }

    /// Finalizes the stream, rejecting truncated headers or payloads.
    pub fn finish(&mut self) -> Result<(), BinCodecError> {
        if self.failed {
            return Err(BinCodecError::BadEncoding {
                at: self.consumed,
                layer: "lengthPrefixed",
                why: "decoder latched after prior error",
            });
        }
        if let Some(target) = self.target_len {
            self.failed = true;
            return Err(BinCodecError::Truncated {
                at: self.payload_start,
                layer: "lengthPrefixed",
                need: target,
                have: self.payload.len(),
            });
        }
        if self.hdr_len > 0 {
            self.failed = true;
            return Err(BinCodecError::Truncated {
                at: self.header_start,
                layer: "lengthPrefixed",
                need: self.width.byte_len(),
                have: self.hdr_len,
            });
        }
        Ok(())
    }

    fn begin_payload(
        &mut self,
        heap: Option<&RtHeap>,
        out: &mut Vec<OwnedFrame>,
    ) -> Result<(), BinCodecError> {
        let len = read_length_header(
            &self.hdr_buf[..self.width.byte_len()],
            self.width,
            self.endian,
        );
        let len_usize = match checked_frame_len(len, self.max_frame_len, self.header_start) {
            Ok(v) => v,
            Err(err) => {
                self.failed = true;
                return Err(err);
            }
        };
        self.payload_start = self.consumed;
        if let Some(h) = heap
            && h.check_budget(len_usize).is_err()
        {
            self.failed = true;
            return Err(BinCodecError::BudgetExceeded {
                at: self.payload_start,
                layer: "lengthPrefixed",
                requested: len_usize,
            });
        }
        if len_usize == 0 {
            self.hdr_len = 0;
            self.header_start = self.consumed;
            out.push(OwnedFrame {
                base_offset: self.payload_start,
                payload: Vec::new(),
            });
            return Ok(());
        }
        self.target_len = Some(len_usize);
        Ok(())
    }

    fn emit_frame(&mut self, out: &mut Vec<OwnedFrame>) {
        let payload = std::mem::take(&mut self.payload);
        out.push(OwnedFrame {
            base_offset: self.payload_start,
            payload,
        });
        self.target_len = None;
        self.hdr_len = 0;
        self.header_start = self.consumed;
    }
}

/// Chunk-invariant bounded streaming decoder for `delimited(delimiter, max_frame_len)`.
#[derive(Clone, Debug)]
pub struct DelimitedDecoder {
    delimiter: u8,
    max_frame_len: usize,
    buf: Vec<u8>,
    frame_start: u64,
    consumed: u64,
    failed: bool,
}

impl DelimitedDecoder {
    /// Creates a streaming `delimited` decoder starting at `base_offset`.
    #[must_use]
    pub const fn new(delimiter: u8, max_frame_len: usize, base_offset: u64) -> Self {
        Self {
            delimiter,
            max_frame_len,
            buf: Vec::new(),
            frame_start: base_offset,
            consumed: base_offset,
            failed: false,
        }
    }

    /// Feeds an arbitrary chunk, pushing delimiter-terminated frames into `out`.
    pub fn push_chunk(
        &mut self,
        mut chunk: &[u8],
        heap: Option<&RtHeap>,
        out: &mut Vec<OwnedFrame>,
    ) -> Result<(), BinCodecError> {
        if self.failed {
            return Err(BinCodecError::BadEncoding {
                at: self.consumed,
                layer: "delimited",
                why: "decoder latched after prior error",
            });
        }
        while !chunk.is_empty() {
            let room = self.max_frame_len.saturating_sub(self.buf.len());
            let scan_len = chunk.len().min(room.saturating_add(1));
            if let Some(pos) = chunk[..scan_len].iter().position(|&b| b == self.delimiter) {
                if pos > 0 {
                    if let Err(err) =
                        check_and_reserve(heap, &mut self.buf, pos, self.consumed, "delimited")
                    {
                        self.failed = true;
                        return Err(err);
                    }
                    self.buf.extend_from_slice(&chunk[..pos]);
                }
                self.consumed = self.consumed.saturating_add((pos + 1) as u64);
                chunk = &chunk[pos + 1..];
                let payload = std::mem::take(&mut self.buf);
                out.push(OwnedFrame {
                    base_offset: self.frame_start,
                    payload,
                });
                self.frame_start = self.consumed;
            } else {
                if chunk.len() > room {
                    self.failed = true;
                    return Err(BinCodecError::FrameTooLarge {
                        at: self.frame_start,
                        layer: "delimited",
                        len: (self.max_frame_len as u64).saturating_add(1),
                        max: self.max_frame_len as u64,
                    });
                }
                if let Err(err) =
                    check_and_reserve(heap, &mut self.buf, chunk.len(), self.consumed, "delimited")
                {
                    self.failed = true;
                    return Err(err);
                }
                self.buf.extend_from_slice(chunk);
                self.consumed = self.consumed.saturating_add(chunk.len() as u64);
                chunk = &[];
            }
        }
        Ok(())
    }

    /// Finalizes the stream, failing closed if unterminated trailing bytes remain.
    pub fn finish(&mut self) -> Result<(), BinCodecError> {
        if self.failed {
            return Err(BinCodecError::BadEncoding {
                at: self.consumed,
                layer: "delimited",
                why: "decoder latched after prior error",
            });
        }
        if !self.buf.is_empty() {
            self.failed = true;
            return Err(BinCodecError::Truncated {
                at: self.consumed,
                layer: "delimited",
                need: 1,
                have: 0,
            });
        }
        Ok(())
    }
}
