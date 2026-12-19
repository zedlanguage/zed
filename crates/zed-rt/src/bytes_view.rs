//! Zero-allocation borrowed or inline byte view over runtime `Bytes` values.

#![forbid(unsafe_code)]

use std::cmp::Ordering;
use std::ops::Deref;

use crate::word::SMALL_INLINE_CAP;

/// Zero-allocation byte view over a heap `BytesSlice`/`BytesBuf` or inline `SmallBytes`.
#[derive(Clone, Copy, Debug)]
pub enum BytesView<'a> {
    /// Zero-copy borrow of a heap-backed byte buffer.
    Borrowed(&'a [u8]),
    /// Inline byte payload extracted directly from a scalar [`crate::Word`].
    Inline {
        /// Zero-padded inline bytes.
        buf: [u8; SMALL_INLINE_CAP],
        /// Active byte length (`0..=14`).
        len: u8,
    },
}

impl BytesView<'_> {
    /// Returns the active byte slice of this view.
    #[inline(always)]
    #[must_use]
    pub fn as_slice(&self) -> &[u8] {
        match self {
            Self::Borrowed(s) => s,
            Self::Inline { buf, len } => &buf[..usize::from(*len)],
        }
    }
}

impl Deref for BytesView<'_> {
    type Target = [u8];

    #[inline]
    fn deref(&self) -> &[u8] {
        self.as_slice()
    }
}

impl AsRef<[u8]> for BytesView<'_> {
    #[inline]
    fn as_ref(&self) -> &[u8] {
        self.as_slice()
    }
}

impl PartialEq for BytesView<'_> {
    #[inline]
    fn eq(&self, other: &Self) -> bool {
        self.as_slice() == other.as_slice()
    }
}

impl Eq for BytesView<'_> {}

impl PartialOrd for BytesView<'_> {
    #[inline]
    fn partial_cmp(&self, other: &Self) -> Option<Ordering> {
        Some(self.cmp(other))
    }
}

impl Ord for BytesView<'_> {
    #[inline]
    fn cmp(&self, other: &Self) -> Ordering {
        self.as_slice().cmp(other.as_slice())
    }
}

macro_rules! impl_view_eq {
    ($($ty:ty),+ $(,)?) => { $(
        impl PartialEq<$ty> for BytesView<'_> {
            #[inline]
            fn eq(&self, other: &$ty) -> bool { self.as_slice() == &other[..] }
        }
    )+ };
}

impl_view_eq!([u8], &[u8], Vec<u8>);

impl<const N: usize> PartialEq<[u8; N]> for BytesView<'_> {
    #[inline]
    fn eq(&self, other: &[u8; N]) -> bool {
        self.as_slice() == other.as_slice()
    }
}

impl<const N: usize> PartialEq<&[u8; N]> for BytesView<'_> {
    #[inline]
    fn eq(&self, other: &&[u8; N]) -> bool {
        self.as_slice() == other.as_slice()
    }
}
