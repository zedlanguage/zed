//! Zero-allocation leaf string (`SmallString` / `RopeLeaf` / `RopeConcat`) and
//! bytes (`SmallBytes` / `BytesBuf` / `BytesSlice`) canonical comparison helpers.

use std::cmp::Ordering;
use std::ptr::NonNull;

use crate::heap::{ObjTag, RcHeader, RtError, RtHeap};
use crate::word::Word;
use crate::word_cmp_key::RopeStack;

impl RtHeap {
    fn heap_tag_and_ptr(&self, w: Word) -> Result<Option<(NonNull<RcHeader>, ObjTag)>, RtError> {
        if !w.is_heap_ptr() {
            return Ok(None);
        }
        let (ptr, hdr) = self.live_ptr_and_header(w)?;
        Ok(Some((ptr, hdr.tag)))
    }

    pub(crate) fn try_cmp_str_or_bytes_fast(
        &self,
        a: Word,
        b: Word,
    ) -> Result<Option<Ordering>, RtError> {
        if a.is_small_str() && b.is_small_str() {
            let (ba, la) = a.unpack_small_bytes();
            let (bb, lb) = b.unpack_small_bytes();
            return Ok(Some(ba[..la].cmp(&bb[..lb])));
        }
        if a.is_small_bytes() && b.is_small_bytes() {
            let (ba, la) = a.unpack_small_bytes();
            let (bb, lb) = b.unpack_small_bytes();
            return Ok(Some(ba[..la].cmp(&bb[..lb])));
        }
        let ha = self.heap_tag_and_ptr(a)?;
        let hb = self.heap_tag_and_ptr(b)?;
        match (
            a.is_small_str(),
            a.is_small_bytes(),
            ha,
            b.is_small_str(),
            b.is_small_bytes(),
            hb,
        ) {
            (true, _, _, _, _, Some((pb, ObjTag::RopeLeaf | ObjTag::RopeConcat))) => {
                let (ba, la) = a.unpack_small_bytes();
                Ok(Some(self.cmp_slice_vs_rope(&ba[..la], pb)))
            }
            (_, _, Some((pa, ObjTag::RopeLeaf | ObjTag::RopeConcat)), true, _, _) => {
                let (bb, lb) = b.unpack_small_bytes();
                Ok(Some(self.cmp_slice_vs_rope(&bb[..lb], pa).reverse()))
            }
            (_, true, _, _, _, Some((pb, ObjTag::BytesBuf | ObjTag::BytesSlice))) => {
                let (ba, la) = a.unpack_small_bytes();
                Ok(Some(ba[..la].cmp(self.bytes_slice_from_ptr(pb))))
            }
            (_, _, Some((pa, ObjTag::BytesBuf | ObjTag::BytesSlice)), _, true, _) => {
                let (bb, lb) = b.unpack_small_bytes();
                Ok(Some(self.bytes_slice_from_ptr(pa).cmp(&bb[..lb])))
            }
            (
                _,
                _,
                Some((pa, ObjTag::RopeLeaf | ObjTag::RopeConcat)),
                _,
                _,
                Some((pb, ObjTag::RopeLeaf | ObjTag::RopeConcat)),
            ) => Ok(Some(self.cmp_ropes(pa, pb))),
            (
                _,
                _,
                Some((pa, ObjTag::BytesBuf | ObjTag::BytesSlice)),
                _,
                _,
                Some((pb, ObjTag::BytesBuf | ObjTag::BytesSlice)),
            ) => Ok(Some(
                self.bytes_slice_from_ptr(pa)
                    .cmp(self.bytes_slice_from_ptr(pb)),
            )),
            (_, _, Some((pa, ObjTag::FlatI64)), _, _, Some((pb, ObjTag::FlatI64))) => {
                Ok(Some(self.flat_cmp_same_ptr(pa, pb, ObjTag::FlatI64)))
            }
            (_, _, Some((pa, ObjTag::FlatF64)), _, _, Some((pb, ObjTag::FlatF64))) => {
                Ok(Some(self.flat_cmp_same_ptr(pa, pb, ObjTag::FlatF64)))
            }
            _ => Ok(None),
        }
    }

    pub(crate) fn cmp_any_str(
        &self,
        a: Word,
        pa: Option<NonNull<RcHeader>>,
        b: Word,
        pb: Option<NonNull<RcHeader>>,
    ) -> Ordering {
        match (pa, pb) {
            (Some(xa), Some(xb)) => self.cmp_ropes(xa, xb),
            (None, Some(xb)) => {
                let (ba, la) = a.unpack_small_bytes();
                self.cmp_slice_vs_rope(&ba[..la], xb)
            }
            (Some(xa), None) => {
                let (bb, lb) = b.unpack_small_bytes();
                self.cmp_slice_vs_rope(&bb[..lb], xa).reverse()
            }
            (None, None) => {
                let (ba, la) = a.unpack_small_bytes();
                let (bb, lb) = b.unpack_small_bytes();
                ba[..la].cmp(&bb[..lb])
            }
        }
    }

    pub(crate) fn cmp_any_bytes(
        &self,
        a: Word,
        pa: Option<NonNull<RcHeader>>,
        b: Word,
        pb: Option<NonNull<RcHeader>>,
    ) -> Ordering {
        match (pa, pb) {
            (Some(xa), Some(xb)) => self
                .bytes_slice_from_ptr(xa)
                .cmp(self.bytes_slice_from_ptr(xb)),
            (None, Some(xb)) => {
                let (ba, la) = a.unpack_small_bytes();
                ba[..la].cmp(self.bytes_slice_from_ptr(xb))
            }
            (Some(xa), None) => {
                let (bb, lb) = b.unpack_small_bytes();
                self.bytes_slice_from_ptr(xa).cmp(&bb[..lb])
            }
            (None, None) => {
                let (ba, la) = a.unpack_small_bytes();
                let (bb, lb) = b.unpack_small_bytes();
                ba[..la].cmp(&bb[..lb])
            }
        }
    }

    fn cmp_slice_vs_rope(&self, mut lhs: &[u8], rope: NonNull<RcHeader>) -> Ordering {
        let mut sb = RopeStack::new(rope);
        loop {
            let chunk = self.next_rope_chunk(&mut sb);
            if chunk.is_empty() || lhs.is_empty() {
                return (!lhs.is_empty()).cmp(&!chunk.is_empty());
            }
            let n = lhs.len().min(chunk.len());
            let ord = lhs[..n].cmp(&chunk[..n]);
            if ord != Ordering::Equal {
                return ord;
            }
            lhs = &lhs[n..];
            if n < chunk.len() {
                return Ordering::Less;
            }
        }
    }

    fn cmp_ropes(&self, a: NonNull<RcHeader>, b: NonNull<RcHeader>) -> Ordering {
        let (ha, hb) = (self.header_ref(a), self.header_ref(b));
        if ha.tag == ObjTag::RopeLeaf && hb.tag == ObjTag::RopeLeaf {
            return self
                .bytes_slice_raw(a, ha.len as usize)
                .cmp(self.bytes_slice_raw(b, hb.len as usize));
        }
        let (mut sa, mut sb) = (RopeStack::new(a), RopeStack::new(b));
        let (mut chunk_a, mut chunk_b): (&[u8], &[u8]) = (&[], &[]);
        loop {
            if chunk_a.is_empty() {
                chunk_a = self.next_rope_chunk(&mut sa);
            }
            if chunk_b.is_empty() {
                chunk_b = self.next_rope_chunk(&mut sb);
            }
            if chunk_a.is_empty() || chunk_b.is_empty() {
                return (!chunk_a.is_empty()).cmp(&!chunk_b.is_empty());
            }
            let n = chunk_a.len().min(chunk_b.len());
            let ord = chunk_a[..n].cmp(&chunk_b[..n]);
            if ord != Ordering::Equal {
                return ord;
            }
            chunk_a = &chunk_a[n..];
            chunk_b = &chunk_b[n..];
        }
    }

    fn next_rope_chunk(&self, stack: &mut RopeStack) -> &[u8] {
        while let Some(ptr) = stack.pop() {
            let hdr = self.header_ref(ptr);
            if hdr.tag == ObjTag::RopeConcat {
                let body = self.concat_body_ref(ptr);
                if let Some(rp) = Self::opt_ptr(body.right) {
                    stack.push(rp);
                }
                if let Some(lp) = Self::opt_ptr(body.left) {
                    stack.push(lp);
                }
            } else {
                return self.bytes_slice_raw(ptr, hdr.len as usize);
            }
        }
        &[]
    }
}
