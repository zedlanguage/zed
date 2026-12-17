//! Canonical BLAKE3 digests for live-patch signatures, capability grants,
//! W^X code pages, and value-content `RtHeap` `OwnedWord`s (`design/05-08 §2.2, §3.1`).

#![forbid(unsafe_code)]

use std::collections::BTreeSet;

use zed_hash::{Digest, Hasher};
use zed_rt::port_net::NetGrant;
use zed_rt::{ObjTag, OwnedWord, PortCaps, RtHeap};

use crate::live_patch::types::{FnSlotId, LivePatchError};

/// Computes canonical BLAKE3 signature digest over type signature, external effect flags,
/// and all 12 [`PortCaps`] fields (`stdin..pmu`, `read_paths`, `write_paths`, `net_connect`,
/// `net_listen`, `proc_spawn`, `env_vars`).
#[must_use]
pub fn compute_sig_hash(
    canonical_sig: &str,
    reads_external: bool,
    writes_external: bool,
    caps: &PortCaps,
) -> Digest {
    let mut h = Hasher::with_domain("zed.live_patch.sig.v1");
    h.write_str(canonical_sig);
    h.write_u8(u8::from(reads_external));
    h.write_u8(u8::from(writes_external));
    let mask = u8::from(caps.stdin)
        | (u8::from(caps.stdout) << 1)
        | (u8::from(caps.stderr) << 2)
        | (u8::from(caps.clock) << 3)
        | (u8::from(caps.log) << 4)
        | (u8::from(caps.pmu) << 5);
    h.write_u8(mask);
    hash_str_set(&mut h, &caps.read_paths);
    hash_str_set(&mut h, &caps.write_paths);
    hash_net_grants(&mut h, &caps.net_connect);
    hash_net_grants(&mut h, &caps.net_listen);
    h.write_u64(caps.proc_spawn.len() as u64);
    for grant in &caps.proc_spawn {
        h.write_str(&grant.executable);
        hash_str_set(&mut h, &grant.allowed_env);
    }
    hash_str_set(&mut h, &caps.env_vars);
    h.finish()
}

fn hash_str_set(h: &mut Hasher, set: &BTreeSet<String>) {
    h.write_u64(set.len() as u64);
    for item in set {
        h.write_str(item);
    }
}

fn hash_net_grants(h: &mut Hasher, grants: &BTreeSet<NetGrant>) {
    h.write_u64(grants.len() as u64);
    for grant in grants {
        h.write_str(&format!("{:?}", grant.host));
        h.write_u32(u32::from(grant.ports.start));
        h.write_u32(u32::from(grant.ports.end));
    }
}

/// Computes canonical BLAKE3 body digest over normalized α-invariant IR bytes.
#[must_use]
pub fn compute_body_alpha_hash(canonical_ir: &[u8]) -> Digest {
    let mut h = Hasher::with_domain("zed.live_patch.alpha.v1");
    h.write_bytes(canonical_ir);
    h.finish()
}

/// Computes sealed W^X code page integrity digest.
#[must_use]
pub fn compute_code_page_digest(slot: FnSlotId, version: u64, alpha_hash: Digest) -> Digest {
    let mut h = Hasher::with_domain("zed.live_patch.wx_page.v1");
    h.write_u32(slot.0);
    h.write_u64(version);
    h.write_bytes(alpha_hash.as_bytes());
    h.finish()
}

fn map_rt_err(err: zed_rt::RtError) -> LivePatchError {
    LivePatchError::HeapError(err.to_string())
}

/// Computes deterministic value-content BLAKE3 digest of a live `RtHeap` [`OwnedWord`].
///
/// Inspects every value heap tag (`Rope`, `Bytes`, `BigInt`, `Range`, `AtomPayload`,
/// `Tuple`, `Array`, `PVecRoot`, `PamSeq`, `PSet`, `PMap`, `Record`) structurally by
/// content so separately allocated equal values always hash identically.
pub fn compute_word_digest(heap: &RtHeap, word: &OwnedWord) -> Result<Digest, LivePatchError> {
    let mut h = Hasher::with_domain("zed.live_patch.word.v1");
    let root = word.as_ref(heap).map_err(map_rt_err)?;
    let mut stack = vec![root];
    while let Some(cur) = stack.pop() {
        if cur.is_small_str() {
            h.write_u8(1);
            h.write_u8(ObjTag::RopeLeaf as u8);
            let s = heap.inspect_rope_to_string(cur).map_err(map_rt_err)?;
            h.write_str(&s);
            continue;
        }
        if cur.is_small_bytes() {
            h.write_u8(1);
            h.write_u8(ObjTag::BytesSlice as u8);
            let bs = heap.inspect_bytes(cur).map_err(map_rt_err)?;
            h.write_bytes(&bs);
            continue;
        }
        if !cur.is_heap_ptr() {
            h.write_u8(0);
            h.write_u64(cur.tag());
            h.write_u64(cur.payload_bits());
            continue;
        }
        let tag = heap.inspect_obj_tag(cur).map_err(map_rt_err)?;
        let norm_tag = if tag == ObjTag::FlatMap {
            ObjTag::PMap
        } else {
            tag
        };
        h.write_u8(1);
        h.write_u8(norm_tag as u8);
        hash_heap_children(heap, cur, tag, &mut h, &mut stack).map_err(map_rt_err)?;
    }
    Ok(h.finish())
}

fn hash_heap_children<'a>(
    heap: &'a RtHeap,
    cur: zed_rt::WordRef<'a>,
    tag: ObjTag,
    h: &mut Hasher,
    stack: &mut Vec<zed_rt::WordRef<'a>>,
) -> Result<(), zed_rt::RtError> {
    match tag {
        ObjTag::RopeLeaf | ObjTag::RopeConcat => {
            heap.inspect_rope_to_string(cur).map(|s| h.write_str(&s))
        }
        ObjTag::BytesSlice | ObjTag::BytesBuf => {
            heap.inspect_bytes(cur).map(|bs| h.write_bytes(&bs))
        }
        ObjTag::BigInt => heap.inspect_bigint(cur).map(|(sign, limbs)| {
            h.write_u8(sign.to_ne_bytes()[0]);
            h.write_u64(limbs.len() as u64);
            for &limb in limbs {
                h.write_u64(limb);
            }
        }),
        ObjTag::Range | ObjTag::IntervalSet => hash_range_or_interval_set(heap, cur, tag, h),
        ObjTag::AtomPayload => heap.inspect_atom_payload(cur).map(|(atom_id, payload)| {
            h.write_u32(atom_id);
            stack.push(payload);
        }),
        ObjTag::Tuple
        | ObjTag::Array
        | ObjTag::FlatI64
        | ObjTag::FlatF64
        | ObjTag::PVecRoot
        | ObjTag::PamSeq
        | ObjTag::PSet => {
            let res = match tag {
                ObjTag::Tuple => heap.inspect_tuple_items(cur),
                ObjTag::Array => heap.inspect_array_items(cur),
                ObjTag::FlatI64 | ObjTag::FlatF64 => heap.inspect_flat_items(cur),
                ObjTag::PVecRoot => heap.inspect_pvec_items(cur),
                ObjTag::PamSeq => heap.inspect_pam_seq_items(cur),
                _ => heap.inspect_pset_items(cur),
            };
            res.map(|items| {
                h.write_u64(items.len() as u64);
                for item in items.into_iter().rev() {
                    stack.push(item);
                }
            })
        }
        ObjTag::PMap | ObjTag::FlatMap => heap.inspect_pmap_entries(cur).map(|entries| {
            h.write_u64(entries.len() as u64);
            for (k, v) in entries.into_iter().rev() {
                stack.push(v);
                stack.push(k);
            }
        }),
        ObjTag::Record => heap.inspect_record_fields(cur).map(|fields| {
            h.write_u64(fields.len() as u64);
            for (fid, val) in fields.into_iter().rev() {
                h.write_u32(fid);
                stack.push(val);
            }
        }),
        ObjTag::Closure => heap.inspect_closure_parts(cur).map(|(code, arity, caps)| {
            h.write_u64(code);
            h.write_u32(u32::from(arity));
            h.write_u64(caps.len() as u64);
            for c in caps.into_iter().rev() {
                stack.push(c);
            }
        }),
        ObjTag::PVecNode | ObjTag::PMapNode | ObjTag::PamSeqNode => {
            Err(zed_rt::RtError::RefCount {
                reason: "internal collection node cannot be content-hashed directly",
            })
        }
    }
}

fn hash_range_or_interval_set(
    heap: &RtHeap,
    cur: zed_rt::WordRef<'_>,
    tag: ObjTag,
    h: &mut Hasher,
) -> Result<(), zed_rt::RtError> {
    if tag == ObjTag::Range {
        heap.inspect_range(cur).map(|rb| {
            h.write_u64(rb.start.cast_unsigned());
            h.write_u64(rb.end.cast_unsigned());
            h.write_u64(rb.step.cast_unsigned());
            h.write_u64(rb.flags);
        })
    } else {
        heap.inspect_interval_set(cur).map(|ivs| {
            h.write_u64(ivs.len() as u64);
            for iv in ivs {
                h.write_u64(iv.lo.cast_unsigned());
                h.write_u64(iv.hi.cast_unsigned());
            }
        })
    }
}

#[cfg(test)]
mod digest_cov_tests {
    use super::*;

    #[test]
    fn compute_word_digest_covers_bytes_interval_set_and_pmap() {
        let mut heap = RtHeap::new();
        let bytes = heap.alloc_bytes_owned(b"hello-zed").expect("bytes");
        let d_bytes = compute_word_digest(&heap, &bytes).expect("hash bytes");
        assert_eq!(
            d_bytes,
            compute_word_digest(&heap, &bytes).expect("det bytes")
        );

        let ivs = heap
            .alloc_interval_set_owned(&[(0, 5), (10, 20)])
            .expect("ivs");
        assert!(compute_word_digest(&heap, &ivs).is_ok());

        let k = OwnedWord::int(7);
        let v = OwnedWord::int(99);
        let pmap = heap.alloc_pmap_owned(&[(&k, &v)]).expect("pmap");
        assert!(compute_word_digest(&heap, &pmap).is_ok());

        let mut h = Hasher::with_domain("zed.test.digest.v1");
        let mut st = Vec::new();
        let wref = bytes.as_ref(&heap).expect("ref");
        assert!(hash_heap_children(&heap, wref, ObjTag::PVecNode, &mut h, &mut st).is_err());

        let _ = heap.release(bytes);
        let _ = heap.release(ivs);
        let _ = heap.release(pmap);
        let _ = heap.release(k);
        let _ = heap.release(v);
        assert_eq!(heap.live_objects(), 0);
    }
}
