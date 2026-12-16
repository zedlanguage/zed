//! TLS 1.3 cipher suite primitives (`TLS_CHACHA20_POLY1305_SHA256`, X25519,
//! HMAC-SHA256, HKDF-SHA256, and RFC 8446 §7.1 `HKDF-Expand-Label`) built on
//! `crate::codec_archive::sha256` (`R9-02c/ring2-crypto`).

#![forbid(unsafe_code)]

use crate::codec_archive::sha256;
use crate::tls_chain::sig::ct_eq_bytes;

pub use crate::tls_tcp::x25519::{X25519_BASEPOINT, x25519, x25519_public_key};

/// Overwrites `buf` with zeroes and pins the zeroed buffer behind a compiler barrier.
#[inline]
pub fn wipe_bytes(buf: &mut [u8]) {
    buf.fill(0);
    std::hint::black_box(buf);
}

#[inline]
fn wipe_u32s(buf: &mut [u32]) {
    buf.fill(0);
    std::hint::black_box(buf);
}

#[inline]
fn wipe_u64s(buf: &mut [u64]) {
    buf.fill(0);
    std::hint::black_box(buf);
}

/// Computes RFC 2104 / RFC 4231 HMAC-SHA256.
#[must_use]
pub fn hmac_sha256(key: &[u8], msg: &[u8]) -> [u8; 32] {
    let mut block_key = [0u8; 64];
    if key.len() > 64 {
        block_key[..32].copy_from_slice(&sha256(key));
    } else {
        block_key[..key.len()].copy_from_slice(key);
    }
    let mut inner = Vec::with_capacity(64 + msg.len());
    for &b in &block_key {
        inner.push(b ^ 0x36);
    }
    inner.extend_from_slice(msg);
    let inner_hash = sha256(&inner);
    let mut outer = [0u8; 96];
    for (dst, &b) in outer[..64].iter_mut().zip(block_key.iter()) {
        *dst = b ^ 0x5c;
    }
    outer[64..96].copy_from_slice(&inner_hash);
    let mac = sha256(&outer);
    wipe_bytes(&mut inner);
    wipe_bytes(&mut block_key);
    wipe_bytes(&mut outer);
    mac
}

/// Computes RFC 5869 §2.2 HKDF-Extract using SHA-256 (empty salt defaults to 32 zero bytes).
#[must_use]
pub fn hkdf_extract(salt: &[u8], ikm: &[u8]) -> [u8; 32] {
    if salt.is_empty() {
        hmac_sha256(&[0u8; 32], ikm)
    } else {
        hmac_sha256(salt, ikm)
    }
}

/// Computes RFC 5869 §2.3 HKDF-Expand into `out` (`out.len() <= 255 * 32`).
pub fn hkdf_expand(prk: &[u8; 32], info: &[u8], out: &mut [u8]) -> bool {
    if out.len() > 255 * 32 {
        return false;
    }
    let mut prev: [u8; 32] = [0u8; 32];
    let mut has_prev = false;
    let mut written = 0usize;
    let mut ctr = 1u8;
    let mut inp = Vec::with_capacity(32 + info.len() + 1);
    while written < out.len() {
        inp.clear();
        if has_prev {
            inp.extend_from_slice(&prev);
        }
        inp.extend_from_slice(info);
        inp.push(ctr);
        prev = hmac_sha256(prk, &inp);
        has_prev = true;
        let take = (out.len() - written).min(32);
        out[written..written + take].copy_from_slice(&prev[..take]);
        written += take;
        ctr = ctr.wrapping_add(1);
    }
    wipe_bytes(&mut inp);
    wipe_bytes(&mut prev);
    true
}

/// Computes RFC 8446 §7.1 `HKDF-Expand-Label(secret, label, context, out.len())`.
pub fn hkdf_expand_label(secret: &[u8; 32], label: &[u8], context: &[u8], out: &mut [u8]) -> bool {
    if label.is_empty() || label.len() > 249 || context.len() > 255 || out.len() > 8160 {
        return false;
    }
    let mut hkdf_label = Vec::with_capacity(10 + label.len() + context.len());
    hkdf_label.extend_from_slice(&(out.len() as u16).to_be_bytes());
    hkdf_label.push((6 + label.len()) as u8);
    hkdf_label.extend_from_slice(b"tls13 ");
    hkdf_label.extend_from_slice(label);
    hkdf_label.push(context.len() as u8);
    hkdf_label.extend_from_slice(context);
    hkdf_expand(secret, &hkdf_label, out)
}

/// Computes RFC 8446 §7.1 `Derive-Secret(secret, label, messages)`.
#[must_use]
pub fn derive_secret(secret: &[u8; 32], label: &[u8], messages: &[u8]) -> [u8; 32] {
    let hash = sha256(messages);
    let mut out = [0u8; 32];
    let _ = hkdf_expand_label(secret, label, &hash, &mut out);
    out
}

/// Computes RFC 8446 §4.4.4 `Finished` `verify_data` over `transcript`.
#[must_use]
pub fn finished_verify_data(base_secret: &[u8; 32], transcript: &[u8]) -> [u8; 32] {
    let mut fin_key = [0u8; 32];
    let _ = hkdf_expand_label(base_secret, b"finished", &[], &mut fin_key);
    let mac = hmac_sha256(&fin_key, &sha256(transcript));
    wipe_bytes(&mut fin_key);
    mac
}

#[inline]
fn chacha_qr(st: &mut [u32; 16], a: usize, b: usize, c: usize, d: usize) {
    st[a] = st[a].wrapping_add(st[b]);
    st[d] ^= st[a];
    st[d] = st[d].rotate_left(16);
    st[c] = st[c].wrapping_add(st[d]);
    st[b] ^= st[c];
    st[b] = st[b].rotate_left(12);
    st[a] = st[a].wrapping_add(st[b]);
    st[d] ^= st[a];
    st[d] = st[d].rotate_left(8);
    st[c] = st[c].wrapping_add(st[d]);
    st[b] ^= st[c];
    st[b] = st[b].rotate_left(7);
}

#[inline]
fn read_u32_le(src: &[u8], off: usize) -> u32 {
    u32::from_le_bytes([src[off], src[off + 1], src[off + 2], src[off + 3]])
}

/// Generates one 64-byte RFC 8439 §2.3 ChaCha20 keystream block.
#[must_use]
pub fn chacha20_block(key: &[u8; 32], counter: u32, nonce: &[u8; 12]) -> [u8; 64] {
    let mut init: [u32; 16] = [
        0x6170_7865,
        0x3320_646e,
        0x7962_2d32,
        0x6b20_6574,
        read_u32_le(key, 0),
        read_u32_le(key, 4),
        read_u32_le(key, 8),
        read_u32_le(key, 12),
        read_u32_le(key, 16),
        read_u32_le(key, 20),
        read_u32_le(key, 24),
        read_u32_le(key, 28),
        counter,
        read_u32_le(nonce, 0),
        read_u32_le(nonce, 4),
        read_u32_le(nonce, 8),
    ];
    let mut st = init;
    for _ in 0..10 {
        chacha_qr(&mut st, 0, 4, 8, 12);
        chacha_qr(&mut st, 1, 5, 9, 13);
        chacha_qr(&mut st, 2, 6, 10, 14);
        chacha_qr(&mut st, 3, 7, 11, 15);
        chacha_qr(&mut st, 0, 5, 10, 15);
        chacha_qr(&mut st, 1, 6, 11, 12);
        chacha_qr(&mut st, 2, 7, 8, 13);
        chacha_qr(&mut st, 3, 4, 9, 14);
    }
    let mut out = [0u8; 64];
    for (i, (&s, &iv)) in st.iter().zip(init.iter()).enumerate() {
        let w = s.wrapping_add(iv);
        out[i * 4..i * 4 + 4].copy_from_slice(&w.to_le_bytes());
    }
    wipe_u32s(&mut st);
    wipe_u32s(&mut init);
    out
}

/// XORs `input` with the ChaCha20 keystream starting at `counter`, returning `None` on counter wrap.
#[must_use]
pub fn chacha20_xor(
    key: &[u8; 32],
    counter: u32,
    nonce: &[u8; 12],
    input: &[u8],
) -> Option<Vec<u8>> {
    let n_blocks = input.len().div_ceil(64) as u64;
    if u64::from(counter).checked_add(n_blocks)? > (1u64 << 32) {
        return None;
    }
    let mut out = Vec::with_capacity(input.len());
    for (idx, chunk) in input.chunks(64).enumerate() {
        let ks = chacha20_block(key, counter.wrapping_add(idx as u32), nonce);
        for (&ib, &kb) in chunk.iter().zip(ks.iter()) {
            out.push(ib ^ kb);
        }
    }
    Some(out)
}

fn poly_limbs_16(blk: &[u8; 16]) -> [u64; 5] {
    const M26: u64 = 0x03ff_ffff;
    let le32 = |off: usize| -> u64 {
        let b0 = u64::from(blk.get(off).copied().unwrap_or(0));
        let b1 = u64::from(blk.get(off + 1).copied().unwrap_or(0));
        let b2 = u64::from(blk.get(off + 2).copied().unwrap_or(0));
        let b3 = u64::from(blk.get(off + 3).copied().unwrap_or(0));
        b0 | (b1 << 8) | (b2 << 16) | (b3 << 24)
    };
    [
        le32(0) & M26,
        (le32(3) >> 2) & M26,
        (le32(6) >> 4) & M26,
        (le32(9) >> 6) & M26,
        le32(13) & 0x00ff_ffff,
    ]
}

fn poly_mul_reduce(h: &mut [u64; 5], blk: &[u8; 16], hibit: u64, r: &[u64; 5]) {
    const M26: u64 = 0x03ff_ffff;
    let inp = poly_limbs_16(blk);
    let a0 = h[0] + inp[0];
    let a1 = h[1] + inp[1];
    let a2 = h[2] + inp[2];
    let a3 = h[3] + inp[3];
    let a4 = h[4] + inp[4] + (hibit << 24);
    let (s1, s2, s3, s4) = (r[1] * 5, r[2] * 5, r[3] * 5, r[4] * 5);
    let d0 = a0 * r[0] + a1 * s4 + a2 * s3 + a3 * s2 + a4 * s1;
    let d1 = a0 * r[1] + a1 * r[0] + a2 * s4 + a3 * s3 + a4 * s2;
    let d2 = a0 * r[2] + a1 * r[1] + a2 * r[0] + a3 * s4 + a4 * s3;
    let d3 = a0 * r[3] + a1 * r[2] + a2 * r[1] + a3 * r[0] + a4 * s4;
    let d4 = a0 * r[4] + a1 * r[3] + a2 * r[2] + a3 * r[1] + a4 * r[0];
    let c0 = d0 >> 26;
    let n0 = d0 & M26;
    let e1 = d1 + c0;
    let c1 = e1 >> 26;
    let n1 = e1 & M26;
    let e2 = d2 + c1;
    let c2 = e2 >> 26;
    let n2 = e2 & M26;
    let e3 = d3 + c2;
    let c3 = e3 >> 26;
    let n3 = e3 & M26;
    let e4 = d4 + c3;
    let c4 = e4 >> 26;
    let n4 = e4 & M26;
    let u0 = n0 + c4 * 5;
    *h = [u0 & M26, n1 + (u0 >> 26), n2, n3, n4];
}

/// Computes the 16-byte RFC 8439 §2.5 Poly1305 authentication tag.
#[must_use]
pub fn poly1305_mac(otk: &[u8; 32], msg: &[u8]) -> [u8; 16] {
    const M26: u64 = 0x03ff_ffff;
    let mut clamped = [0u8; 16];
    clamped.copy_from_slice(&otk[..16]);
    for idx in [3usize, 7, 11, 15] {
        clamped[idx] &= 0x0f;
    }
    for idx in [4usize, 8, 12] {
        clamped[idx] &= 0xfc;
    }
    let mut r = poly_limbs_16(&clamped);
    let mut h = [0u64; 5];
    for chunk in msg.chunks(16) {
        let mut blk = [0u8; 16];
        blk[..chunk.len()].copy_from_slice(chunk);
        let hibit = if chunk.len() == 16 {
            1u64
        } else {
            blk[chunk.len()] = 1;
            0u64
        };
        poly_mul_reduce(&mut h, &blk, hibit, &r);
    }
    let c1 = h[1] >> 26;
    let h1a = h[1] & M26;
    let s2 = h[2] + c1;
    let c2 = s2 >> 26;
    let h2 = s2 & M26;
    let s3 = h[3] + c2;
    let c3 = s3 >> 26;
    let h3 = s3 & M26;
    let s4 = h[4] + c3;
    let c4 = s4 >> 26;
    let h4 = s4 & M26;
    let u0 = (h[0] & M26) + c4 * 5;
    let h0 = u0 & M26;
    let h1 = h1a + (u0 >> 26);

    let g0 = h0 + 5;
    let g1 = h1 + (g0 >> 26);
    let g2 = h2 + (g1 >> 26);
    let g3 = h3 + (g2 >> 26);
    let g4 = h4 + (g3 >> 26);
    let mask = ((g4 >> 26) & 1).wrapping_mul(M26);
    let f0 = h0 ^ ((h0 ^ (g0 & M26)) & mask);
    let f1 = h1 ^ ((h1 ^ (g1 & M26)) & mask);
    let f2 = h2 ^ ((h2 ^ (g2 & M26)) & mask);
    let f3 = h3 ^ ((h3 ^ (g3 & M26)) & mask);
    let f4 = h4 ^ ((h4 ^ (g4 & M26)) & mask);

    let words = [
        (f0 | (f1 << 26)) as u32,
        ((f1 >> 6) | (f2 << 20)) as u32,
        ((f2 >> 12) | (f3 << 14)) as u32,
        ((f3 >> 18) | (f4 << 8)) as u32,
    ];
    let mut tag = [0u8; 16];
    let mut carry = 0u64;
    for (i, &word) in words.iter().enumerate() {
        let sum = u64::from(word) + u64::from(read_u32_le(otk, 16 + 4 * i)) + carry;
        tag[i * 4..i * 4 + 4].copy_from_slice(&(sum as u32).to_le_bytes());
        carry = sum >> 32;
    }
    wipe_bytes(&mut clamped);
    wipe_u64s(&mut r);
    wipe_u64s(&mut h);
    tag
}

fn poly1305_aead_tag(otk: &[u8; 32], aad: &[u8], ct: &[u8]) -> [u8; 16] {
    let aad_pad = (16 - (aad.len() % 16)) % 16;
    let ct_pad = (16 - (ct.len() % 16)) % 16;
    let mut mac_in = Vec::with_capacity(aad.len() + aad_pad + ct.len() + ct_pad + 16);
    mac_in.extend_from_slice(aad);
    mac_in.resize(mac_in.len() + aad_pad, 0);
    mac_in.extend_from_slice(ct);
    mac_in.resize(mac_in.len() + ct_pad, 0);
    mac_in.extend_from_slice(&(aad.len() as u64).to_le_bytes());
    mac_in.extend_from_slice(&(ct.len() as u64).to_le_bytes());
    poly1305_mac(otk, &mac_in)
}

/// Seals `plaintext` + `aad` with RFC 8439 §2.8 ChaCha20-Poly1305 AEAD.
#[must_use]
pub fn chacha20_poly1305_seal(
    key: &[u8; 32],
    nonce: &[u8; 12],
    aad: &[u8],
    plaintext: &[u8],
) -> Option<(Vec<u8>, [u8; 16])> {
    let mut blk0 = chacha20_block(key, 0, nonce);
    let mut otk = [0u8; 32];
    otk.copy_from_slice(&blk0[..32]);
    wipe_bytes(&mut blk0);
    let ct = chacha20_xor(key, 1, nonce, plaintext)?;
    let tag = poly1305_aead_tag(&otk, aad, &ct);
    wipe_bytes(&mut otk);
    Some((ct, tag))
}

/// Opens and authenticates `ciphertext` + `tag` + `aad` under ChaCha20-Poly1305 AEAD.
#[must_use]
pub fn chacha20_poly1305_open(
    key: &[u8; 32],
    nonce: &[u8; 12],
    aad: &[u8],
    ciphertext: &[u8],
    tag: &[u8; 16],
) -> Option<Vec<u8>> {
    let mut blk0 = chacha20_block(key, 0, nonce);
    let mut otk = [0u8; 32];
    otk.copy_from_slice(&blk0[..32]);
    wipe_bytes(&mut blk0);
    let expected = poly1305_aead_tag(&otk, aad, ciphertext);
    wipe_bytes(&mut otk);
    if !ct_eq_bytes(&expected, tag) {
        return None;
    }
    chacha20_xor(key, 1, nonce, ciphertext)
}
