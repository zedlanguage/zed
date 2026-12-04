//! Exact 72-round Threefish-256 block cipher (Skein 1.3 specification) and
//! LEB128-keypath-framed deterministic [`SeededRandom`] PRNG (`design/03-06 §6.6`).

#![forbid(unsafe_code)]

use crate::heap::RtHeap;

use super::LogError;

/// Block size of Threefish-256 in bytes (`4 * 8 = 32`).
pub const THREEFISH256_BLOCK_BYTES: usize = 32;

const C240: u64 = 0x1BD1_1BDA_A9FC_1A22;

const ROTATIONS_256: [[u32; 2]; 8] = [
    [14, 16],
    [52, 57],
    [23, 40],
    [5, 37],
    [25, 33],
    [46, 12],
    [58, 22],
    [32, 32],
];

// Skein UBI tweak flag positions: First = bit 62, Final = bit 63, Type = bits 56..61.
const TWEAK_FLAG_FIRST: u64 = 1u64 << 62;
const TWEAK_FLAG_FINAL: u64 = 1u64 << 63;
const TWEAK_TYPE_KEYPATH: u64 = 48u64 << 56;
const TWEAK_TYPE_COUNTER: u64 = 63u64 << 56;
const TWEAK_TYPE_SEED_U64: u64 = 4u64 << 56;

/// Encrypts one 256-bit block with exact 72-round Threefish-256 (Skein 1.3 spec).
#[must_use]
pub fn threefish256_encrypt(key: [u64; 4], tweak: [u64; 2], plaintext: [u64; 4]) -> [u64; 4] {
    let k = [
        key[0],
        key[1],
        key[2],
        key[3],
        C240 ^ key[0] ^ key[1] ^ key[2] ^ key[3],
    ];
    let t = [tweak[0], tweak[1], tweak[0] ^ tweak[1]];
    let mut v = plaintext;
    for d in 0..72usize {
        if d % 4 == 0 {
            let s = d / 4;
            v[0] = v[0].wrapping_add(k[s % 5]);
            v[1] = v[1].wrapping_add(k[(s + 1) % 5]).wrapping_add(t[s % 3]);
            v[2] = v[2]
                .wrapping_add(k[(s + 2) % 5])
                .wrapping_add(t[(s + 1) % 3]);
            v[3] = v[3].wrapping_add(k[(s + 3) % 5]).wrapping_add(s as u64);
        }
        let [r0, r1] = ROTATIONS_256[d % 8];
        let x0 = v[0].wrapping_add(v[1]);
        let x1 = v[1].rotate_left(r0) ^ x0;
        let x2 = v[2].wrapping_add(v[3]);
        let x3 = v[3].rotate_left(r1) ^ x2;
        v = [x0, x3, x2, x1];
    }
    let s = 18usize;
    v[0] = v[0].wrapping_add(k[s % 5]);
    v[1] = v[1].wrapping_add(k[(s + 1) % 5]).wrapping_add(t[s % 3]);
    v[2] = v[2]
        .wrapping_add(k[(s + 2) % 5])
        .wrapping_add(t[(s + 1) % 3]);
    v[3] = v[3].wrapping_add(k[(s + 3) % 5]).wrapping_add(s as u64);
    v
}

/// Decrypts one 256-bit block with exact 72-round Threefish-256 (inverse of [`threefish256_encrypt`]).
#[must_use]
pub fn threefish256_decrypt(key: [u64; 4], tweak: [u64; 2], ciphertext: [u64; 4]) -> [u64; 4] {
    let k = [
        key[0],
        key[1],
        key[2],
        key[3],
        C240 ^ key[0] ^ key[1] ^ key[2] ^ key[3],
    ];
    let t = [tweak[0], tweak[1], tweak[0] ^ tweak[1]];
    let mut v = ciphertext;
    let s = 18usize;
    v[0] = v[0].wrapping_sub(k[s % 5]);
    v[1] = v[1].wrapping_sub(k[(s + 1) % 5]).wrapping_sub(t[s % 3]);
    v[2] = v[2]
        .wrapping_sub(k[(s + 2) % 5])
        .wrapping_sub(t[(s + 1) % 3]);
    v[3] = v[3].wrapping_sub(k[(s + 3) % 5]).wrapping_sub(s as u64);
    for d in (0..72usize).rev() {
        v = [v[0], v[3], v[2], v[1]];
        let [r0, r1] = ROTATIONS_256[d % 8];
        let y1 = (v[1] ^ v[0]).rotate_right(r0);
        let y0 = v[0].wrapping_sub(y1);
        let y3 = (v[3] ^ v[2]).rotate_right(r1);
        let y2 = v[2].wrapping_sub(y3);
        v = [y0, y1, y2, y3];
        if d % 4 == 0 {
            let s = d / 4;
            v[0] = v[0].wrapping_sub(k[s % 5]);
            v[1] = v[1].wrapping_sub(k[(s + 1) % 5]).wrapping_sub(t[s % 3]);
            v[2] = v[2]
                .wrapping_sub(k[(s + 2) % 5])
                .wrapping_sub(t[(s + 1) % 3]);
            v[3] = v[3].wrapping_sub(k[(s + 3) % 5]).wrapping_sub(s as u64);
        }
    }
    v
}

/// Appends canonical unsigned LEB128 encoding of `value` to `out`.
pub fn encode_leb128_u64(mut value: u64, out: &mut Vec<u8>) {
    loop {
        let mut byte = (value & 0x7F) as u8;
        value >>= 7;
        if value != 0 {
            byte |= 0x80;
        }
        out.push(byte);
        if value == 0 {
            break;
        }
    }
}

/// Length-prefixed LEB128 framing of a keypath coordinate slice (`design/03-06 §6.6`).
///
/// Prefixing the segment count followed by each segment's LEB128 representation
/// makes framing injective across all keypath lengths and values.
#[must_use]
pub fn encode_keypath_leb128(keypath: &[u64]) -> Vec<u8> {
    let mut out = Vec::with_capacity(1 + keypath.len() * 2);
    encode_leb128_u64(keypath.len() as u64, &mut out);
    for &coord in keypath {
        encode_leb128_u64(coord, &mut out);
    }
    out
}

fn bytes_to_words(block: &[u8; 32]) -> [u64; 4] {
    [
        u64::from_le_bytes([
            block[0], block[1], block[2], block[3], block[4], block[5], block[6], block[7],
        ]),
        u64::from_le_bytes([
            block[8], block[9], block[10], block[11], block[12], block[13], block[14], block[15],
        ]),
        u64::from_le_bytes([
            block[16], block[17], block[18], block[19], block[20], block[21], block[22], block[23],
        ]),
        u64::from_le_bytes([
            block[24], block[25], block[26], block[27], block[28], block[29], block[30], block[31],
        ]),
    ]
}

fn words_to_bytes(words: [u64; 4], out: &mut [u8; 32]) {
    out[0..8].copy_from_slice(&words[0].to_le_bytes());
    out[8..16].copy_from_slice(&words[1].to_le_bytes());
    out[16..24].copy_from_slice(&words[2].to_le_bytes());
    out[24..32].copy_from_slice(&words[3].to_le_bytes());
}

fn derive_draw_key(seed_words: [u64; 4], framed_keypath: &[u8]) -> [u64; 4] {
    let mut cv = seed_words;
    let total = framed_keypath.len();
    if total == 0 {
        let tweak = [
            0u64,
            TWEAK_TYPE_KEYPATH | TWEAK_FLAG_FIRST | TWEAK_FLAG_FINAL,
        ];
        return threefish256_encrypt(cv, tweak, [0; 4]);
    }
    let mut offset = 0usize;
    while offset < total {
        let end = (offset + THREEFISH256_BLOCK_BYTES).min(total);
        let mut block = [0u8; THREEFISH256_BLOCK_BYTES];
        block[..end - offset].copy_from_slice(&framed_keypath[offset..end]);
        let msg = bytes_to_words(&block);
        let mut flags = TWEAK_TYPE_KEYPATH;
        if offset == 0 {
            flags |= TWEAK_FLAG_FIRST;
        }
        if end == total {
            flags |= TWEAK_FLAG_FINAL;
        }
        let tweak = [end as u64, flags];
        let enc = threefish256_encrypt(cv, tweak, msg);
        cv = [
            enc[0] ^ msg[0],
            enc[1] ^ msg[1],
            enc[2] ^ msg[2],
            enc[3] ^ msg[3],
        ];
        offset = end;
    }
    cv
}

/// Deterministic counter-based PRNG keyed by a 256-bit seed and LEB128-framed keypath
/// using chained 72-round Threefish-256 (`design/03-06 §6.6`).
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct SeededRandom {
    key: [u64; 4],
    counter: u64,
    buf: [u8; THREEFISH256_BLOCK_BYTES],
    buf_pos: usize,
}

impl SeededRandom {
    /// Creates a deterministic draw stream from a 256-bit `seed` and `keypath` coordinates.
    #[must_use]
    pub fn new(seed: [u8; 32], keypath: &[u64]) -> Self {
        let framed = encode_keypath_leb128(keypath);
        Self::from_framed_keypath(seed, &framed)
    }

    /// Creates a deterministic draw stream from a 64-bit `seed` and `keypath` coordinates.
    #[must_use]
    pub fn from_u64(seed: u64, keypath: &[u64]) -> Self {
        let tweak = [
            8u64,
            TWEAK_TYPE_SEED_U64 | TWEAK_FLAG_FIRST | TWEAK_FLAG_FINAL,
        ];
        let msg = [seed, 0, 0, 0];
        let enc = threefish256_encrypt([0; 4], tweak, msg);
        let mut expanded = [0u8; 32];
        words_to_bytes(
            [
                enc[0] ^ msg[0],
                enc[1] ^ msg[1],
                enc[2] ^ msg[2],
                enc[3] ^ msg[3],
            ],
            &mut expanded,
        );
        Self::new(expanded, keypath)
    }

    /// Creates a deterministic draw stream from raw 256-bit `seed` and pre-framed keypath bytes.
    #[must_use]
    pub fn from_framed_keypath(seed: [u8; 32], framed_keypath: &[u8]) -> Self {
        let seed_words = bytes_to_words(&seed);
        let key = derive_draw_key(seed_words, framed_keypath);
        Self {
            key,
            counter: 0,
            buf: [0u8; THREEFISH256_BLOCK_BYTES],
            buf_pos: THREEFISH256_BLOCK_BYTES,
        }
    }

    /// Returns the derived 256-bit per-draw Threefish key words.
    #[must_use]
    pub const fn per_draw_key(&self) -> [u64; 4] {
        self.key
    }

    /// Generates the next 32-byte counter block directly into `block` with zero allocation.
    fn next_block(&mut self, block: &mut [u8; THREEFISH256_BLOCK_BYTES]) {
        let ctr = self.counter;
        self.counter = self.counter.wrapping_add(1);
        let tweak = [
            8u64,
            TWEAK_TYPE_COUNTER | TWEAK_FLAG_FIRST | TWEAK_FLAG_FINAL,
        ];
        let out = threefish256_encrypt(self.key, tweak, [ctr, 0, 0, 0]);
        words_to_bytes(out, block);
    }

    /// Fills `out` with deterministic pseudorandom bytes using **zero heap allocation**.
    pub fn fill_bytes(&mut self, mut out: &mut [u8]) {
        while !out.is_empty() {
            if self.buf_pos < THREEFISH256_BLOCK_BYTES {
                let avail = THREEFISH256_BLOCK_BYTES - self.buf_pos;
                let take = avail.min(out.len());
                out[..take].copy_from_slice(&self.buf[self.buf_pos..self.buf_pos + take]);
                self.buf_pos += take;
                out = &mut out[take..];
            } else if out.len() >= THREEFISH256_BLOCK_BYTES {
                let mut block = [0u8; THREEFISH256_BLOCK_BYTES];
                self.next_block(&mut block);
                out[..THREEFISH256_BLOCK_BYTES].copy_from_slice(&block);
                out = &mut out[THREEFISH256_BLOCK_BYTES..];
            } else {
                let mut block = [0u8; THREEFISH256_BLOCK_BYTES];
                self.next_block(&mut block);
                self.buf = block;
                self.buf_pos = 0;
            }
        }
    }

    /// Generates `len` pseudorandom bytes, enforcing `heap.remaining_budget()` before allocation.
    pub fn bytes_bounded(
        &mut self,
        len: usize,
        heap: Option<&RtHeap>,
    ) -> Result<Vec<u8>, LogError> {
        if let Some(h) = heap
            && let Some(limit) = h.remaining_budget()
            && len > limit
        {
            return Err(LogError::BudgetExceeded { bytes: len, limit });
        }
        let mut out = vec![0u8; len];
        self.fill_bytes(&mut out);
        Ok(out)
    }

    /// Draws one uniform 64-bit unsigned integer in little-endian byte order.
    pub fn next_u64(&mut self) -> u64 {
        let mut b = [0u8; 8];
        self.fill_bytes(&mut b);
        u64::from_le_bytes(b)
    }

    /// Draws an unbiased uniform integer in `0..bound` via rejection sampling (`r.below(n)`).
    ///
    /// Returns `None` when `bound == 0`.
    pub fn below(&mut self, bound: u64) -> Option<u64> {
        if bound == 0 {
            return None;
        }
        let threshold = bound.wrapping_neg() % bound;
        loop {
            let x = self.next_u64();
            if x >= threshold {
                return Some(x % bound);
            }
        }
    }
}
