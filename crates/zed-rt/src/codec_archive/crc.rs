//! Exact compile-time-tabled integrity digests for archive codecs:
//! - IEEE 802.3 LSB-first CRC-32 (`gzip`, `xz`, `zip`, `rar`)
//! - MSB-first CRC-32 (`bzip2`)
//! - ECMA-182 reflected CRC-64 (`xz`)
//! - FIPS 180-4 SHA-256 (`xz` check type `0x0A`)

#![forbid(unsafe_code)]

pub(super) const fn make_crc32_ieee_table() -> [u32; 256] {
    let mut table = [0_u32; 256];
    let mut i = 0;
    while i < 256 {
        let mut c = i as u32;
        let mut j = 0;
        while j < 8 {
            if c & 1 != 0 {
                c = 0xedb8_8320 ^ (c >> 1);
            } else {
                c >>= 1;
            }
            j += 1;
        }
        table[i] = c;
        i += 1;
    }
    table
}

pub(super) const fn make_crc32_bzip2_table() -> [u32; 256] {
    let mut table = [0_u32; 256];
    let mut i = 0;
    while i < 256 {
        let mut c = (i as u32) << 24;
        let mut j = 0;
        while j < 8 {
            if c & 0x8000_0000 != 0 {
                c = (c << 1) ^ 0x04c1_1db7;
            } else {
                c <<= 1;
            }
            j += 1;
        }
        table[i] = c;
        i += 1;
    }
    table
}

pub(super) const fn make_crc64_xz_table() -> [u64; 256] {
    let mut table = [0_u64; 256];
    let mut i = 0;
    while i < 256 {
        let mut c = i as u64;
        let mut j = 0;
        while j < 8 {
            if c & 1 != 0 {
                c = 0xc96c_5795_d787_0f42 ^ (c >> 1);
            } else {
                c >>= 1;
            }
            j += 1;
        }
        table[i] = c;
        i += 1;
    }
    table
}

pub(super) const fn make_crc32_ieee_slicing8() -> [[u32; 256]; 8] {
    let mut t = [[0_u32; 256]; 8];
    t[0] = make_crc32_ieee_table();
    let mut s = 1;
    while s < 8 {
        let mut i = 0;
        while i < 256 {
            let prev = t[s - 1][i];
            t[s][i] = (prev >> 8) ^ t[0][(prev & 0xff) as usize];
            i += 1;
        }
        s += 1;
    }
    t
}

pub(super) const CRC32_IEEE_T8: [[u32; 256]; 8] = make_crc32_ieee_slicing8();
#[cfg(test)]
pub(super) const CRC32_IEEE_TABLE: [u32; 256] = CRC32_IEEE_T8[0];
pub(super) const CRC32_BZIP2_TABLE: [u32; 256] = make_crc32_bzip2_table();
pub(super) const CRC64_XZ_TABLE: [u64; 256] = make_crc64_xz_table();

/// Computes standard IEEE 802.3 LSB-first CRC-32 (`gzip`, `xz`, `zip`, `rar`).
#[must_use]
pub fn crc32_ieee(data: &[u8]) -> u32 {
    let mut crc = !0_u32;
    let (chunks, rem) = data.as_chunks::<8>();
    for &c in chunks {
        let lo = u32::from_le_bytes([c[0], c[1], c[2], c[3]]) ^ crc;
        let hi = u32::from_le_bytes([c[4], c[5], c[6], c[7]]);
        crc = CRC32_IEEE_T8[7][(lo & 0xff) as usize]
            ^ CRC32_IEEE_T8[6][((lo >> 8) & 0xff) as usize]
            ^ CRC32_IEEE_T8[5][((lo >> 16) & 0xff) as usize]
            ^ CRC32_IEEE_T8[4][(lo >> 24) as usize]
            ^ CRC32_IEEE_T8[3][(hi & 0xff) as usize]
            ^ CRC32_IEEE_T8[2][((hi >> 8) & 0xff) as usize]
            ^ CRC32_IEEE_T8[1][((hi >> 16) & 0xff) as usize]
            ^ CRC32_IEEE_T8[0][(hi >> 24) as usize];
    }
    for &b in rem {
        let idx = ((crc ^ u32::from(b)) & 0xff) as usize;
        crc = CRC32_IEEE_T8[0][idx] ^ (crc >> 8);
    }
    !crc
}

/// Computes bzip2 MSB-first CRC-32 (polynomial `0x04C11DB7`, init `!0`, final xor `!0`).
#[must_use]
pub fn crc32_bzip2(data: &[u8]) -> u32 {
    let mut crc = !0_u32;
    for &b in data {
        let idx = (((crc >> 24) ^ u32::from(b)) & 0xff) as usize;
        crc = (crc << 8) ^ CRC32_BZIP2_TABLE[idx];
    }
    !crc
}

/// Computes `.xz` ECMA-182 reflected CRC-64.
#[must_use]
pub fn crc64_xz(data: &[u8]) -> u64 {
    let mut crc = !0_u64;
    for &b in data {
        let idx = ((crc ^ u64::from(b)) & 0xff) as usize;
        crc = CRC64_XZ_TABLE[idx] ^ (crc >> 8);
    }
    !crc
}

const SHA256_K: [u32; 64] = [
    0x428a_2f98,
    0x7137_4491,
    0xb5c0_fbcf,
    0xe9b5_dba5,
    0x3956_c25b,
    0x59f1_11f1,
    0x923f_82a4,
    0xab1c_5ed5,
    0xd807_aa98,
    0x1283_5b01,
    0x2431_85be,
    0x550c_7dc3,
    0x72be_5d74,
    0x80de_b1fe,
    0x9bdc_06a7,
    0xc19b_f174,
    0xe49b_69c1,
    0xefbe_4786,
    0x0fc1_9dc6,
    0x240c_a1cc,
    0x2de9_2c6f,
    0x4a74_84aa,
    0x5cb0_a9dc,
    0x76f9_88da,
    0x983e_5152,
    0xa831_c66d,
    0xb003_27c8,
    0xbf59_7fc7,
    0xc6e0_0bf3,
    0xd5a7_9147,
    0x06ca_6351,
    0x1429_2967,
    0x27b7_0a85,
    0x2e1b_2138,
    0x4d2c_6dfc,
    0x5338_0d13,
    0x650a_7354,
    0x766a_0abb,
    0x81c2_c92e,
    0x9272_2c85,
    0xa2bf_e8a1,
    0xa81a_664b,
    0xc24b_8b70,
    0xc76c_51a3,
    0xd192_e819,
    0xd699_0624,
    0xf40e_3585,
    0x106a_a070,
    0x19a4_c116,
    0x1e37_6c08,
    0x2748_774c,
    0x34b0_bcb5,
    0x391c_0cb3,
    0x4ed8_aa4a,
    0x5b9c_ca4f,
    0x682e_6ff3,
    0x748f_82ee,
    0x78a5_636f,
    0x84c8_7814,
    0x8cc7_0208,
    0x90be_fffa,
    0xa450_6ceb,
    0xbef9_a3f7,
    0xc671_78f2,
];

fn sha256_compress(state: &mut [u32; 8], block: &[u8; 64]) {
    let mut w = [0_u32; 64];
    for (i, chunk) in block.as_chunks::<4>().0.iter().enumerate() {
        w[i] = u32::from_be_bytes(*chunk);
    }
    for i in 16..64 {
        let s0 = w[i - 15].rotate_right(7) ^ w[i - 15].rotate_right(18) ^ (w[i - 15] >> 3);
        let s1 = w[i - 2].rotate_right(17) ^ w[i - 2].rotate_right(19) ^ (w[i - 2] >> 10);
        w[i] = w[i - 16]
            .wrapping_add(s0)
            .wrapping_add(w[i - 7])
            .wrapping_add(s1);
    }
    let [mut a, mut b, mut c, mut d, mut e, mut f, mut g, mut h] = *state;
    for i in 0..64 {
        let s1 = e.rotate_right(6) ^ e.rotate_right(11) ^ e.rotate_right(25);
        let ch = (e & f) ^ ((!e) & g);
        let t1 = h
            .wrapping_add(s1)
            .wrapping_add(ch)
            .wrapping_add(SHA256_K[i])
            .wrapping_add(w[i]);
        let s0 = a.rotate_right(2) ^ a.rotate_right(13) ^ a.rotate_right(22);
        let maj = (a & b) ^ (a & c) ^ (b & c);
        let t2 = s0.wrapping_add(maj);
        h = g;
        g = f;
        f = e;
        e = d.wrapping_add(t1);
        d = c;
        c = b;
        b = a;
        a = t1.wrapping_add(t2);
    }
    let vals = [a, b, c, d, e, f, g, h];
    for i in 0..8 {
        state[i] = state[i].wrapping_add(vals[i]);
    }
}

/// Computes exact FIPS 180-4 SHA-256 digest (used by `.xz` check type `0x0A`).
#[must_use]
pub fn sha256(data: &[u8]) -> [u8; 32] {
    let mut state: [u32; 8] = [
        0x6a09_e667,
        0xbb67_ae85,
        0x3c6e_f372,
        0xa54f_f53a,
        0x510e_527f,
        0x9b05_688c,
        0x1f83_d9ab,
        0x5be0_cd19,
    ];
    let (blocks, rem) = data.as_chunks::<64>();
    for blk in blocks {
        sha256_compress(&mut state, blk);
    }
    let mut tail = [0_u8; 64];
    tail[..rem.len()].copy_from_slice(rem);
    tail[rem.len()] = 0x80;
    if rem.len() >= 56 {
        sha256_compress(&mut state, &tail);
        tail = [0_u8; 64];
    }
    let bit_len = (data.len() as u64).wrapping_mul(8);
    tail[56..64].copy_from_slice(&bit_len.to_be_bytes());
    sha256_compress(&mut state, &tail);
    let mut out = [0_u8; 32];
    for (i, word) in state.iter().enumerate() {
        out[i * 4..(i + 1) * 4].copy_from_slice(&word.to_be_bytes());
    }
    out
}
