//! Constant-time RFC 7748 X25519 Montgomery ladder over `GF(2^255 - 19)` using
//! 5-limb radix-2^51 field arithmetic (`R9-02c/ring2-crypto`).

#![forbid(unsafe_code)]

use crate::tls_tcp::crypto::wipe_bytes;

/// RFC 7748 X25519 basepoint (`u = 9`).
pub const X25519_BASEPOINT: [u8; 32] = {
    let mut b = [0u8; 32];
    b[0] = 9;
    b
};

#[derive(Clone, Copy)]
struct Fe([u64; 5]);

const M51: u64 = 0x0007_ffff_ffff_ffff;

fn fe_carry(t: [u128; 5]) -> Fe {
    let c0 = t[0] >> 51;
    let r0 = (t[0] as u64) & M51;
    let s1 = t[1] + c0;
    let c1 = s1 >> 51;
    let r1 = (s1 as u64) & M51;
    let s2 = t[2] + c1;
    let c2 = s2 >> 51;
    let r2 = (s2 as u64) & M51;
    let s3 = t[3] + c2;
    let c3 = s3 >> 51;
    let r3 = (s3 as u64) & M51;
    let s4 = t[4] + c3;
    let c4 = s4 >> 51;
    let r4 = (s4 as u64) & M51;
    let u0 = u128::from(r0) + c4 * 19;
    Fe([(u0 as u64) & M51, r1 + ((u0 >> 51) as u64), r2, r3, r4])
}

fn fe_add(a: Fe, b: Fe) -> Fe {
    fe_carry([
        u128::from(a.0[0]) + u128::from(b.0[0]),
        u128::from(a.0[1]) + u128::from(b.0[1]),
        u128::from(a.0[2]) + u128::from(b.0[2]),
        u128::from(a.0[3]) + u128::from(b.0[3]),
        u128::from(a.0[4]) + u128::from(b.0[4]),
    ])
}

fn fe_sub(a: Fe, b: Fe) -> Fe {
    const P4_0: u128 = 0x001f_ffff_ffff_ffb4;
    const P4_N: u128 = 0x001f_ffff_ffff_fffc;
    fe_carry([
        (u128::from(a.0[0]) + P4_0) - u128::from(b.0[0]),
        (u128::from(a.0[1]) + P4_N) - u128::from(b.0[1]),
        (u128::from(a.0[2]) + P4_N) - u128::from(b.0[2]),
        (u128::from(a.0[3]) + P4_N) - u128::from(b.0[3]),
        (u128::from(a.0[4]) + P4_N) - u128::from(b.0[4]),
    ])
}

fn fe_mul(a: Fe, b: Fe) -> Fe {
    let (a0, a1, a2, a3, a4) = (
        u128::from(a.0[0]),
        u128::from(a.0[1]),
        u128::from(a.0[2]),
        u128::from(a.0[3]),
        u128::from(a.0[4]),
    );
    let (b0, b1, b2, b3, b4) = (
        u128::from(b.0[0]),
        u128::from(b.0[1]),
        u128::from(b.0[2]),
        u128::from(b.0[3]),
        u128::from(b.0[4]),
    );
    let (b1_19, b2_19, b3_19, b4_19) = (b1 * 19, b2 * 19, b3 * 19, b4 * 19);
    fe_carry([
        a0 * b0 + a1 * b4_19 + a2 * b3_19 + a3 * b2_19 + a4 * b1_19,
        a0 * b1 + a1 * b0 + a2 * b4_19 + a3 * b3_19 + a4 * b2_19,
        a0 * b2 + a1 * b1 + a2 * b0 + a3 * b4_19 + a4 * b3_19,
        a0 * b3 + a1 * b2 + a2 * b1 + a3 * b0 + a4 * b4_19,
        a0 * b4 + a1 * b3 + a2 * b2 + a3 * b1 + a4 * b0,
    ])
}

fn fe_mul_a24(a: Fe) -> Fe {
    fe_carry([
        u128::from(a.0[0]) * 121_665,
        u128::from(a.0[1]) * 121_665,
        u128::from(a.0[2]) * 121_665,
        u128::from(a.0[3]) * 121_665,
        u128::from(a.0[4]) * 121_665,
    ])
}

fn fe_cswap(swap: u64, a: &mut Fe, b: &mut Fe) {
    let mask = 0u64.wrapping_sub(swap & 1);
    for (ai, bi) in a.0.iter_mut().zip(b.0.iter_mut()) {
        let diff = (*ai ^ *bi) & mask;
        *ai ^= diff;
        *bi ^= diff;
    }
}

fn fe_inv(z: Fe) -> Fe {
    let mut acc = Fe([1, 0, 0, 0, 0]);
    for step in 0..255u32 {
        let t = 254 - step;
        let sq = fe_mul(acc, acc);
        acc = if t != 4 && t != 2 { fe_mul(sq, z) } else { sq };
    }
    acc
}

fn fe_from_bytes(u: &[u8; 32]) -> Fe {
    let load = |off: usize| -> u64 {
        let mut bits = 0u64;
        for i in 0..8 {
            let idx = off + i;
            let raw = u.get(idx).copied().unwrap_or(0);
            let b = if idx == 31 { raw & 0x7f } else { raw };
            bits |= u64::from(b) << (8 * i);
        }
        bits
    };
    Fe([
        load(0) & M51,
        (load(6) >> 3) & M51,
        (load(12) >> 6) & M51,
        (load(19) >> 1) & M51,
        (load(25) >> 4) & M51,
    ])
}

fn fe_to_bytes(a: Fe) -> [u8; 32] {
    let r = fe_carry([
        u128::from(a.0[0]),
        u128::from(a.0[1]),
        u128::from(a.0[2]),
        u128::from(a.0[3]),
        u128::from(a.0[4]),
    ]);
    let r2 = fe_carry([
        u128::from(r.0[0]),
        u128::from(r.0[1]),
        u128::from(r.0[2]),
        u128::from(r.0[3]),
        u128::from(r.0[4]),
    ]);
    let c1 = r2.0[1] >> 51;
    let l1 = r2.0[1] & M51;
    let s2 = r2.0[2] + c1;
    let c2 = s2 >> 51;
    let l2 = s2 & M51;
    let s3 = r2.0[3] + c2;
    let c3 = s3 >> 51;
    let l3 = s3 & M51;
    let s4 = r2.0[4] + c3;
    let c4 = s4 >> 51;
    let l4 = s4 & M51;
    let u0 = (r2.0[0] & M51) + c4 * 19;
    let k0 = u0 & M51;
    let k1 = l1 + (u0 >> 51);
    let q0 = k0 + 19;
    let q1 = k1 + (q0 >> 51);
    let q2 = l2 + (q1 >> 51);
    let q3 = l3 + (q2 >> 51);
    let q4 = l4 + (q3 >> 51);
    let mask = ((q4 >> 51) & 1).wrapping_mul(M51);
    let f0 = k0 ^ ((k0 ^ (q0 & M51)) & mask);
    let f1 = k1 ^ ((k1 ^ (q1 & M51)) & mask);
    let f2 = l2 ^ ((l2 ^ (q2 & M51)) & mask);
    let f3 = l3 ^ ((l3 ^ (q3 & M51)) & mask);
    let f4 = l4 ^ ((l4 ^ (q4 & M51)) & mask);
    let words = [
        f0 | ((f1 & 0x1fff) << 51),
        (f1 >> 13) | ((f2 & 0x03ff_ffff) << 38),
        (f2 >> 26) | ((f3 & 0x007f_ffff_ffff) << 25),
        (f3 >> 39) | (f4 << 12),
    ];
    let mut out = [0u8; 32];
    for (i, w) in words.iter().enumerate() {
        out[i * 8..i * 8 + 8].copy_from_slice(&w.to_le_bytes());
    }
    out
}

/// Computes RFC 7748 §5 constant-time X25519 scalar multiplication.
#[must_use]
pub fn x25519(scalar: &[u8; 32], u_coord: &[u8; 32]) -> [u8; 32] {
    let mut k = *scalar;
    k[0] &= 248;
    k[31] = (k[31] & 127) | 64;
    let x1 = fe_from_bytes(u_coord);
    let mut x2 = Fe([1, 0, 0, 0, 0]);
    let mut z2 = Fe([0, 0, 0, 0, 0]);
    let mut x3 = x1;
    let mut z3 = Fe([1, 0, 0, 0, 0]);
    let mut swap = 0u64;
    for step in 0..255usize {
        let t = 254 - step;
        let kt = u64::from((k[t / 8] >> (t & 7)) & 1);
        swap ^= kt;
        fe_cswap(swap, &mut x2, &mut x3);
        fe_cswap(swap, &mut z2, &mut z3);
        swap = kt;
        let a = fe_add(x2, z2);
        let aa = fe_mul(a, a);
        let b = fe_sub(x2, z2);
        let bb = fe_mul(b, b);
        let e = fe_sub(aa, bb);
        let c = fe_add(x3, z3);
        let d = fe_sub(x3, z3);
        let da = fe_mul(d, a);
        let cb = fe_mul(c, b);
        let s_dc = fe_add(da, cb);
        let d_dc = fe_sub(da, cb);
        x3 = fe_mul(s_dc, s_dc);
        z3 = fe_mul(x1, fe_mul(d_dc, d_dc));
        x2 = fe_mul(aa, bb);
        z2 = fe_mul(e, fe_add(aa, fe_mul_a24(e)));
    }
    fe_cswap(swap, &mut x2, &mut x3);
    fe_cswap(swap, &mut z2, &mut z3);
    wipe_bytes(&mut k);
    fe_to_bytes(fe_mul(x2, fe_inv(z2)))
}

/// Computes the X25519 public key for `priv_key`.
#[must_use]
pub fn x25519_public_key(priv_key: &[u8; 32]) -> [u8; 32] {
    x25519(priv_key, &X25519_BASEPOINT)
}
