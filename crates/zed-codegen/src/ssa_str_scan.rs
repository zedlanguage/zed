//! General-purpose SIMD (`I8X16`, 16 B/iter) and SWAR (`I64`, 8 B/iter) byte-scan
//! and vector-copy lowering for contiguous `Utf8String` and `Bytes` views (`Wave O26b` +
//! `Wave P4B` 8-byte SWAR / 16-byte SIMD UTF-8 ASCII fast-path scanning).
//!
//! Emits portable Cranelift IR (`I8X16` `load`/`splat`/`icmp`/`bor`/`vhigh_bits` + `ctz`,
//! or scalar `I64` Mycroft SWAR masks + `ctz >> 3`, plus a scalar byte tail) for:
//! - UTF-8 ASCII-only fast validation (`(word & 0x8080_8080_8080_8080) == 0` / `vhigh_bits`),
//! - JSON unescaped-string fast scanning (`b >= 0x20 && b != '"' && b != '\\'`),
//! - ASCII printable scanning (`0x20..=0x7e`),
//! - single-byte sentinel scanning (`NotByte(needle)`), and
//! - 3-byte delimiter scanning (`NotAny3(a, b, c)`).

#![forbid(unsafe_code)]

use cranelift_codegen::ir::condcodes::IntCC;
use cranelift_codegen::ir::{InstBuilder, MachMemFlags, Value, types};
use cranelift_frontend::FunctionBuilder;

#[cfg(test)]
mod kernels {
    use cranelift_codegen::ir::condcodes::IntCC;
    use cranelift_codegen::ir::{Block, InstBuilder, MachMemFlags, Value, types};
    use cranelift_frontend::FunctionBuilder;

    const SWAR_LO_ONES: i64 = 0x0101_0101_0101_0101_u64 as i64;
    const SWAR_HI_BITS: i64 = 0x8080_8080_8080_8080_u64 as i64;
    const SWAR_LO_7F: i64 = 0x7f7f_7f7f_7f7f_7f7f_u64 as i64;
    const SWAR_SPACE_20: i64 = 0x2020_2020_2020_2020_u64 as i64;

    /// Byte-class predicate for general-purpose SIMD/SWAR forward byte scanning.
    #[derive(Clone, Copy, Debug, PartialEq, Eq)]
    pub(crate) enum ByteScanPred {
        /// Stops on any non-ASCII byte (`>= 0x80`), enabling 1-op SWAR/SIMD UTF-8 ASCII runs.
        AsciiOnly,
        /// Stops on any JSON string-special byte (`< 0x20`, `'"'`, or `'\\'`).
        JsonPlain,
        /// Stops on any non-printable-ASCII byte (`< 0x20` or `> 0x7e`).
        AsciiPrintable,
        /// Stops on the first occurrence of `needle`.
        NotByte(u8),
        /// Stops on the first occurrence of any of the three delimiter bytes.
        NotAny3(u8, u8, u8),
    }

    impl ByteScanPred {
        /// Returns `true` when `b` terminates a plain-byte run under `self`.
        #[must_use]
        pub(crate) const fn is_special(self, b: u8) -> bool {
            match self {
                Self::AsciiOnly => b >= 0x80,
                Self::JsonPlain => b < 0x20 || b == b'"' || b == b'\\',
                Self::AsciiPrintable => b < 0x20 || b > 0x7e,
                Self::NotByte(needle) => b == needle,
                Self::NotAny3(a, c, d) => b == a || b == c || b == d,
            }
        }
    }

    /// Pure-Rust reference oracle returning the first index in `start..bytes.len()`
    /// satisfying `pred.is_special(bytes[i])`, or `bytes.len()` if none matches.
    #[must_use]
    pub(crate) fn scan_first_special_ref(bytes: &[u8], start: usize, pred: ByteScanPred) -> usize {
        let mut i = start.min(bytes.len());
        while i < bytes.len() {
            if pred.is_special(bytes[i]) {
                return i;
            }
            i += 1;
        }
        bytes.len()
    }

    fn splat_i8x16(b: &mut FunctionBuilder<'_>, byte: u8) -> Value {
        let c = b.ins().iconst(types::I8, i64::from(byte));
        b.ins().splat(types::I8X16, c)
    }

    fn emit_simd_pred_mask(b: &mut FunctionBuilder<'_>, vec: Value, pred: ByteScanPred) -> Value {
        let hit = match pred {
            ByteScanPred::AsciiOnly => {
                let mask16 = b.ins().vhigh_bits(types::I16, vec);
                return b.ins().uextend(types::I64, mask16);
            }
            ByteScanPred::JsonPlain => {
                let v20 = splat_i8x16(b, 0x20);
                let vq = splat_i8x16(b, b'"');
                let vbs = splat_i8x16(b, b'\\');
                let lt = b.ins().icmp(IntCC::UnsignedLessThan, vec, v20);
                let eq_q = b.ins().icmp(IntCC::Equal, vec, vq);
                let eq_bs = b.ins().icmp(IntCC::Equal, vec, vbs);
                let m0 = b.ins().bor(lt, eq_q);
                b.ins().bor(m0, eq_bs)
            }
            ByteScanPred::AsciiPrintable => {
                let v20 = splat_i8x16(b, 0x20);
                let v7e = splat_i8x16(b, 0x7e);
                let lt = b.ins().icmp(IntCC::UnsignedLessThan, vec, v20);
                let gt = b.ins().icmp(IntCC::UnsignedGreaterThan, vec, v7e);
                b.ins().bor(lt, gt)
            }
            ByteScanPred::NotByte(needle) => {
                let vn = splat_i8x16(b, needle);
                b.ins().icmp(IntCC::Equal, vec, vn)
            }
            ByteScanPred::NotAny3(a, c, d) => {
                let va = splat_i8x16(b, a);
                let vc = splat_i8x16(b, c);
                let vd = splat_i8x16(b, d);
                let m0 = b.ins().icmp(IntCC::Equal, vec, va);
                let m1 = b.ins().icmp(IntCC::Equal, vec, vc);
                let m2 = b.ins().icmp(IntCC::Equal, vec, vd);
                let m01 = b.ins().bor(m0, m1);
                b.ins().bor(m01, m2)
            }
        };
        let mask16 = b.ins().vhigh_bits(types::I16, hit);
        b.ins().uextend(types::I64, mask16)
    }

    fn swar_has_zero(b: &mut FunctionBuilder<'_>, x: Value) -> Value {
        let ones = b.ins().iconst(types::I64, SWAR_LO_ONES);
        let hi = b.ins().iconst(types::I64, SWAR_HI_BITS);
        let sub = b.ins().isub(x, ones);
        let not_x = b.ins().bnot(x);
        let m0 = b.ins().band(sub, not_x);
        b.ins().band(m0, hi)
    }

    fn swar_has_eq(b: &mut FunctionBuilder<'_>, w: Value, byte: u8) -> Value {
        let pat = (u64::from(byte) * 0x0101_0101_0101_0101_u64) as i64;
        let rep = b.ins().iconst(types::I64, pat);
        let x = b.ins().bxor(w, rep);
        swar_has_zero(b, x)
    }

    fn swar_has_lt_20(b: &mut FunctionBuilder<'_>, w: Value) -> Value {
        let sp = b.ins().iconst(types::I64, SWAR_SPACE_20);
        let hi = b.ins().iconst(types::I64, SWAR_HI_BITS);
        let sub = b.ins().isub(w, sp);
        let not_w = b.ins().bnot(w);
        let m0 = b.ins().band(sub, not_w);
        b.ins().band(m0, hi)
    }

    fn emit_swar_pred_mask(b: &mut FunctionBuilder<'_>, w: Value, pred: ByteScanPred) -> Value {
        match pred {
            ByteScanPred::AsciiOnly => {
                let hi = b.ins().iconst(types::I64, SWAR_HI_BITS);
                b.ins().band(w, hi)
            }
            ByteScanPred::JsonPlain => {
                let lt = swar_has_lt_20(b, w);
                let eq_q = swar_has_eq(b, w, b'"');
                let eq_bs = swar_has_eq(b, w, b'\\');
                let m0 = b.ins().bor(lt, eq_q);
                b.ins().bor(m0, eq_bs)
            }
            ByteScanPred::AsciiPrintable => {
                let lt = swar_has_lt_20(b, w);
                let lo7f = b.ins().iconst(types::I64, SWAR_LO_7F);
                let ones = b.ins().iconst(types::I64, SWAR_LO_ONES);
                let hi = b.ins().iconst(types::I64, SWAR_HI_BITS);
                let masked = b.ins().band(w, lo7f);
                let plus1 = b.ins().iadd(masked, ones);
                let gt_raw = b.ins().bor(plus1, w);
                let gt = b.ins().band(gt_raw, hi);
                b.ins().bor(lt, gt)
            }
            ByteScanPred::NotByte(needle) => swar_has_eq(b, w, needle),
            ByteScanPred::NotAny3(a, c, d) => {
                let m0 = swar_has_eq(b, w, a);
                let m1 = swar_has_eq(b, w, c);
                let m2 = swar_has_eq(b, w, d);
                let m01 = b.ins().bor(m0, m1);
                b.ins().bor(m01, m2)
            }
        }
    }

    fn emit_scalar_is_special(
        b: &mut FunctionBuilder<'_>,
        byte: Value,
        pred: ByteScanPred,
    ) -> Value {
        match pred {
            ByteScanPred::AsciiOnly => {
                b.ins()
                    .icmp_imm_u(IntCC::UnsignedGreaterThanOrEqual, byte, 0x80)
            }
            ByteScanPred::JsonPlain => {
                let lt = b.ins().icmp_imm_u(IntCC::UnsignedLessThan, byte, 0x20);
                let eq_q = b.ins().icmp_imm_s(IntCC::Equal, byte, i64::from(b'"'));
                let eq_bs = b.ins().icmp_imm_s(IntCC::Equal, byte, i64::from(b'\\'));
                let m0 = b.ins().bor(lt, eq_q);
                b.ins().bor(m0, eq_bs)
            }
            ByteScanPred::AsciiPrintable => {
                let lt = b.ins().icmp_imm_u(IntCC::UnsignedLessThan, byte, 0x20);
                let gt = b.ins().icmp_imm_u(IntCC::UnsignedGreaterThan, byte, 0x7e);
                b.ins().bor(lt, gt)
            }
            ByteScanPred::NotByte(needle) => {
                b.ins().icmp_imm_s(IntCC::Equal, byte, i64::from(needle))
            }
            ByteScanPred::NotAny3(a, c, d) => {
                let m0 = b.ins().icmp_imm_s(IntCC::Equal, byte, i64::from(a));
                let m1 = b.ins().icmp_imm_s(IntCC::Equal, byte, i64::from(c));
                let m2 = b.ins().icmp_imm_s(IntCC::Equal, byte, i64::from(d));
                let m01 = b.ins().bor(m0, m1);
                b.ins().bor(m01, m2)
            }
        }
    }

    fn emit_scalar_scan_tail(
        b: &mut FunctionBuilder<'_>,
        data_ptr: Value,
        byte_len: Value,
        pred: ByteScanPred,
        tail_hdr: Block,
        done_blk: Block,
    ) {
        let uf = MachMemFlags::new().with_notrap();
        let (tail_body, tail_next) = (b.create_block(), b.create_block());

        b.switch_to_block(tail_hdr);
        let ti = b.block_params(tail_hdr)[0];
        let has_more = b.ins().icmp(IntCC::UnsignedLessThan, ti, byte_len);
        b.ins()
            .brif(has_more, tail_body, &[], done_blk, &[byte_len.into()]);

        b.switch_to_block(tail_body);
        b.seal_block(tail_body);
        let ptr = b.ins().iadd(data_ptr, ti);
        let byte = b.ins().uload8(types::I64, uf, ptr, 0);
        let hit = emit_scalar_is_special(b, byte, pred);
        b.ins().brif(hit, done_blk, &[ti.into()], tail_next, &[]);

        b.switch_to_block(tail_next);
        b.seal_block(tail_next);
        let next_i = b.ins().iadd_imm_s(ti, 1);
        b.ins().jump(tail_hdr, &[next_i.into()]);
        b.seal_block(tail_hdr);
    }

    /// Emits a 16-byte SIMD (`I8X16`) forward byte scanner over
    /// `[data_ptr + start_idx .. data_ptr + byte_len]`.
    ///
    /// Returns the first `i64` index `>= start_idx` matching `pred.is_special`, or `byte_len`.
    pub(crate) fn emit_simd_byte_scan(
        b: &mut FunctionBuilder<'_>,
        data_ptr: Value,
        start_idx: Value,
        byte_len: Value,
        pred: ByteScanPred,
    ) -> Value {
        let uf = MachMemFlags::new().with_notrap();
        let (vec_hdr, vec_body, vec_hit, vec_next) = (
            b.create_block(),
            b.create_block(),
            b.create_block(),
            b.create_block(),
        );
        let (tail_hdr, done_blk) = (b.create_block(), b.create_block());
        b.append_block_param(vec_hdr, types::I64);
        b.append_block_param(tail_hdr, types::I64);
        b.append_block_param(done_blk, types::I64);

        let clamped = b.ins().umin(start_idx, byte_len);
        b.ins().jump(vec_hdr, &[clamped.into()]);

        b.switch_to_block(vec_hdr);
        let vi = b.block_params(vec_hdr)[0];
        let rem = b.ins().isub(byte_len, vi);
        let has_16 = b
            .ins()
            .icmp_imm_u(IntCC::UnsignedGreaterThanOrEqual, rem, 16);
        b.ins().brif(has_16, vec_body, &[], tail_hdr, &[vi.into()]);

        b.switch_to_block(vec_body);
        b.seal_block(vec_body);
        let ptr = b.ins().iadd(data_ptr, vi);
        let chunk = b.ins().load(types::I8X16, uf, ptr, 0);
        let mask = emit_simd_pred_mask(b, chunk, pred);
        let found = b.ins().icmp_imm_s(IntCC::NotEqual, mask, 0);
        b.ins().brif(found, vec_hit, &[], vec_next, &[]);

        b.switch_to_block(vec_hit);
        b.seal_block(vec_hit);
        let lane = b.ins().ctz(mask);
        let hit_idx = b.ins().iadd(vi, lane);
        b.ins().jump(done_blk, &[hit_idx.into()]);

        b.switch_to_block(vec_next);
        b.seal_block(vec_next);
        let vi_next = b.ins().iadd_imm_s(vi, 16);
        b.ins().jump(vec_hdr, &[vi_next.into()]);
        b.seal_block(vec_hdr);

        emit_scalar_scan_tail(b, data_ptr, byte_len, pred, tail_hdr, done_blk);

        b.switch_to_block(done_blk);
        b.seal_block(done_blk);
        b.block_params(done_blk)[0]
    }

    /// Emits an 8-byte SWAR (`I64`) forward byte scanner over
    /// `[data_ptr + start_idx .. data_ptr + byte_len]`.
    ///
    /// Returns the first `i64` index `>= start_idx` matching `pred.is_special`, or `byte_len`.
    pub(crate) fn emit_swar_byte_scan(
        b: &mut FunctionBuilder<'_>,
        data_ptr: Value,
        start_idx: Value,
        byte_len: Value,
        pred: ByteScanPred,
    ) -> Value {
        let uf = MachMemFlags::new().with_notrap();
        let (w_hdr, w_body, w_hit, w_next) = (
            b.create_block(),
            b.create_block(),
            b.create_block(),
            b.create_block(),
        );
        let (tail_hdr, done_blk) = (b.create_block(), b.create_block());
        b.append_block_param(w_hdr, types::I64);
        b.append_block_param(tail_hdr, types::I64);
        b.append_block_param(done_blk, types::I64);

        let clamped = b.ins().umin(start_idx, byte_len);
        b.ins().jump(w_hdr, &[clamped.into()]);

        b.switch_to_block(w_hdr);
        let wi = b.block_params(w_hdr)[0];
        let rem = b.ins().isub(byte_len, wi);
        let has_8 = b
            .ins()
            .icmp_imm_u(IntCC::UnsignedGreaterThanOrEqual, rem, 8);
        b.ins().brif(has_8, w_body, &[], tail_hdr, &[wi.into()]);

        b.switch_to_block(w_body);
        b.seal_block(w_body);
        let ptr = b.ins().iadd(data_ptr, wi);
        let word = b.ins().load(types::I64, uf, ptr, 0);
        let mask = emit_swar_pred_mask(b, word, pred);
        let found = b.ins().icmp_imm_s(IntCC::NotEqual, mask, 0);
        b.ins().brif(found, w_hit, &[], w_next, &[]);

        b.switch_to_block(w_hit);
        b.seal_block(w_hit);
        let tz = b.ins().ctz(mask);
        let lane = b.ins().ushr_imm_u(tz, 3);
        let hit_idx = b.ins().iadd(wi, lane);
        b.ins().jump(done_blk, &[hit_idx.into()]);

        b.switch_to_block(w_next);
        b.seal_block(w_next);
        let wi_next = b.ins().iadd_imm_s(wi, 8);
        b.ins().jump(w_hdr, &[wi_next.into()]);
        b.seal_block(w_hdr);

        emit_scalar_scan_tail(b, data_ptr, byte_len, pred, tail_hdr, done_blk);

        b.switch_to_block(done_blk);
        b.seal_block(done_blk);
        b.block_params(done_blk)[0]
    }
}

#[cfg(test)]
use kernels::{ByteScanPred, emit_simd_byte_scan, emit_swar_byte_scan, scan_first_special_ref};

/// Copies `len` bytes from `src` to `dst` using a 16-byte `I8X16` SIMD vector loop,
/// an 8-byte unaligned word loop, and a scalar byte tail.
pub(crate) fn emit_simd_copy_bytes(
    b: &mut FunctionBuilder<'_>,
    src: Value,
    dst: Value,
    len: Value,
) {
    let uf = MachMemFlags::new().with_notrap();
    let (v_hdr, v_body) = (b.create_block(), b.create_block());
    let (w_hdr, w_body) = (b.create_block(), b.create_block());
    let (b_hdr, b_body, copy_done) = (b.create_block(), b.create_block(), b.create_block());
    for blk in [v_hdr, v_body, w_hdr, w_body, b_hdr, b_body, copy_done] {
        b.set_cold_block(blk);
    }
    b.append_block_param(v_hdr, types::I64);
    b.append_block_param(w_hdr, types::I64);
    b.append_block_param(b_hdr, types::I64);
    let zero = b.ins().iconst(types::I64, 0);
    b.ins().jump(v_hdr, &[zero.into()]);

    b.switch_to_block(v_hdr);
    let vi = b.block_params(v_hdr)[0];
    let vrem = b.ins().isub(len, vi);
    let has_vec = b
        .ins()
        .icmp_imm_u(IntCC::UnsignedGreaterThanOrEqual, vrem, 16);
    b.ins().brif(has_vec, v_body, &[], w_hdr, &[vi.into()]);

    b.switch_to_block(v_body);
    b.seal_block(v_body);
    let (vs, vd) = (b.ins().iadd(src, vi), b.ins().iadd(dst, vi));
    let vec = b.ins().load(types::I8X16, uf, vs, 0);
    b.ins().store(uf, vec, vd, 0);
    let vi_next = b.ins().iadd_imm_s(vi, 16);
    b.ins().jump(v_hdr, &[vi_next.into()]);
    b.seal_block(v_hdr);

    b.switch_to_block(w_hdr);
    let wi = b.block_params(w_hdr)[0];
    let wrem = b.ins().isub(len, wi);
    let has_word = b
        .ins()
        .icmp_imm_u(IntCC::UnsignedGreaterThanOrEqual, wrem, 8);
    b.ins().brif(has_word, w_body, &[], b_hdr, &[wi.into()]);

    b.switch_to_block(w_body);
    b.seal_block(w_body);
    let (ws, wd) = (b.ins().iadd(src, wi), b.ins().iadd(dst, wi));
    let word = b.ins().load(types::I64, uf, ws, 0);
    b.ins().store(uf, word, wd, 0);
    let wi_next = b.ins().iadd_imm_s(wi, 8);
    b.ins().jump(w_hdr, &[wi_next.into()]);
    b.seal_block(w_hdr);

    b.switch_to_block(b_hdr);
    let bi = b.block_params(b_hdr)[0];
    let has_byte = b.ins().icmp(IntCC::UnsignedLessThan, bi, len);
    b.ins().brif(has_byte, b_body, &[], copy_done, &[]);

    b.switch_to_block(b_body);
    b.seal_block(b_body);
    let (bs, bd) = (b.ins().iadd(src, bi), b.ins().iadd(dst, bi));
    let byte = b.ins().uload8(types::I64, uf, bs, 0);
    b.ins().istore8(uf, byte, bd, 0);
    let bi_next = b.ins().iadd_imm_s(bi, 1);
    b.ins().jump(b_hdr, &[bi_next.into()]);
    b.seal_block(b_hdr);

    b.switch_to_block(copy_done);
    b.seal_block(copy_done);
}

#[cfg(test)]
#[path = "ssa_str_scan_tests.rs"]
mod tests;
