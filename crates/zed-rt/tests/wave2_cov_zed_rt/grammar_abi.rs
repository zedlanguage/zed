//! Coverage tests for `zed_rt::abi_user_grammar` across text, binary,
//! all heap container carriers, error paths, and OOM rollback (`live_objects() == 0`).

#![expect(
    unsafe_code,
    reason = "directly tests exported zed_rt_user_grammar_* C-ABI entrypoints"
)]

use std::error::Error;

use zed_rt::abi_user_grammar::{
    zed_rt_user_grammar_parse, zed_rt_user_grammar_parse_recover, zed_rt_user_grammar_serialize,
};
use zed_rt::user_grammar_rt::{
    RtEndian, RtGExpr, RtGrammarMode, RtGrammarProgram, RtGrammarRule, RtRepeatKind, RtRuleKind,
    RtScalarType,
};
use zed_rt::{RtContext, Word};

use super::grammar::encode_zug1;

type TestRes = Result<(), Box<dyn Error>>;

const INV: u32 = 900;
const OOM: u32 = 901;

fn binary_pkt_blob() -> Vec<u8> {
    let prog = RtGrammarProgram {
        mode: RtGrammarMode::Binary,
        syntax_error_sym: 100,
        pos_sym: 101,
        expected_sym: 102,
        none_sym: 103,
        rules: vec![RtGrammarRule {
            name: "Pkt".to_owned(),
            kind: RtRuleKind::StructBinary,
            is_lr: false,
            root_expr: 9,
            field_syms: vec![1, 2, 3, 4],
        }],
        exprs: vec![
            RtGExpr::Scalar(RtScalarType::U8),   // 0
            RtGExpr::Scalar(RtScalarType::Bool), // 1
            RtGExpr::Scalar(RtScalarType::F64),  // 2
            RtGExpr::Item {
                capture_sym: Some(1),
                primary: 0,
                repeat: RtRepeatKind::Once,
                sep: None,
                endian: RtEndian::None,
                length_field_sym: None,
                tagged_field_sym: None,
                tags_start: 0,
                tags_len: 0,
            }, // 3: n: u8
            RtGExpr::Item {
                capture_sym: Some(2),
                primary: 1,
                repeat: RtRepeatKind::Once,
                sep: None,
                endian: RtEndian::None,
                length_field_sym: None,
                tagged_field_sym: None,
                tags_start: 0,
                tags_len: 0,
            }, // 4: b: bool
            RtGExpr::Item {
                capture_sym: Some(3),
                primary: 2,
                repeat: RtRepeatKind::Once,
                sep: None,
                endian: RtEndian::Big,
                length_field_sym: None,
                tagged_field_sym: None,
                tags_start: 0,
                tags_len: 0,
            }, // 5: f: f64
            RtGExpr::Item {
                capture_sym: Some(4),
                primary: 0,
                repeat: RtRepeatKind::ZeroOrMore,
                sep: None,
                endian: RtEndian::None,
                length_field_sym: Some(1),
                tagged_field_sym: None,
                tags_start: 0,
                tags_len: 0,
            }, // 6: xs: u8* with length(n)
            RtGExpr::BytesLit(vec![0xAA]),       // 7
            RtGExpr::Item {
                capture_sym: None,
                primary: 7,
                repeat: RtRepeatKind::Once,
                sep: None,
                endian: RtEndian::None,
                length_field_sym: None,
                tagged_field_sym: None,
                tags_start: 0,
                tags_len: 0,
            }, // 8: raw bytes
            RtGExpr::Seq { start: 0, len: 5 },   // 9
        ],
        children: vec![3, 4, 5, 6, 8],
        tags: vec![],
    };
    encode_zug1(&prog)
}

fn text_opt_blob() -> Vec<u8> {
    let prog = RtGrammarProgram {
        mode: RtGrammarMode::Text,
        syntax_error_sym: 100,
        pos_sym: 101,
        expected_sym: 102,
        none_sym: 103,
        rules: vec![RtGrammarRule {
            name: "Opt".to_owned(),
            kind: RtRuleKind::StructPhrase,
            is_lr: false,
            root_expr: 1,
            field_syms: vec![1],
        }],
        exprs: vec![
            RtGExpr::Literal("hi".to_owned()),
            RtGExpr::Item {
                capture_sym: Some(1),
                primary: 0,
                repeat: RtRepeatKind::Optional,
                sep: None,
                endian: RtEndian::None,
                length_field_sym: None,
                tagged_field_sym: None,
                tags_start: 0,
                tags_len: 0,
            },
        ],
        children: vec![],
        tags: vec![],
    };
    encode_zug1(&prog)
}

#[test]
fn abi_user_grammar_binary_text_carriers_errors_and_oom_zero_leaks() -> TestRes {
    let mut ctx = RtContext::default();
    let bin_blob = ctx.heap.alloc_bytes(&binary_pkt_blob())?;
    let txt_blob = ctx.heap.alloc_bytes(&text_opt_blob())?;
    let bad_blob = ctx.heap.alloc_bytes(b"NOPE")?;

    // Binary parse + serialize roundtrip (covers Int, Bool, F64, Bytes, List, Record in write & read).
    let mut raw = vec![2u8, 1u8];
    raw.extend_from_slice(&3.5f64.to_be_bytes());
    raw.extend_from_slice(&[7, 8, 0xAA]);
    let raw_w = ctx.heap.alloc_bytes(&raw)?;
    let str_w = ctx.heap.alloc_rope_str("not_bytes")?;
    let sep_w = ctx.heap.alloc_rope_str("\n")?;

    // SAFETY: `ctx` is exclusively borrowed and all argument words are live in `ctx.heap`.
    unsafe {
        // Error guards across parse / parse_recover / serialize.
        for bad_args in [
            [bad_blob, Word::int(0), raw_w],
            [bin_blob, Word::int(-1), raw_w],
            [bin_blob, Word::bool(true), raw_w],
            [bin_blob, Word::int(0), str_w],
            [txt_blob, Word::int(0), raw_w],
        ] {
            assert_eq!(
                zed_rt_user_grammar_parse(&mut ctx, INV, OOM, bad_args.as_ptr(), bad_args.len())
                    .as_atom(),
                Some(INV)
            );
        }
        for bad_rec in [
            [bad_blob, Word::int(0), str_w, sep_w],
            [txt_blob, Word::int(-1), str_w, sep_w],
            [txt_blob, Word::int(0), raw_w, sep_w],
            [bin_blob, Word::int(0), str_w, sep_w],
        ] {
            assert_eq!(
                zed_rt_user_grammar_parse_recover(
                    &mut ctx,
                    INV,
                    OOM,
                    bad_rec.as_ptr(),
                    bad_rec.len()
                )
                .as_atom(),
                Some(INV)
            );
        }

        // Binary parse success (produces Record containing Int, Bool, F64, PVec, Bytes).
        let bp_args = [bin_blob, Word::int(0), raw_w];
        let parsed = zed_rt_user_grammar_parse(&mut ctx, INV, OOM, bp_args.as_ptr(), bp_args.len());
        assert!(parsed.is_heap_ptr());

        // Serialize using Record with PVec, Array, PamSeq, Bytes, wrong atom, unsupported Closure.
        let bs_args = [bin_blob, Word::int(0), parsed];
        let ser_pvec =
            zed_rt_user_grammar_serialize(&mut ctx, INV, OOM, bs_args.as_ptr(), bs_args.len());
        assert_eq!(ctx.heap.bytes_as_slice(ser_pvec)?, raw.as_slice());

        let arr_xs = ctx.heap.alloc_array(&[Word::int(7), Word::int(8)])?;
        let pam_xs = ctx.heap.alloc_pam_seq(&[Word::int(7), Word::int(8)])?;
        let b_aa = ctx.heap.alloc_bytes(&[0xAA])?;
        let rec_arr = ctx.heap.alloc_record(&[
            (1, Word::int(2)),
            (2, Word::bool(true)),
            (3, Word::f64(3.5)),
            (4, arr_xs),
            (5, b_aa),
        ])?;
        let rec_pam = ctx.heap.alloc_record(&[
            (1, Word::int(2)),
            (2, Word::bool(true)),
            (3, Word::f64(3.5)),
            (4, pam_xs),
            (5, b_aa),
        ])?;
        let ser_arr = zed_rt_user_grammar_serialize(
            &mut ctx,
            INV,
            OOM,
            [bin_blob, Word::int(0), rec_arr].as_ptr(),
            3,
        );
        let ser_pam = zed_rt_user_grammar_serialize(
            &mut ctx,
            INV,
            OOM,
            [bin_blob, Word::int(0), rec_pam].as_ptr(),
            3,
        );
        assert_eq!(ctx.heap.bytes_as_slice(ser_arr)?, raw.as_slice());
        assert_eq!(ctx.heap.bytes_as_slice(ser_pam)?, raw.as_slice());
        ctx.heap.dec_rc(ser_arr)?;
        ctx.heap.dec_rc(ser_pam)?;

        // Text optional NoneAtom roundtrip (`none_sym = 103`) + wrong atom + unsupported closure.
        let empty_s = ctx.heap.alloc_rope_str("")?;
        let opt_parsed = zed_rt_user_grammar_parse(
            &mut ctx,
            INV,
            OOM,
            [txt_blob, Word::int(0), empty_s].as_ptr(),
            3,
        );
        let opt_ser = zed_rt_user_grammar_serialize(
            &mut ctx,
            INV,
            OOM,
            [txt_blob, Word::int(0), opt_parsed].as_ptr(),
            3,
        );
        assert_eq!(ctx.heap.rope_to_string(opt_ser)?, "");

        let clo = ctx.heap.alloc_closure(0, 1, &[])?;
        for bad_ser in [
            [bad_blob, Word::int(0), opt_parsed],
            [txt_blob, Word::int(-1), opt_parsed],
            [txt_blob, Word::int(0), Word::atom(777)],
            [txt_blob, Word::int(0), clo],
        ] {
            assert_eq!(
                zed_rt_user_grammar_serialize(&mut ctx, INV, OOM, bad_ser.as_ptr(), 3).as_atom(),
                Some(INV)
            );
        }

        // Release all live objects before testing tight-heap OOM rollback.
        for w in [
            bin_blob, txt_blob, bad_blob, raw_w, str_w, sep_w, parsed, ser_pvec, arr_xs, pam_xs,
            b_aa, rec_arr, rec_pam, empty_s, opt_parsed, opt_ser, clo,
        ] {
            ctx.heap.dec_rc(w)?;
        }
    }
    assert_eq!(ctx.heap.live_objects(), 0);

    // Tight-heap OOM in `write_grammar_val_iter` rollback loop.
    let bin_bytes = binary_pkt_blob();
    let mut probe = RtContext::new(64);
    let pb = probe.heap.alloc_bytes(&bin_bytes)?;
    let pr = probe.heap.alloc_bytes(&raw)?;
    let live = probe.heap.stats().live_bytes;
    // SAFETY: `pb` and `pr` were freshly allocated on `probe.heap`.
    unsafe {
        probe.heap.dec_rc(pb)?;
        probe.heap.dec_rc(pr)?;
    }
    let mut oom_ctx = RtContext::with_limits(64, live + 48);
    let b_w = oom_ctx.heap.alloc_bytes(&bin_bytes)?;
    let r_w = oom_ctx.heap.alloc_bytes(&raw)?;
    // SAFETY: `oom_ctx` is exclusively borrowed and `b_w`, `r_w` are live.
    let oom_res = unsafe {
        zed_rt_user_grammar_parse(&mut oom_ctx, INV, OOM, [b_w, Word::int(0), r_w].as_ptr(), 3)
    };
    assert_eq!(oom_res.as_atom(), Some(OOM));
    // SAFETY: `b_w` and `r_w` were freshly allocated on `oom_ctx.heap`.
    unsafe {
        oom_ctx.heap.dec_rc(b_w)?;
        oom_ctx.heap.dec_rc(r_w)?;
    }
    assert_eq!(oom_ctx.heap.live_objects(), 0);

    // Null ctx, short arg slices, valid parse_recover (with Ok + SyntaxError), null heap word in serialize, and OOM in parse_recover!
    // SAFETY: Null ctx and short slices are handled fail-closed.
    unsafe {
        assert_eq!(
            zed_rt_user_grammar_parse(std::ptr::null_mut(), INV, OOM, std::ptr::null(), 0)
                .as_atom(),
            Some(zed_rt::builtin_atom::TYPE_MISMATCH)
        );
        assert_eq!(
            zed_rt_user_grammar_parse_recover(std::ptr::null_mut(), INV, OOM, std::ptr::null(), 0)
                .as_atom(),
            Some(zed_rt::builtin_atom::TYPE_MISMATCH)
        );
        assert_eq!(
            zed_rt_user_grammar_serialize(std::ptr::null_mut(), INV, OOM, std::ptr::null(), 0)
                .as_atom(),
            Some(zed_rt::builtin_atom::TYPE_MISMATCH)
        );
    }

    let mut rctx = RtContext::new(64);
    let txt_b = text_opt_blob();
    let tb_w = rctx.heap.alloc_bytes(&txt_b)?;
    let inp_w = rctx.heap.alloc_rope_str("hi\nbad\nhi")?;
    let nl_w = rctx.heap.alloc_rope_str("\n")?;
    // SAFETY: Valid `rctx` and live words; short slices and null heap word handled fail-closed.
    unsafe {
        let short = [tb_w];
        assert_eq!(
            zed_rt_user_grammar_parse(&mut rctx, INV, OOM, short.as_ptr(), 1).as_atom(),
            Some(INV)
        );
        assert_eq!(
            zed_rt_user_grammar_parse_recover(&mut rctx, INV, OOM, short.as_ptr(), 1).as_atom(),
            Some(INV)
        );
        assert_eq!(
            zed_rt_user_grammar_serialize(&mut rctx, INV, OOM, short.as_ptr(), 1).as_atom(),
            Some(INV)
        );
        // Valid parse_recover hitting both Ok and SyntaxError -> write_syntax_error + PVec return
        let rec_args = [tb_w, Word::int(0), inp_w, nl_w];
        let rec_out = zed_rt_user_grammar_parse_recover(&mut rctx, INV, OOM, rec_args.as_ptr(), 4);
        assert!(rec_out.is_heap_ptr());
        rctx.heap.dec_rc(rec_out)?;

        // Non-bytes blob word -> decode_program_from_word None; null heap word in serialize -> header_inner None
        let bad_blob_args = [Word::int(0), Word::int(0), inp_w];
        assert_eq!(
            zed_rt_user_grammar_parse(&mut rctx, INV, OOM, bad_blob_args.as_ptr(), 3).as_atom(),
            Some(INV)
        );
        let null_hw = Word::from_raw_parts(zed_rt::tag::HEAP_PTR, 0);
        let null_ser = [tb_w, Word::int(0), null_hw];
        assert_eq!(
            zed_rt_user_grammar_serialize(&mut rctx, INV, OOM, null_ser.as_ptr(), 3).as_atom(),
            Some(INV)
        );

        rctx.heap.dec_rc(nl_w)?;
        rctx.heap.dec_rc(inp_w)?;
        rctx.heap.dec_rc(tb_w)?;
    }
    assert_eq!(rctx.heap.live_objects(), 0);

    // Sweep tight limits on parse_recover to cover write_syntax_error OOM and alloc_pvec_inner OOM
    let mut base_p = RtContext::new(64);
    let b1 = base_p.heap.alloc_bytes(&txt_b)?;
    let b2 = base_p.heap.alloc_rope_str("bad\nbad\nbad")?;
    let b3 = base_p.heap.alloc_rope_str("\n")?;
    let base_live = base_p.heap.stats().live_bytes;
    // SAFETY: Release probe allocations.
    unsafe {
        base_p.heap.dec_rc(b3)?;
        base_p.heap.dec_rc(b2)?;
        base_p.heap.dec_rc(b1)?;
    }
    for extra in [0u64, 48, 96, 160, 240, 320] {
        let mut tctx = RtContext::with_limits(64, base_live + extra);
        let tb = tctx.heap.alloc_bytes(&txt_b)?;
        let ti = tctx.heap.alloc_rope_str("bad\nbad\nbad")?;
        let tn = tctx.heap.alloc_rope_str("\n")?;
        // SAFETY: Valid `tctx` and live args.
        unsafe {
            let out = zed_rt_user_grammar_parse_recover(
                &mut tctx,
                INV,
                OOM,
                [tb, Word::int(0), ti, tn].as_ptr(),
                4,
            );
            if out.is_heap_ptr() {
                tctx.heap.dec_rc(out)?;
            }
            tctx.heap.dec_rc(tn)?;
            tctx.heap.dec_rc(ti)?;
            tctx.heap.dec_rc(tb)?;
        }
        assert_eq!(tctx.heap.live_objects(), 0);
    }
    Ok(())
}
