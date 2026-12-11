//! Phase C audit regression tests for `zed-rt`:
//! - `port_rt_core_review.md` R1-R6 verification + R8 (`WorkStealer<Cell<u64>>: Send + Sync`)
//! - `abi_rpc_split` non-ASCII 64-byte UTF-8 digest & leading-`+` rejection
//! - `user_grammar_rt/binary.rs` strictly iterative deep nesting (`> 64`),
//!   cyclic `Item` / `RuleRef` rejection, and zero-width repetition DoS guard.

use std::cell::Cell;
use std::error::Error;
use std::time::Duration;

type TestRes = Result<(), Box<dyn Error>>;

use zed_rt::abi_rpc_split::zed_rt_rpc_frame_encode;
use zed_rt::user_grammar_rt::{
    RtEndian, RtGExpr, RtGrammarMode, RtGrammarOutcome, RtGrammarProgram, RtGrammarRule,
    RtGrammarVal, RtRepeatKind, RtRuleKind, RtScalarType, parse_bytes, serialize_bytes,
};
use zed_rt::{
    BoundedPortQueue, HeartbeatConfig, HeartbeatScheduler, OverflowPolicy, RtContext, Steal,
    VarintDecoder, Word, builtin_atom, work_deque,
};

#[test]
fn port_rt_core_review_r2_r3_r4_r5_r6_verified() -> TestRes {
    // R2: VarintDecoder start offset at u64::MAX must not underflow to u64::MAX - 1.
    let mut dec = VarintDecoder::with_base_offset(u64::MAX);
    let mut out = Vec::new();
    assert_eq!(dec.push_chunk(&[0x80, 0x01], &mut out), Ok(()));
    assert_eq!(out, vec![(u64::MAX, 128)]);

    // R3: Manual HeartbeatClock exact u128 pulse count + saturated elapsed.
    let cfg = HeartbeatConfig::manual(1, Duration::from_nanos(2));
    let (_s, clk) = HeartbeatScheduler::new_with_clock(cfg)?;
    let a = clk.advance_by(Duration::from_nanos(1));
    let b = clk.advance_by(Duration::from_nanos(u64::MAX));
    assert_eq!(a, 0);
    assert_eq!(b, 1u64 << 63);
    assert_eq!(clk.pulse_count(), 1u64 << 63);
    assert_eq!(clk.mock_elapsed(), Duration::from_nanos(u64::MAX));

    // R4 & R5: Huge unfolding depth and deque capacity rejected cleanly by validate/new.
    let mut bad_depth = HeartbeatConfig::with_workers(1);
    bad_depth.max_unfolding_depth = usize::MAX;
    assert!(bad_depth.validate().is_err());
    assert!(HeartbeatScheduler::new(bad_depth).is_err());

    let mut bad_cap = HeartbeatConfig::with_workers(2);
    bad_cap.initial_deque_capacity = 1usize << 62;
    bad_cap.max_deque_capacity = 1usize << 62;
    assert!(bad_cap.validate().is_err());
    assert!(HeartbeatScheduler::new(bad_cap).is_err());

    // R6: BoundedPortQueue rejects huge capacity without panicking.
    assert!(BoundedPortQueue::<u64>::new(usize::MAX, OverflowPolicy::Full).is_err());
    Ok(())
}

#[test]
fn port_rt_core_review_r8_work_deque_supports_send_non_sync_items() -> TestRes {
    fn assert_send<T: Send>() {}
    fn assert_sync<T: Sync>() {}
    assert_send::<zed_rt::WorkWorker<Cell<u64>>>();
    assert_send::<zed_rt::WorkStealer<Cell<u64>>>();
    assert_sync::<zed_rt::WorkStealer<Cell<u64>>>();

    let (worker, stealer) = work_deque::<Cell<u64>>(4, 16)?;
    worker.push(Cell::new(41)).map_err(|_| "push 41")?;
    worker.push(Cell::new(99)).map_err(|_| "push 99")?;
    let stolen = std::thread::spawn(move || {
        loop {
            match stealer.steal() {
                Steal::Success(cell) => break cell.get(),
                Steal::Retry => std::thread::yield_now(),
                Steal::Empty => break 0,
            }
        }
    })
    .join()
    .map_err(|_| "join thief")?;
    assert_eq!(stolen, 41);
    assert_eq!(worker.pop().map(Cell::into_inner), Some(99));
    Ok(())
}

#[test]
#[expect(
    unsafe_code,
    reason = "exercising C-ABI zed_rt_rpc_frame_encode with adversarial UTF-8 and +sign hex digests"
)]
fn rpc_read_digest32_rejects_multibyte_utf8_and_plus_sign_without_panic() -> TestRes {
    let mut ctx = RtContext::new(64);
    let route = ctx.heap.alloc_rope_str_owned("r.op")?;
    let payload = ctx.heap.alloc_bytes_owned(b"hi")?;

    // 64 bytes made of 1 ASCII 'a' + 31 two-byte 'é' + 1 ASCII 'b' (byte index 2 is mid-char!).
    let mut non_ascii = String::with_capacity(64);
    non_ascii.push('a');
    for _ in 0..31 {
        non_ascii.push('\u{00e9}');
    }
    non_ascii.push('b');
    assert_eq!(non_ascii.len(), 64);
    let bad_utf8_digest = ctx.heap.alloc_rope_str_owned(&non_ascii)?;

    // 64 ASCII bytes containing `+1` (accepted by u8::from_str_radix, invalid hex!).
    let plus_hex = format!("+1{}", "00".repeat(31));
    assert_eq!(plus_hex.len(), 64);
    let bad_plus_digest = ctx.heap.alloc_rope_str_owned(&plus_hex)?;

    // Valid uppercase + lowercase 64-char hex must succeed.
    let ok_hex = format!("aF{}", "0b".repeat(31));
    let good_digest = ctx.heap.alloc_rope_str_owned(&ok_hex)?;

    let (rw, pw) = (route.as_raw_word(), payload.as_raw_word());
    // SAFETY: All words belong to live `ctx.heap`.
    unsafe {
        let r1 = zed_rt_rpc_frame_encode(
            &raw mut ctx,
            1,
            1,
            bad_utf8_digest.as_raw_word().tag(),
            bad_utf8_digest.as_raw_word().payload(),
            rw.tag(),
            rw.payload(),
            pw.tag(),
            pw.payload(),
        );
        assert_eq!(r1, Word::atom(builtin_atom::INVALID_LIMIT));

        let r2 = zed_rt_rpc_frame_encode(
            &raw mut ctx,
            1,
            1,
            bad_plus_digest.as_raw_word().tag(),
            bad_plus_digest.as_raw_word().payload(),
            rw.tag(),
            rw.payload(),
            pw.tag(),
            pw.payload(),
        );
        assert_eq!(r2, Word::atom(builtin_atom::INVALID_LIMIT));

        let r3 = zed_rt_rpc_frame_encode(
            &raw mut ctx,
            1,
            1,
            good_digest.as_raw_word().tag(),
            good_digest.as_raw_word().payload(),
            rw.tag(),
            rw.payload(),
            pw.tag(),
            pw.payload(),
        );
        assert!(r3.is_heap_ptr());
        ctx.heap.dec_rc(r3)?;
    }

    ctx.heap.release(good_digest)?;
    ctx.heap.release(bad_plus_digest)?;
    ctx.heap.release(bad_utf8_digest)?;
    ctx.heap.release(payload)?;
    ctx.heap.release(route)?;
    assert_eq!(ctx.heap.live_objects(), 0);
    Ok(())
}

fn bin_item(
    cap: Option<u32>,
    primary: u32,
    endian: RtEndian,
    len_sym: Option<u32>,
    tag_sym: Option<u32>,
) -> RtGExpr {
    RtGExpr::Item {
        capture_sym: cap,
        primary,
        repeat: RtRepeatKind::Once,
        sep: None,
        endian,
        length_field_sym: len_sym,
        tagged_field_sym: tag_sym,
        tags_start: 0,
        tags_len: 0,
    }
}

fn empty_bin_prog(
    rules: Vec<RtGrammarRule>,
    exprs: Vec<RtGExpr>,
    children: Vec<u32>,
) -> RtGrammarProgram {
    RtGrammarProgram {
        mode: RtGrammarMode::Binary,
        syntax_error_sym: 1,
        pos_sym: 2,
        expected_sym: 3,
        none_sym: 4,
        rules,
        exprs,
        children,
        tags: Vec::new(),
    }
}

#[test]
fn binary_grammar_iterative_deep_nesting_cyclic_and_zero_width_guards() {
    // 1. Cyclic Item -> Item must fail closed without stack overflow (parse + serialize + choice).
    let cyclic_item = empty_bin_prog(
        vec![RtGrammarRule {
            name: "C".to_owned(),
            kind: RtRuleKind::StructBinary,
            is_lr: false,
            root_expr: 0,
            field_syms: vec![10],
        }],
        vec![bin_item(Some(10), 0, RtEndian::Big, None, None)],
        Vec::new(),
    );
    assert!(matches!(
        parse_bytes(&cyclic_item, 0, &[]),
        RtGrammarOutcome::SyntaxError(_)
    ));
    let dummy_rec = RtGrammarVal::Record(vec![(10, RtGrammarVal::Int(1))]);
    assert_eq!(
        serialize_bytes(&cyclic_item, 0, &dummy_rec),
        RtGrammarOutcome::Invalid
    );

    // 2. Zero-width cyclic RuleRef -> RuleRef must fail closed without infinite loop.
    let cyclic_rule = empty_bin_prog(
        vec![RtGrammarRule {
            name: "R".to_owned(),
            kind: RtRuleKind::StructBinary,
            is_lr: false,
            root_expr: 0,
            field_syms: vec![10],
        }],
        vec![
            bin_item(Some(10), 1, RtEndian::Big, None, None),
            RtGExpr::RuleRef(0),
        ],
        Vec::new(),
    );
    assert!(matches!(
        parse_bytes(&cyclic_rule, 0, &[]),
        RtGrammarOutcome::SyntaxError(_)
    ));

    // 3. Zero-width length-prefixed repetition DoS guard: count = 1_000_000 on 0-byte literal.
    let zero_rep = empty_bin_prog(
        vec![RtGrammarRule {
            name: "Z".to_owned(),
            kind: RtRuleKind::StructBinary,
            is_lr: false,
            root_expr: 0,
            field_syms: vec![10, 11],
        }],
        vec![
            RtGExpr::Seq { start: 0, len: 2 },
            bin_item(Some(10), 3, RtEndian::Big, None, None),
            bin_item(Some(11), 4, RtEndian::Big, Some(10), None),
            RtGExpr::Scalar(RtScalarType::U32),
            RtGExpr::BytesLit(Vec::new()),
        ],
        vec![1, 2],
    );
    let huge_count_wire = 1_000_000u32.to_be_bytes();
    assert!(matches!(
        parse_bytes(&zero_rep, 0, &huge_count_wire),
        RtGrammarOutcome::SyntaxError(_)
    ));
    // Count == 0 succeeds cleanly with empty list.
    assert_eq!(
        parse_bytes(&zero_rep, 0, &0u32.to_be_bytes()),
        RtGrammarOutcome::Ok(RtGrammarVal::Record(vec![
            (10, RtGrammarVal::Int(0)),
            (11, RtGrammarVal::List(Vec::new())),
        ]))
    );

    // 4. Deep nested binary rule chain (depth = 200 > legacy 64 cap) parses & serializes roundtrip!
    let depth = 200u32;
    let mut rules = Vec::with_capacity(depth as usize + 1);
    let mut exprs = Vec::with_capacity((depth as usize + 1) * 2);
    for i in 0..depth {
        let item_idx = i * 2;
        let ref_idx = item_idx + 1;
        rules.push(RtGrammarRule {
            name: format!("R{i}"),
            kind: RtRuleKind::StructBinary,
            is_lr: false,
            root_expr: item_idx,
            field_syms: vec![20],
        });
        exprs.push(bin_item(Some(20), ref_idx, RtEndian::Big, None, None));
        exprs.push(RtGExpr::RuleRef(i + 1));
    }
    let leaf_item = depth * 2;
    let leaf_sc = leaf_item + 1;
    rules.push(RtGrammarRule {
        name: "Leaf".to_owned(),
        kind: RtRuleKind::StructBinary,
        is_lr: false,
        root_expr: leaf_item,
        field_syms: vec![21],
    });
    exprs.push(bin_item(Some(21), leaf_sc, RtEndian::Big, None, None));
    exprs.push(RtGExpr::Scalar(RtScalarType::U8));
    let deep_prog = empty_bin_prog(rules, exprs, Vec::new());

    let parsed = parse_bytes(&deep_prog, 0, &[42u8]);
    assert!(
        matches!(parsed, RtGrammarOutcome::Ok(_)),
        "expected deep binary parse Ok, got {parsed:?}"
    );
    if let RtGrammarOutcome::Ok(val) = parsed {
        assert_eq!(
            serialize_bytes(&deep_prog, 0, &val),
            RtGrammarOutcome::Ok(RtGrammarVal::Bytes(vec![42u8]))
        );
    }
}

#[test]
#[expect(
    unsafe_code,
    reason = "exercising C-ABI resource stats/is_closed and rpc error-atom boundary checks"
)]
fn abi_resource_rpc_and_user_grammar_decode_binary_coverage_edges() -> TestRes {
    use zed_rt::abi_resource::{
        zed_rt_resource_acquire, zed_rt_resource_close, zed_rt_resource_is_closed,
        zed_rt_resource_on_error, zed_rt_resource_stats,
    };
    use zed_rt::abi_rpc_split::{zed_rt_rpc_call, zed_rt_rpc_frame_decode};
    use zed_rt::user_grammar_rt::{ZUG1_MAGIC, decode_zug1};

    let mut ctx = RtContext::new(64);
    let bad_i = Word::int(7);
    // SAFETY: Testing C-ABI null/type-mismatch/stats guards on live `ctx`.
    unsafe {
        assert_eq!(zed_rt_resource_is_closed(std::ptr::null(), 0, 0), 1);
        assert_eq!(zed_rt_resource_stats(std::ptr::null(), 0), 0);
        let null_acq = zed_rt_resource_acquire(std::ptr::null_mut(), 1, 1, 0, 0, 0);
        assert_eq!(null_acq, Word::atom(builtin_atom::TYPE_MISMATCH));
        assert_eq!(
            zed_rt_resource_close(std::ptr::null_mut(), 0, 0),
            Word::atom(builtin_atom::TYPE_MISMATCH)
        );
        assert_eq!(
            zed_rt_resource_on_error(std::ptr::null_mut(), 0, 0, 1),
            Word::atom(builtin_atom::TYPE_MISMATCH)
        );
        assert_eq!(
            zed_rt_resource_close(&raw mut ctx, bad_i.tag(), bad_i.payload()),
            Word::atom(builtin_atom::TYPE_MISMATCH)
        );
        assert_eq!(
            zed_rt_resource_on_error(&raw mut ctx, bad_i.tag(), bad_i.payload(), 9),
            Word::atom(builtin_atom::TYPE_MISMATCH)
        );
        let r = zed_rt_resource_acquire(
            &raw mut ctx,
            1,
            42,
            Word::unit().tag(),
            Word::unit().payload(),
            1,
        );
        assert_eq!(
            zed_rt_resource_is_closed(&raw const ctx, r.tag(), r.payload()),
            0
        );
        assert!(zed_rt_resource_stats(&raw const ctx, 0) >= 1);
        let _ = zed_rt_resource_stats(&raw const ctx, 1);
        let _ = zed_rt_resource_stats(&raw const ctx, 2);
        let _ = zed_rt_resource_stats(&raw const ctx, 3);
        assert_eq!(zed_rt_resource_stats(&raw const ctx, 99), 0);
        let on_err = zed_rt_resource_on_error(&raw mut ctx, r.tag(), r.payload(), 5);
        assert_eq!(on_err, Word::bool(true));
        assert_eq!(
            zed_rt_resource_is_closed(&raw const ctx, r.tag(), r.payload()),
            1
        );
        assert_eq!(
            zed_rt_resource_close(&raw mut ctx, r.tag(), r.payload()),
            Word::bool(false)
        );
        ctx.heap.dec_rc(r)?;

        // RPC C-ABI null/type-mismatch branches on frame_encode, frame_decode, rpc_call.
        assert_eq!(
            zed_rt_rpc_frame_encode(std::ptr::null_mut(), 1, 1, 0, 0, 0, 0, 0, 0),
            Word::atom(builtin_atom::TYPE_MISMATCH)
        );
        assert_eq!(
            zed_rt_rpc_frame_encode(
                &raw mut ctx,
                1,
                1,
                bad_i.tag(),
                bad_i.payload(),
                bad_i.tag(),
                bad_i.payload(),
                bad_i.tag(),
                bad_i.payload()
            ),
            Word::atom(builtin_atom::INVALID_LIMIT)
        );
        let d64 = ctx.heap.alloc_rope_str_owned(&"ab".repeat(32))?;
        let rt = ctx.heap.alloc_rope_str_owned("op")?;
        let b_emp = ctx.heap.alloc_bytes_owned(&[])?;
        let (dw, rw, bw) = (d64.as_raw_word(), rt.as_raw_word(), b_emp.as_raw_word());
        assert_eq!(
            zed_rt_rpc_frame_encode(
                &raw mut ctx,
                1,
                1,
                dw.tag(),
                dw.payload(),
                rw.tag(),
                rw.payload(),
                bad_i.tag(),
                bad_i.payload()
            ),
            Word::atom(builtin_atom::TYPE_MISMATCH)
        );
        assert_eq!(
            zed_rt_rpc_frame_decode(std::ptr::null_mut(), 1, 0, 0, 0, 0, 0, 0, 0, 0),
            Word::atom(builtin_atom::TYPE_MISMATCH)
        );
        assert_eq!(
            zed_rt_rpc_frame_decode(
                &raw mut ctx,
                1,
                bad_i.tag(),
                bad_i.payload(),
                rw.tag(),
                rw.payload(),
                0,
                bw.tag(),
                bw.payload(),
                0
            ),
            Word::atom(builtin_atom::INVALID_LIMIT)
        );
        assert_eq!(
            zed_rt_rpc_frame_decode(
                &raw mut ctx,
                1,
                dw.tag(),
                dw.payload(),
                rw.tag(),
                rw.payload(),
                0,
                bad_i.tag(),
                bad_i.payload(),
                0
            ),
            Word::atom(builtin_atom::TYPE_MISMATCH)
        );
        assert!(
            zed_rt_rpc_frame_decode(
                &raw mut ctx,
                1,
                dw.tag(),
                dw.payload(),
                rw.tag(),
                rw.payload(),
                0,
                bw.tag(),
                bw.payload(),
                0
            )
            .as_atom()
            .is_some()
        );
        assert_eq!(
            zed_rt_rpc_call(std::ptr::null_mut(), 0, 0, 0, 0, 0, 0, 0),
            Word::atom(builtin_atom::TYPE_MISMATCH)
        );
        assert_eq!(
            zed_rt_rpc_call(
                &raw mut ctx,
                bad_i.tag(),
                bad_i.payload(),
                dw.tag(),
                dw.payload(),
                bw.tag(),
                bw.payload(),
                0
            ),
            Word::atom(builtin_atom::TYPE_MISMATCH)
        );
        assert_eq!(
            zed_rt_rpc_call(
                &raw mut ctx,
                rw.tag(),
                rw.payload(),
                dw.tag(),
                dw.payload(),
                bad_i.tag(),
                bad_i.payload(),
                0
            ),
            Word::atom(builtin_atom::TYPE_MISMATCH)
        );
        ctx.heap.release(b_emp)?;
        ctx.heap.release(rt)?;
        ctx.heap.release(d64)?;
    }
    assert_eq!(ctx.heap.live_objects(), 0);

    // Exercise ZUG1 decoder across all scalar codes, char classes, endians, and malformed inputs.
    assert!(decode_zug1(b"BAD!").is_none());
    assert!(decode_zug1(b"ZUG1\x99").is_none());
    let mut b = Vec::new();
    b.extend_from_slice(ZUG1_MAGIC);
    b.push(1); // Binary mode
    for sym in [1u32, 2, 3, 4] {
        b.extend_from_slice(&sym.to_le_bytes());
    }
    b.extend_from_slice(&1u32.to_le_bytes()); // 1 rule
    b.extend_from_slice(&1u16.to_le_bytes());
    b.push(b'B');
    b.push(1); // StructBinary
    b.push(0);
    b.extend_from_slice(&0u32.to_le_bytes());
    b.extend_from_slice(&0u16.to_le_bytes());
    // 12 Scalar exprs (0..=11) + 5 CharClass exprs (0..=4) + 1 BytesLit
    b.extend_from_slice(&18u32.to_le_bytes());
    for sc in 0u8..=11 {
        b.push(3); // Scalar
        b.push(sc);
    }
    for cc in 0u8..=4 {
        b.push(2); // CharClass
        b.push(cc);
    }
    b.push(1); // BytesLit [0xAA, 0xBB]
    b.extend_from_slice(&2u16.to_le_bytes());
    b.extend_from_slice(&[0xAA, 0xBB]);
    b.extend_from_slice(&0u32.to_le_bytes());
    b.extend_from_slice(&0u32.to_le_bytes());
    let dec = decode_zug1(&b).ok_or("decode_zug1 all scalars")?;
    assert_eq!(dec.exprs.len(), 18);
    assert!(decode_zug1(&b[..b.len() / 2]).is_none());

    // Invalid rule index, trailing bytes, bytes literal mismatch, bad serialize input.
    let one_u8 = empty_bin_prog(
        vec![RtGrammarRule {
            name: "One".to_owned(),
            kind: RtRuleKind::StructBinary,
            is_lr: false,
            root_expr: 0,
            field_syms: vec![10],
        }],
        vec![
            bin_item(Some(10), 1, RtEndian::Little, None, None),
            RtGExpr::Scalar(RtScalarType::U16),
        ],
        Vec::new(),
    );
    assert!(matches!(
        parse_bytes(&one_u8, 99, &[1, 2]),
        RtGrammarOutcome::Invalid
    ));
    assert!(matches!(
        parse_bytes(&one_u8, 0, &[1, 2, 3]),
        RtGrammarOutcome::SyntaxError(_)
    ));
    assert!(matches!(
        serialize_bytes(&one_u8, 99, &RtGrammarVal::Int(1)),
        RtGrammarOutcome::Invalid
    ));
    let lit_prog = empty_bin_prog(
        vec![RtGrammarRule {
            name: "Lit".to_owned(),
            kind: RtRuleKind::StructBinary,
            is_lr: false,
            root_expr: 0,
            field_syms: vec![],
        }],
        vec![RtGExpr::BytesLit(vec![0xAA, 0xBB])],
        Vec::new(),
    );
    assert!(matches!(
        parse_bytes(&lit_prog, 0, &[0xAA, 0xCC]),
        RtGrammarOutcome::SyntaxError(_)
    ));

    // Exercise all binary scalar codecs (big + little endian) in `user_grammar_rt/{decode,binary}.rs`
    // plus tagged-union and invalid-repeat/invalid-tag decode/parse/serialize branches.
    let scalars_be_le: &[(RtScalarType, RtEndian, &[u8], RtGrammarVal)] = &[
        (
            RtScalarType::U8,
            RtEndian::Big,
            &[0x7F],
            RtGrammarVal::Int(0x7F),
        ),
        (
            RtScalarType::U16,
            RtEndian::Big,
            &[0x01, 0x02],
            RtGrammarVal::Int(0x0102),
        ),
        (
            RtScalarType::U16,
            RtEndian::Little,
            &[0x02, 0x01],
            RtGrammarVal::Int(0x0102),
        ),
        (
            RtScalarType::U32,
            RtEndian::Big,
            &[0, 0, 1, 2],
            RtGrammarVal::Int(258),
        ),
        (
            RtScalarType::U32,
            RtEndian::Little,
            &[2, 1, 0, 0],
            RtGrammarVal::Int(258),
        ),
        (
            RtScalarType::U64,
            RtEndian::Big,
            &[0, 0, 0, 0, 0, 0, 1, 2],
            RtGrammarVal::Int(258),
        ),
        (
            RtScalarType::U64,
            RtEndian::Little,
            &[2, 1, 0, 0, 0, 0, 0, 0],
            RtGrammarVal::Int(258),
        ),
        (
            RtScalarType::I8,
            RtEndian::Big,
            &[0xFE],
            RtGrammarVal::Int(-2),
        ),
        (
            RtScalarType::I16,
            RtEndian::Big,
            &[0xFF, 0xFE],
            RtGrammarVal::Int(-2),
        ),
        (
            RtScalarType::I16,
            RtEndian::Little,
            &[0xFE, 0xFF],
            RtGrammarVal::Int(-2),
        ),
        (
            RtScalarType::I32,
            RtEndian::Big,
            &[0xFF, 0xFF, 0xFF, 0xFE],
            RtGrammarVal::Int(-2),
        ),
        (
            RtScalarType::I32,
            RtEndian::Little,
            &[0xFE, 0xFF, 0xFF, 0xFF],
            RtGrammarVal::Int(-2),
        ),
        (
            RtScalarType::I64,
            RtEndian::Big,
            &[0xFF, 0xFF, 0xFF, 0xFF, 0xFF, 0xFF, 0xFF, 0xFE],
            RtGrammarVal::Int(-2),
        ),
        (
            RtScalarType::I64,
            RtEndian::Little,
            &[0xFE, 0xFF, 0xFF, 0xFF, 0xFF, 0xFF, 0xFF, 0xFF],
            RtGrammarVal::Int(-2),
        ),
        (
            RtScalarType::F32,
            RtEndian::Big,
            &1.5f32.to_be_bytes(),
            RtGrammarVal::F64(1.5),
        ),
        (
            RtScalarType::F32,
            RtEndian::Little,
            &1.5f32.to_le_bytes(),
            RtGrammarVal::F64(1.5),
        ),
        (
            RtScalarType::F64,
            RtEndian::Big,
            &2.25f64.to_be_bytes(),
            RtGrammarVal::F64(2.25),
        ),
        (
            RtScalarType::F64,
            RtEndian::Little,
            &2.25f64.to_le_bytes(),
            RtGrammarVal::F64(2.25),
        ),
        (
            RtScalarType::Bool,
            RtEndian::Big,
            &[1],
            RtGrammarVal::Bool(true),
        ),
    ];
    for &(sc, end, raw, ref want) in scalars_be_le {
        let p = empty_bin_prog(
            vec![RtGrammarRule {
                name: "S".to_owned(),
                kind: RtRuleKind::StructBinary,
                is_lr: false,
                root_expr: 0,
                field_syms: vec![10],
            }],
            vec![bin_item(Some(10), 1, end, None, None), RtGExpr::Scalar(sc)],
            Vec::new(),
        );
        let parsed = parse_bytes(&p, 0, raw);
        let expected_rec = RtGrammarVal::Record(vec![(10, want.clone())]);
        assert_eq!(parsed, RtGrammarOutcome::Ok(expected_rec.clone()));
        assert_eq!(
            serialize_bytes(&p, 0, &expected_rec),
            RtGrammarOutcome::Ok(RtGrammarVal::Bytes(raw.to_vec()))
        );
        // Truncated input -> SyntaxError; wrong value type -> Invalid
        assert!(matches!(
            parse_bytes(&p, 0, &[]),
            RtGrammarOutcome::SyntaxError(_)
        ));
        assert_eq!(
            serialize_bytes(
                &p,
                0,
                &RtGrammarVal::Record(vec![(10, RtGrammarVal::Str("bad".into()))])
            ),
            RtGrammarOutcome::Invalid
        );
    }
    // Invalid bool byte (`2`), non-record serialize, bad decoder tags (`char_class`, `scalar`, `endian`, `rule_kind`).
    let bool_p = empty_bin_prog(
        vec![RtGrammarRule {
            name: "B".to_owned(),
            kind: RtRuleKind::StructBinary,
            is_lr: false,
            root_expr: 0,
            field_syms: vec![10],
        }],
        vec![
            bin_item(Some(10), 1, RtEndian::Big, None, None),
            RtGExpr::Scalar(RtScalarType::Bool),
        ],
        Vec::new(),
    );
    assert!(matches!(
        parse_bytes(&bool_p, 0, &[2]),
        RtGrammarOutcome::SyntaxError(_)
    ));
    assert_eq!(
        serialize_bytes(&bool_p, 0, &RtGrammarVal::Int(1)),
        RtGrammarOutcome::Invalid
    );

    // Exercise invalid tag codes in `decode_zug1`
    for &(bad_tag, bad_sub) in &[(2u8, 99u8), (3, 99), (99, 0)] {
        let mut bad = Vec::new();
        bad.extend_from_slice(ZUG1_MAGIC);
        bad.push(1);
        for sym in [1u32, 2, 3, 4] {
            bad.extend_from_slice(&sym.to_le_bytes());
        }
        bad.extend_from_slice(&0u32.to_le_bytes());
        bad.extend_from_slice(&1u32.to_le_bytes());
        bad.push(bad_tag);
        bad.push(bad_sub);
        assert!(decode_zug1(&bad).is_none());
    }
    assert_eq!(
        serialize_bytes(&lit_prog, 0, &RtGrammarVal::Record(vec![])),
        RtGrammarOutcome::Ok(RtGrammarVal::Bytes(vec![0xAA, 0xBB]))
    );
    Ok(())
}
