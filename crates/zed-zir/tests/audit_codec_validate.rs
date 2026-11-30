//! Regression tests for binary codec anti-OOM and validator orphan-node audit findings.

use std::error::Error;

use zed_intern::Interner;
use zed_num::Int;
use zed_span::Span;
use zed_zir::{
    CodecError, ConstId, ConstVal, EdgeFact, IdSpan, ModuleBuilder, Node, NodeKind, RegionId,
    RegionKind, ZirError, ZirType, decode_binary, encode_binary, validate_module,
};

type TestRes = Result<(), Box<dyn Error>>;

fn binary_value_prefix() -> Vec<u8> {
    let mut buf = Vec::new();
    buf.extend_from_slice(b"ZIR\0");
    buf.extend_from_slice(&1u16.to_le_bytes()); // version
    buf.extend_from_slice(&0u16.to_le_bytes()); // flags
    buf.extend_from_slice(&0u32.to_le_bytes()); // 0 symbols
    buf.push(0); // entry = None
    buf.extend_from_slice(&0u32.to_le_bytes()); // 0 consts
    buf.extend_from_slice(&1u32.to_le_bytes()); // 1 value
    buf.extend_from_slice(&0u32.to_le_bytes()); // value.region = 0
    buf.push(0); // ValueOrigin::RegionParam
    buf.extend_from_slice(&0u32.to_le_bytes()); // origin.region = 0
    buf.extend_from_slice(&0u32.to_le_bytes()); // origin.index = 0
    buf.push(0); // name = None
    buf
}

#[test]
fn binary_nested_type_oom_bomb_rejected_cleanly() -> TestRes {
    let mut interner = Interner::new();

    // 2,000 nested [tag, remaining] Tuple and Union bombs (~10 KB each).
    for tag in [11u8, 14u8] {
        let mut payload = binary_value_prefix();
        let frames: usize = 2_000;
        let total_type_bytes = frames * 5;
        for i in 0..frames {
            let rem_after = total_type_bytes - (i + 1) * 5;
            let claim = u32::try_from(rem_after.max(1)).unwrap_or(1);
            payload.push(tag);
            payload.extend_from_slice(&claim.to_le_bytes());
        }
        assert!(matches!(
            decode_binary(&payload, &mut interner),
            Err(CodecError::Truncated { .. })
        ));
    }

    // Nested Fn([13, half, half]) bomb.
    let mut fn_bomb = binary_value_prefix();
    let fn_frames: usize = 1_000;
    let fn_bytes = fn_frames * 9;
    for i in 0..fn_frames {
        let rem_after = fn_bytes - (i + 1) * 9;
        let half = u32::try_from((rem_after / 2).max(1)).unwrap_or(1);
        fn_bomb.push(13);
        fn_bomb.extend_from_slice(&half.to_le_bytes());
        fn_bomb.extend_from_slice(&half.to_le_bytes());
    }
    assert!(matches!(
        decode_binary(&fn_bomb, &mut interner),
        Err(CodecError::Truncated { .. })
    ));

    // Tuple(10) followed by Array chain exhausting remaining budget.
    let mut arr_bomb = binary_value_prefix();
    arr_bomb.push(11);
    arr_bomb.extend_from_slice(&10u32.to_le_bytes());
    arr_bomb.extend(std::iter::repeat_n(12u8, 10));
    assert!(matches!(
        decode_binary(&arr_bomb, &mut interner),
        Err(CodecError::Truncated { .. })
    ));
    Ok(())
}

#[test]
fn orphan_nodes_rejected_by_validator_and_binary_decoder() -> TestRes {
    let mut interner = Interner::new();
    let mut b = ModuleBuilder::new();
    let span = Span::synthetic();
    let int_f = EdgeFact::typed(ZirType::Int);
    let (r0, _) = b.create_region(RegionKind::Function, &[])?;
    let (_, c0) = b.emit_const(r0, ConstVal::Int(Int::from(7)), int_f, span)?;
    b.set_region_results(r0, &[c0])?;
    let name = interner.intern("main");
    let fid = b.add_function(name, r0, true, span)?;
    b.set_entry(fid);
    let base = b.finish();
    validate_module(&base)?;

    // Case 1: orphan node with out-of-bounds RegionId and ConstId.
    let mut bad_oob = base.clone();
    bad_oob.nodes.push(Node {
        region: RegionId(999_999),
        kind: NodeKind::Const(ConstId(999_999)),
        inputs: IdSpan::EMPTY,
        outputs: IdSpan::EMPTY,
    });
    bad_oob.node_spans.push(span);
    assert!(matches!(
        validate_module(&bad_oob),
        Err(ZirError::RegionOutOfBounds {
            region: RegionId(999_999),
            ..
        })
    ));
    let wire_oob = encode_binary(&bad_oob, &interner)?;
    assert!(matches!(
        decode_binary(&wire_oob, &mut interner),
        Err(CodecError::Validation(ZirError::RegionOutOfBounds { .. }))
    ));

    // Case 2: orphan node claiming valid RegionId(0) but unlisted in regions[0].nodes.
    let mut bad_orphan = base;
    let orphan_nid = bad_orphan.nodes.push(Node {
        region: r0,
        kind: NodeKind::Const(ConstId(0)),
        inputs: IdSpan::EMPTY,
        outputs: IdSpan::EMPTY,
    });
    bad_orphan.node_spans.push(span);
    assert!(matches!(
        validate_module(&bad_orphan),
        Err(ZirError::OrphanNode { node, region }) if node == orphan_nid && region == r0
    ));
    let wire_orphan = encode_binary(&bad_orphan, &interner)?;
    assert!(matches!(
        decode_binary(&wire_orphan, &mut interner),
        Err(CodecError::Validation(ZirError::OrphanNode { .. }))
    ));
    Ok(())
}

#[test]
fn orphan_regions_duplicate_returns_and_return_mismatch_rejected() -> TestRes {
    let mut interner = Interner::new();
    let span = Span::synthetic();
    let int_f = EdgeFact::typed(ZirType::Int);
    let main_sym = interner.intern("main");

    // Case 1: unreferenced orphan region rejected by validator and binary decoder.
    let mut b = ModuleBuilder::new();
    let (fid, r0, _) = b.begin_function(main_sym, &[], true, span)?;
    b.set_entry(fid);
    let (_, c0) = b.emit_const(r0, ConstVal::Int(Int::from(1)), int_f.clone(), span)?;
    b.set_region_results(r0, &[c0])?;
    let (r_orphan, _) = b.create_region(RegionKind::Function, &[])?;
    b.set_region_results(r_orphan, &[])?;
    let m_orphan = b.finish();
    assert!(matches!(
        validate_module(&m_orphan),
        Err(ZirError::OrphanRegion { region }) if region == r_orphan
    ));
    let wire_orphan = encode_binary(&m_orphan, &interner)?;
    assert!(matches!(
        decode_binary(&wire_orphan, &mut interner),
        Err(CodecError::Validation(ZirError::OrphanRegion { region })) if region == r_orphan
    ));

    // Case 2: multiple Return nodes in one region rejected by validator and binary decoder.
    let mut b = ModuleBuilder::new();
    let (fid, r0, _) = b.begin_function(main_sym, &[], true, span)?;
    b.set_entry(fid);
    let (_, c0) = b.emit_const(r0, ConstVal::Int(Int::from(7)), int_f.clone(), span)?;
    b.set_region_results(r0, &[c0])?;
    let _ = b.emit_return(r0, &[c0], span)?;
    let dup_ret = b.emit_return(r0, &[c0], span)?;
    let m_dup = b.finish();
    assert!(matches!(
        validate_module(&m_dup),
        Err(ZirError::DuplicateReturn { region, node }) if region == r0 && node == dup_ret
    ));
    let wire_dup = encode_binary(&m_dup, &interner)?;
    assert!(matches!(
        decode_binary(&wire_dup, &mut interner),
        Err(CodecError::Validation(ZirError::DuplicateReturn { .. }))
    ));

    // Case 3: Return inputs with matching arity but wrong ValueId rejected.
    let mut b = ModuleBuilder::new();
    let (fid, r0, _) = b.begin_function(main_sym, &[], true, span)?;
    b.set_entry(fid);
    let (_, c0) = b.emit_const(r0, ConstVal::Int(Int::from(7)), int_f.clone(), span)?;
    let (_, c1) = b.emit_const(r0, ConstVal::Int(Int::from(9)), int_f, span)?;
    b.set_region_results(r0, &[c0])?;
    let bad_ret = b.emit_return(r0, &[c1], span)?;
    let m_mismatch = b.finish();
    assert!(matches!(
        validate_module(&m_mismatch),
        Err(ZirError::ReturnResultMismatch {
            region,
            node,
            slot: 0,
            expected,
            got,
        }) if region == r0 && node == bad_ret && expected == c0 && got == c1
    ));
    let wire_mismatch = encode_binary(&m_mismatch, &interner)?;
    assert!(matches!(
        decode_binary(&wire_mismatch, &mut interner),
        Err(CodecError::Validation(
            ZirError::ReturnResultMismatch { .. }
        ))
    ));
    Ok(())
}
