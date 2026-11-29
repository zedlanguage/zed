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
