//! Hardware-PMU `1x -> 8x` scaling benchmark and `O(1)` zero-allocation
//! negative control for `TypeTestSpec::decode` OOM/DoS header guard.

#![forbid(unsafe_code)]

use std::error::Error;

use zed_benchkit::{
    BytesExpectation, CountingAllocator, PREFERRED_RATIO, ScalingReport, WorkExpectation,
    assert_bytes_ratio, assert_work_expectation, black_box, check_scaling,
};
use zed_zir::{TYPE_TEST_SPEC_MAGIC, TypeTestNode, TypeTestSpec};

#[global_allocator]
static ALLOC: CountingAllocator = CountingAllocator;

type TestRes = Result<(), Box<dyn Error>>;

fn assert_linear(rep: &ScalingReport, bytes_exp: BytesExpectation) -> TestRes {
    assert_work_expectation(rep, WorkExpectation::Linear { min_ratio: 4.0 })?;
    assert_bytes_ratio(rep, bytes_exp)?;
    if rep.work_ratio > PREFERRED_RATIO {
        return Err(format!(
            "{} work ratio {:.2}x exceeded preferred {:.1}x",
            rep.name, rep.work_ratio, PREFERRED_RATIO
        )
        .into());
    }
    if let Some(br) = rep.bytes_ratio
        && br > PREFERRED_RATIO
    {
        return Err(format!(
            "{} bytes ratio {:.2}x exceeded preferred {:.1}x",
            rep.name, br, PREFERRED_RATIO
        )
        .into());
    }
    Ok(())
}

fn build_spec_bytes(node_count: usize) -> Vec<u8> {
    let leaf_count = node_count.saturating_sub(1);
    let mut nodes = Vec::with_capacity(node_count);
    for _ in 0..leaf_count {
        nodes.push(TypeTestNode::BoolLit(true));
    }
    let children: Vec<u32> = (0..leaf_count).map(|i| i as u32).collect();
    nodes.push(TypeTestNode::Tuple(children));
    let spec = TypeTestSpec {
        negated: false,
        root: leaf_count as u32,
        nodes,
    };
    spec.encode()
}

fn build_malicious_oom_header(tail_len: usize) -> Vec<u8> {
    let mut bytes = Vec::with_capacity(17 + tail_len);
    bytes.extend_from_slice(TYPE_TEST_SPEC_MAGIC);
    bytes.push(0); // negated = false
    bytes.extend_from_slice(&0u32.to_le_bytes()); // root = 0
    bytes.extend_from_slice(&u32::MAX.to_le_bytes()); // malicious count = u32::MAX
    bytes.resize(17 + tail_len, 0u8);
    bytes
}

#[test]
fn t01_type_test_spec_decode_scales_linearly_1x_to_8x() -> TestRes {
    let rep = check_scaling(
        "type_test_spec_decode_1x_to_8x",
        256,
        2_048,
        build_spec_bytes,
        |wire| {
            let decoded = TypeTestSpec::decode(black_box(wire));
            assert!(decoded.is_some());
            black_box(decoded);
        },
    )?;
    assert_linear(&rep, BytesExpectation::MustAllocate)?;
    Ok(())
}

#[test]
fn t02_type_test_spec_decode_oom_header_refusal_is_o1_zero_alloc() -> TestRes {
    let rep = check_scaling(
        "type_test_spec_decode_oom_refusal_o1",
        256,
        2_048,
        build_malicious_oom_header,
        |wire| {
            let decoded = TypeTestSpec::decode(black_box(wire));
            assert!(decoded.is_none());
            black_box(decoded);
        },
    )?;
    assert_work_expectation(&rep, WorkExpectation::Sublinear { max_ratio: 1.5 })?;
    assert_bytes_ratio(&rep, BytesExpectation::ExpectZero)?;
    Ok(())
}
