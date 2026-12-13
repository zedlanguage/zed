//! Unit tests for [`crate::ml_kernel`] plan types, decoders, digests, and validators.

use crate::ml_kernel::{
    BatchLiftPlan, KernelShape, LiftDecision, MlKernelError, PhysDim, QUANT_PLAN_TAG, QuantCodec,
    QuantFormat, QuantKernelPlan, ReduceChainKind, ReduceFusionPlan, ReduceSchedule,
    ReductionOrder, ScanCheckpointPlan, plans_digest,
};
use crate::{FuncId, NodeId, ValueId, ZirError};

fn plan(format: QuantFormat) -> QuantKernelPlan {
    QuantKernelPlan {
        theta: NodeId(1),
        update: NodeId(2),
        format,
        codec: format.canonical_codec(),
        shape: KernelShape::Gemv,
        block: format.canonical_block(),
        super_block: if format == QuantFormat::Q4K { 256 } else { 0 },
        lanes: 8,
        order: ReductionOrder::SequentialLeftToRight,
        row_parallel: true,
    }
}

#[test]
fn formats_decode_exactly() {
    assert_eq!(QuantFormat::I2.decode_table(), vec![-2.0, -1.0, 0.0, 1.0]);
    assert_eq!(QuantFormat::I4.decode(0), -8.0);
    assert_eq!(QuantFormat::Q4K.decode(15), 7.0);
    assert_eq!(QuantFormat::I8.decode(0xFF), -1.0);
    assert_eq!(QuantFormat::Q80.decode(0x7F), 127.0);
    let fp4 = QuantFormat::MxFp4.decode_table();
    assert_eq!(&fp4[..8], &[0.0, 0.5, 1.0, 1.5, 2.0, 3.0, 4.0, 6.0]);
    assert_eq!(fp4[9], -0.5);
    assert_eq!(QuantFormat::NvFp4.decode(0xF), -6.0);
    let fp8 = QuantFormat::Fp8E4M3.decode_table();
    assert_eq!(fp8.len(), 256);
    assert_eq!(fp8[0x7E], 448.0);
    assert_eq!(fp8[0x01], 2f64.powi(-9));
    assert_eq!(fp8[0x38], 1.0);
    assert_eq!(fp8[0xB8], -1.0);
    assert!(fp8[0x7F].is_nan() && fp8[0xFF].is_nan());
    for (i, f) in QuantFormat::ALL.iter().enumerate() {
        assert_eq!(usize::from(f.tag()), i + 1);
        assert_eq!(f.canonical_codec().lut, f.lut_decoded());
    }
}

#[test]
fn codec_extracts_packed_codes() {
    let c = QuantFormat::I4.canonical_codec();
    assert_eq!(
        (c.codes_per_word, c.mask, c.zero_point, c.code_bits()),
        (2, 15, 8, 4)
    );
    let words = [0x9F_i64, 0x10];
    assert_eq!(c.extract(&words, 0), 7);
    assert_eq!(c.extract(&words, 1), 1);
    assert_eq!(c.extract(&words, 2), -8);
    assert_eq!(c.extract(&words, 3), -7);
    assert_eq!(c.extract(&words, 99), -8);
    let raw = QuantFormat::Q80.canonical_codec();
    assert_eq!((raw.code_bits(), raw.mask_i64()), (64, -1));
    assert_eq!(raw.extract(&[-5, 9], 1), 9);
    let i2 = QuantFormat::I2.canonical_codec();
    assert_eq!(i2.extract(&[0b1110_0100], 3), 1);
}

#[test]
fn quant_plan_validation_and_digest() {
    for f in QuantFormat::ALL {
        assert_eq!(plan(f).validate(), Ok(()), "{f:?}");
    }
    let mut p = plan(QuantFormat::I4);
    p.lanes = 0;
    assert!(matches!(
        p.validate(),
        Err(MlKernelError::InvalidTile { .. })
    ));
    p.lanes = 3;
    assert!(matches!(
        p.validate(),
        Err(MlKernelError::InvalidTile {
            block: 32,
            lanes: 3
        })
    ));
    let mut q = plan(QuantFormat::I4);
    q.codec.lut = true;
    assert!(matches!(
        q.validate(),
        Err(MlKernelError::InvalidCodec { .. })
    ));
    let mut r = plan(QuantFormat::Q4K);
    r.super_block = 48;
    assert!(r.validate().is_err());
    let mut s = plan(QuantFormat::I4);
    s.codec.mask = 3;
    assert!(s.validate().is_err());
    let base = plan(QuantFormat::I4);
    let mut renumbered = base;
    renumbered.theta = NodeId(77);
    assert_eq!(base.digest(), renumbered.digest());
    let mut shapes = vec![base.digest()];
    for shape in [KernelShape::Dot, KernelShape::Gemm] {
        let mut x = base;
        x.shape = shape;
        x.order = ReductionOrder::CanonicalBlockTree;
        shapes.push(x.digest());
    }
    shapes.dedup();
    assert_eq!(shapes.len(), 3);
    assert_ne!(
        plans_digest(QUANT_PLAN_TAG, &shapes),
        plans_digest(QUANT_PLAN_TAG, &shapes[..1])
    );
    let msg = MlKernelError::from(ZirError::EmptyGraph).to_string();
    assert!(!msg.is_empty());
}

fn reduce() -> ReduceFusionPlan {
    ReduceFusionPlan {
        buffer: ValueId(3),
        producer: Some(NodeId(4)),
        consumers: vec![NodeId(5), NodeId(6), NodeId(7)],
        levels: vec![0, 1, 1],
        kind: ReduceChainKind::SoftmaxWeighted,
        schedule: ReduceSchedule::LeveledRemat,
        passes_before: 4,
        passes_after: 2,
        buffer_eliminated: true,
        tile: 64,
        nest_depth: 1,
    }
}

#[test]
fn reduce_plan_validation_and_digest() {
    assert_eq!(reduce().validate(), Ok(()));
    let cases: [fn(&mut ReduceFusionPlan); 5] = [
        |p| p.consumers.clear(),
        |p| p.levels.truncate(1),
        |p| p.passes_after = 9,
        |p| p.buffer_eliminated = false,
        |p| p.tile = 0,
    ];
    for mutate in cases {
        let mut p = reduce();
        mutate(&mut p);
        assert!(matches!(
            p.validate(),
            Err(MlKernelError::InvalidFusion { .. })
        ));
    }
    let mut kinds = Vec::new();
    for (kind, schedule) in [
        (
            ReduceChainKind::SoftmaxWeighted,
            ReduceSchedule::OnlineRescale,
        ),
        (
            ReduceChainKind::EpilogueNorm,
            ReduceSchedule::LeveledBuffered,
        ),
        (ReduceChainKind::Independent, ReduceSchedule::LeveledRemat),
    ] {
        let mut p = reduce();
        p.kind = kind;
        p.schedule = schedule;
        kinds.push(p.digest());
    }
    kinds.dedup();
    assert_eq!(kinds.len(), 3);
}

#[test]
fn batch_scan_plans_and_units() {
    let b = BatchLiftPlan {
        outer: NodeId(1),
        inner: NodeId(2),
        batch_stride: 1,
        inner_stride: 0,
        decision: LiftDecision::LiftInward,
        lanes: 8,
    };
    let mut k = b;
    k.decision = LiftDecision::KeepContiguous;
    assert_ne!(b.digest(), k.digest());
    let v = PhysDim::METER.per(PhysDim::SECOND);
    assert_eq!(v.times(PhysDim::SECOND), PhysDim::METER);
    assert_eq!(PhysDim::METER.expect(PhysDim::METER), Ok(PhysDim::METER));
    assert!(matches!(
        v.expect(PhysDim::ONE),
        Err(MlKernelError::UnitMismatch { .. })
    ));
    assert_eq!(PhysDim([127; 7]).times(PhysDim([1; 7])), PhysDim([127; 7]));
    let s = ScanCheckpointPlan {
        theta: NodeId(1),
        primal: FuncId(0),
        steps: 64,
        slots: 6,
        forward_steps: 200,
        state_dim: PhysDim::METER,
        grad_dim: v,
    };
    let mut t = s;
    t.slots = 5;
    assert_ne!(s.digest(), t.digest());
    let codec = QuantCodec {
        codes_per_word: 4,
        mask: 3,
        zero_point: 2,
        lut: false,
    };
    assert_eq!(codec.code_bits(), 2);
}
