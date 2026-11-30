//! Strict `O(n log n)` 1x-vs-8x scaling and zero-overhead tests for `zed-zir` keypaths.

use std::error::Error;
use std::hint::black_box;

use zed_benchkit::{CountingAllocator, PREFERRED_RATIO, ScalingReport, check_scaling};
use zed_intern::Interner;
use zed_num::Int;
use zed_span::{BytePos, FileId, Span};
use zed_zir::{
    BINARY_FLAGS_FULL, ConstVal, EdgeFact, KeyPath, KeyStep, LineageTransform, ModuleBuilder,
    OriginDescriptor, ParamSpec, PrimOp, ValueId, ValueKeyPath, ZirError, ZirModule, ZirType,
    alpha_hash_module, build_zir_lineage, decode_binary, decode_text, encode_binary, encode_text,
    validate_module,
};

#[global_allocator]
static ALLOC: CountingAllocator = CountingAllocator;

type TestRes = Result<(), Box<dyn Error>>;

fn build_keypath_module_res(n: usize) -> Result<(ZirModule, Interner, Vec<ValueId>), ZirError> {
    let mut interner = Interner::new();
    let f_main = interner.intern("kp_bench");
    let p_x = interner.intern("x");
    let fld = interner.intern("val");
    let lbl = interner.intern("step");
    let sp = Span::new(FileId(1), BytePos(0), BytePos(8));
    let int_f = EdgeFact::typed(ZirType::Int);

    let mut b = ModuleBuilder::new();
    let (fid, r0, params) =
        b.begin_function(f_main, &[ParamSpec::named(p_x, int_f.clone())], true, sp)?;
    b.set_entry(fid);
    b.attach_keypath(ValueKeyPath::root(
        params[0],
        KeyPath::from_steps(vec![KeyStep::Rank(0), KeyStep::Field(fld)]),
        OriginDescriptor::new(Some(lbl), sp),
    ))?;

    let mut cur = params[0];
    let mut bucket_tails = Vec::with_capacity(n / 8 + 1);
    for i in 0..n {
        let (_, c) = b.emit_const(r0, ConstVal::Int(Int::from(i as i64)), int_f.clone(), sp)?;
        let (_, next) = b.emit_prim(r0, PrimOp::Add, &[cur, c], int_f.clone(), sp)?;
        let (src, tr, kp) = if i % 8 == 0 {
            (
                params[0],
                LineageTransform::Widen,
                KeyPath::from_steps(vec![
                    KeyStep::Rank((i / 8) as u64),
                    KeyStep::DynamicKey(c),
                    KeyStep::Field(fld),
                ]),
            )
        } else if i % 8 == 3 {
            (
                cur,
                LineageTransform::Repack(vec![1, 0]),
                KeyPath::from_steps(vec![KeyStep::Field(fld), KeyStep::SeqKey(i as u64)]),
            )
        } else if i % 8 == 6 {
            (
                cur,
                LineageTransform::Truncate { kept_levels: 1 },
                KeyPath::from_steps(vec![KeyStep::Gen(i as i64)]),
            )
        } else {
            (
                cur,
                LineageTransform::Preserve,
                KeyPath::from_steps(vec![
                    KeyStep::Rank((i / 8) as u64),
                    KeyStep::SeqKey(i as u64),
                ]),
            )
        };
        b.attach_keypath(ValueKeyPath::derived(
            next,
            src,
            tr,
            kp,
            OriginDescriptor::new(Some(lbl), sp),
        ))?;
        if i % 8 == 7 || i + 1 == n {
            bucket_tails.push(next);
        }
        cur = next;
    }
    b.set_region_results(r0, &[cur])?;
    Ok((b.finish(), interner, bucket_tails))
}

fn build_keypath_module(n: usize) -> (ZirModule, Interner, Vec<ValueId>) {
    let res = build_keypath_module_res(n);
    assert!(res.is_ok());
    res.unwrap_or_else(|_| (ZirModule::new(), Interner::new(), Vec::new()))
}

fn assert_preferred(rep: &ScalingReport) {
    eprintln!(
        "[scaling] {}: n={}..{} metric={:?} work={:.2}x ({}->{}) bytes={:.2}x ({}->{}) (preferred <= {:.1}x)",
        rep.name,
        rep.small_n,
        rep.large_n,
        rep.metric,
        rep.work_ratio,
        rep.work_small,
        rep.work_large,
        rep.bytes_ratio.unwrap_or(0.0),
        rep.bytes_small,
        rep.bytes_large,
        PREFERRED_RATIO
    );
    assert!(
        !rep.above_preferred,
        "{} exceeded 9.0x preferred ceiling: work={:.2}x bytes={:?}",
        rep.name, rep.work_ratio, rep.bytes_ratio
    );
    assert!(rep.work_ratio <= PREFERRED_RATIO);
    assert!(rep.bytes_ratio.is_some_and(|r| r <= PREFERRED_RATIO));
}

#[test]
fn zir_keypaths_scaling_1x_vs_8x_suite() -> TestRes {
    let rep_lin = check_scaling(
        "zir_keypath_validate_hash_and_lineage",
        400,
        3,
        build_keypath_module,
        |(module, interner, tails)| {
            assert!(validate_module(module).is_ok());
            if let Ok(digest) = alpha_hash_module(module, interner) {
                black_box(digest);
            }
            if let Ok(lineage) = build_zir_lineage(module, interner) {
                let mut total_hops = 0usize;
                for &tail in tails {
                    total_hops += lineage.trace_back(tail).len();
                }
                black_box((lineage.len(), total_hops));
            }
        },
    )?;
    assert_preferred(&rep_lin);

    let rep_codec = check_scaling(
        "zir_keypath_bin_and_text_codecs",
        300,
        3,
        build_keypath_module,
        |(module, interner, _)| {
            if let Ok(bin) = encode_binary(module, interner) {
                let mut i_bin = Interner::new();
                let dec_bin = decode_binary(&bin, &mut i_bin);
                assert!(dec_bin.is_ok());
                if let Ok(decoded) = dec_bin {
                    black_box(decoded.keypaths.len());
                }
            }
            if let Ok(txt) = encode_text(module, interner) {
                let mut i_txt = Interner::new();
                let dec_txt = decode_text(&txt, &mut i_txt);
                assert!(dec_txt.is_ok());
                if let Ok(decoded) = dec_txt {
                    black_box(decoded.keypaths.len());
                }
            }
        },
    )?;
    assert_preferred(&rep_codec);

    let (mut plain, interner, _) = build_keypath_module(400);
    plain.keypaths.clear();
    let bin = encode_binary(&plain, &interner)?;
    assert_eq!(u16::from_le_bytes([bin[6], bin[7]]), BINARY_FLAGS_FULL);
    let txt = encode_text(&plain, &interner)?;
    assert!(!txt.contains("(keypaths"));
    let lin = build_zir_lineage(&plain, &interner)?;
    assert!(lin.is_empty());

    Ok(())
}
