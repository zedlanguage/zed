//! Pinned PMU measurements for authenticated TLS records and early rejection.
#![forbid(unsafe_code)]

use std::error::Error;
use std::path::Path;

use zed_benchkit::{
    BenchError, BytesExpectation, CountingAllocator, WorkExpectation, WorkMetric, black_box,
    check_scaling,
};
use zed_codegen::{AtomTable, JitConfig, JitModule, OptLevel};
use zed_driver::{PackageConfig, link_workspace_to_source, load_workspace_from_file};
use zed_intern::{Interner, SymId};
use zed_rt::{DEFAULT_STACK_LIMIT, OwnedWord, RtContext};
use zed_span::FileId;
use zed_stage::{StageLimits, compile_unit_interleaved_with_mode};
use zed_syntax::SyntaxMode;

#[global_allocator]
static ALLOC: CountingAllocator = CountingAllocator;

type Res<T> = Result<T, Box<dyn Error>>;

const BENCH: &str = r#"
struct Input { cap: TlsNetCap, s: TlsSession, key: [int], iv: [int], inner_type: [int], pt: [int], wire: [int] }
prepare(n: int) -> Input {
    pt = for i in 0..<n { bitAnd(i,255) };
    key = for i in 0..<32 { i }; iv = for i in 0..<12 { i };
    s = tls_session_init();
    cap: TlsNetCap = { can_send: true, can_recv: true, peer_bound: true };
    enc: TlsSealed = tls_seal(s,cap,key,iv,[23],pt) else (#capabilityDenied | #tlsSeqOverflow | #tlsRecordOverflow) -> ({ session: s, record: [] });

    { cap: cap, s: s, key: key, iv: iv, inner_type: [23], pt: pt, wire: enc.record }
}
seal_size(b: Input) -> int {
    enc = tls_seal(b.s,b.cap,b.key,b.iv,b.inner_type,b.pt) else (#capabilityDenied | #tlsSeqOverflow | #tlsRecordOverflow) -> ({ session: b.s, record: [] });
    enc.record.len()
}
open_size(b: Input) -> int {
    match tls_open(b.s,b.cap,b.key,b.iv,b.inner_type,b.wire) {
        #capabilityDenied -> -3, #tlsInvalidVersion -> -2,
        #tlsTruncated -> -1, #tlsInvalidContentType -> -1, #tlsRecordOverflow -> -1, #tlsEmptyRecord -> -1,
        #tlsSeqOverflow -> -1, #tlsBadRecordMac -> -1, out -> out.plaintext.len()
    }
}
admit(can_recv: bool, total: int, major: int, hi: int, lo: int) -> int =
    match tls_check_header(can_recv,true,total,23,major,3,hi,lo) {
        #capabilityDenied -> -3, #tlsInvalidVersion -> -2, #tlsTruncated -> -1,
        #tlsInvalidContentType -> -1, #tlsRecordOverflow -> -1, #tlsBadRecordMac -> -1, n -> n
    };
main() -> int = 0;
"#;

fn compile() -> Res<(JitModule, Interner)> {
    let path = Path::new(env!("CARGO_MANIFEST_DIR")).join("../../zed/lib/net/tls13.zed");
    let pkg = PackageConfig {
        syntax_mode: SyntaxMode::DotAssign,
        ..PackageConfig::default()
    };
    let ws = load_workspace_from_file(&path, &pkg)?;
    assert!(!ws.has_errors());
    let linked = link_workspace_to_source(&ws);
    let (before, _) = linked.rsplit_once("\nmain(").ok_or("TLS entry missing")?;
    let src = format!("{before}\n{BENCH}");
    let mut interner = Interner::new();
    let staged = compile_unit_interleaved_with_mode(
        FileId(0),
        &src,
        zed_check::intrinsics::IntrinsicCheckConfig::default(),
        &mut interner,
        StageLimits::default(),
        SyntaxMode::DotAssign,
    )?;
    assert!(
        staged.parsed.errors.is_empty(),
        "{:?}",
        staged.parsed.errors
    );
    assert!(
        staged.resolved.errors.is_empty(),
        "{:?}",
        staged.resolved.errors
    );
    assert!(!staged.typed.has_errors(), "{:?}", staged.typed.diags);
    let elab = staged.elaborated.ok_or("missing elaboration")?;
    let jit = JitModule::compile(
        &elab.module,
        &elab.rc_plan,
        JitConfig {
            atoms: AtomTable::from_interner(&mut interner),
            opt_level: OptLevel::Speed,
            ..JitConfig::default()
        },
    )?;
    Ok((jit, interner))
}

fn measure(jit: &JitModule, prepare: SymId, entry: SymId, mode: i64, name: &str) -> Res<()> {
    const BASE: usize = 256;
    let mut ctx = RtContext::new(DEFAULT_STACK_LIMIT);
    let mut inputs = Vec::new();
    for n in [BASE, 8 * BASE] {
        inputs.push(jit.call_by_name_owned(
            prepare,
            &mut ctx,
            &[&OwnedWord::int(i64::try_from(n)?)],
        )?);
    }
    let rep = check_scaling(
        name,
        BASE,
        3,
        |n| usize::from(n != BASE),
        |&index| {
            let value = jit
                .call_by_name_owned(entry, &mut ctx, &[&inputs[index]])
                .ok()
                .and_then(|out| {
                    let result = out.as_ref(&ctx.heap).ok().and_then(|word| word.as_int());
                    assert!(ctx.heap.release(out).is_ok());
                    result
                });
            let size = if index == 0 { 256 } else { 2048 };
            let expected = if mode == 0 { size + 22 } else { size };
            assert_eq!(value, Some(expected));
            black_box(value)
        },
    )?;
    assert_eq!(rep.metric, WorkMetric::RetiredInstructions);
    eprintln!(
        "{name}: instructions {} -> {} ({:.3}x), bytes {} -> {} ({:?})",
        rep.work_small,
        rep.work_large,
        rep.work_ratio,
        rep.bytes_small,
        rep.bytes_large,
        rep.bytes_ratio
    );
    rep.assert_bytes(BytesExpectation::MustAllocate)?;
    rep.assert_work(WorkExpectation::Linear { min_ratio: 4.0 })?;
    assert!(rep.work_ratio <= 9.0 && rep.bytes_ratio.is_some_and(|r| r <= 9.0));
    for w in inputs {
        ctx.heap.release(w)?;
    }
    assert_eq!(ctx.heap.live_objects(), 0);
    Ok(())
}

#[test]
fn tls_record_instructions_and_allocations() -> Res<()> {
    let (jit, names) = compile()?;
    let prep = names.get("prepare").ok_or("missing prepare")?;
    let seal = names.get("seal_size").ok_or("missing seal")?;
    let open = names.get("open_size").ok_or("missing open")?;
    for (mode, entry, name) in [(0, seal, "seal"), (1, open, "open")] {
        measure(&jit, prep, entry, mode, name)?;
    }
    Ok(())
}

#[test]
fn rejected_transport_headers() -> Res<()> {
    let (jit, names) = compile()?;
    let entry = names.get("admit").ok_or("missing header admission")?;
    let mut ctx = RtContext::new(DEFAULT_STACK_LIMIT);
    for (name, allowed, version, expected) in
        [("invalid_header", true, 0, -2), ("denied", false, 3, -3)]
    {
        let rep = check_scaling(
            name,
            256,
            5,
            |n| {
                let len = i64::try_from(n).expect("small fixture") + 17;
                [
                    OwnedWord::bool(allowed),
                    OwnedWord::int(len + 5),
                    OwnedWord::int(version),
                    OwnedWord::int(len >> 8),
                    OwnedWord::int(len & 255),
                ]
            },
            |args| {
                let result = jit
                    .call_by_name_owned(entry, &mut ctx, &args.each_ref())
                    .expect("header admission");
                assert_eq!(
                    result.as_ref(&ctx.heap).ok().and_then(|w| w.as_int()),
                    Some(expected)
                );
                ctx.heap.release(result).expect("release admission result");
                black_box(expected)
            },
        )?;
        assert_eq!(rep.metric, WorkMetric::RetiredInstructions);
        eprintln!(
            "{name}: instructions {} -> {} ({:.3}x), bytes {} -> {}",
            rep.work_small, rep.work_large, rep.work_ratio, rep.bytes_small, rep.bytes_large
        );
        rep.assert_bytes(BytesExpectation::ExpectZero)?;
        rep.assert_work(WorkExpectation::Sublinear { max_ratio: 1.5 })?;
    }
    assert_eq!(ctx.heap.live_objects(), 0);
    Ok(())
}

#[test]
fn quadratic_negative_control() {
    let r = check_scaling(
        "tls13_quadratic",
        64,
        3,
        |n| n,
        |&n| {
            let mut acc = 0usize;
            for i in 0..n {
                for j in 0..n {
                    acc = acc.wrapping_add(black_box(i ^ j));
                }
            }
            black_box(acc)
        },
    );
    assert!(
        matches!(r, Err(BenchError::WorkLimitExceeded { .. })),
        "{r:?}"
    );
}
