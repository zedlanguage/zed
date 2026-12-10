#![forbid(unsafe_code)]
//! Pinned hardware-PMU `1x -> 8x` scaling suite for the `zed/selfhost/verify/` port
//! (`ZED_BENCH_REQUIRE_PMU=1 --profile bench-test -- --test-threads=1`).
//!
//! Covers:
//! 1. Linear `O(N)` (`<= 9.0x`, `MustAllocate`) Farkas positive-combination replay (`N = 32 -> 256`).
//! 2. Linear `O(N)` (`<= 9.0x`, `MustAllocate`) sparse diagonal `BilinearCert` verification (`N = 32 -> 256`).
//! 3. Linear `O(N)` (`<= 9.0x`, `MustAllocate`) `VerifyCert` structural validation (`N = 32 -> 256`).
//! 4. Sublinear `O(log N)` (`<= 2.0x`) `Fenwick` prefix search + `O(1)` (`<= 1.5x`, `ExpectZero`)
//!    `Fenwick` total query (`N = 64 -> 512`).
//! 5. Negative controls proving `WorkLimitExceeded`, `UnexpectedAllocation`, and
//!    `SublinearLimitExceeded` all fail loudly.

#[expect(dead_code, reason = "shared test helper module")]
#[path = "r8_selfhost_port_verify/corpus.rs"]
mod corpus;
#[expect(dead_code, reason = "shared test helper module")]
#[path = "r8_selfhost_port_verify/helpers.rs"]
mod helpers;

use std::error::Error;

use corpus::{Oracle, bytes_val};
use zed_benchkit::{
    BenchError, BytesExpectation, CountingAllocator, ScalingReport, WorkExpectation, black_box,
    check_scaling, check_scaling_fresh,
};
use zed_driver::kernel_to_word;
use zed_hash::{Domain, Hasher};
use zed_num::Int;
use zed_rt::{OwnedWord, RtContext};
use zed_verify::{
    AlgebraLawId, BilinearCert, FactorEntry, FarkasCert, FarkasStep, LinearIneq, LinearProblem,
    LinearWitness, RewriteStep, StepJustification, TensorEntry, VarDomain, VerifyCert,
    encode_bilinear_cert, encode_linear_witness, encode_verify_cert,
};

#[global_allocator]
static ALLOC: CountingAllocator = CountingAllocator;

type BenchRes = Result<(), Box<dyn Error>>;

const HARD_CAP: f64 = 10.5;
const PREFERRED: f64 = 9.0;

const LINEAR_GLUE: &str = r#"//! Linear-scaling probes for `farkas`, `bilinear`, and `cert_validate`.
import verify.bilinear.{bilinear_decode, verify_bilinear_cert};
import verify.bilinear.types.{BilinearCert};
import verify.cert.{LinearWitness, VerifyCert};
import verify.cert_codec.{decode_linear_witness, decode_verify_cert};
import verify.cert_validate.{validate_verify_cert};
import verify.farkas.{verify_farkas};

/// Decodes a `LinearWitness` fixture outside the measured closure.
bench_dec_lin(bs: [int]) -> LinearWitness | #none = match decode_linear_witness(bs) {
  #ok(w) -> w,
  #err(_) -> #none,
};

/// Decodes a `BilinearCert` fixture outside the measured closure.
bench_dec_bi(bs: [int]) -> BilinearCert | #none = match bilinear_decode(bs) {
  #ok(c) -> c,
  #err(_) -> #none,
};

/// Decodes a `VerifyCert` fixture outside the measured closure.
bench_dec_cert(bs: [int]) -> VerifyCert | #none = match decode_verify_cert(bs) {
  #ok(c) -> c,
  #err(_) -> #none,
};

/// Measures `verify_farkas` over a pre-decoded `LinearWitness`.
probe_farkas(w: LinearWitness | #none) -> int = match w {
  #none -> -1,
  lw -> match verify_farkas(lw.problem, lw.cert) { #ok(_) -> lw.cert.steps.len, #err(_) -> -1 },
};

/// Measures `verify_bilinear_cert` over a pre-decoded `BilinearCert`.
probe_bilinear(c: BilinearCert | #none) -> int = match c {
  #none -> -1,
  bc -> match verify_bilinear_cert(bc) { #ok(rep) -> rep.evaluated_terms, #err(_) -> -1 },
};

/// Measures `validate_verify_cert` over a pre-decoded `VerifyCert`.
probe_cert_validate(c: VerifyCert | #none) -> int = match c {
  #none -> -1,
  vc -> match validate_verify_cert(vc) { #ok -> vc.steps.len, #err(_) -> -1 },
};

/// Entry point required by the workspace loader.
main() -> int {
  1
}
"#;

const FENWICK_GLUE: &str = r#"//! `O(log n)` Fenwick prefix search probe for `law_replay.btree_seq`.
import verify.law_replay.btree_seq.{Fenwick, fenwick_build, fenwick_find};

/// Builds a Fenwick tree of `n` ones outside the measured closure.
bench_fenwick(n: int) -> Fenwick = {
  counts = loop i {
    initial .out: [int] = [];
    while i < n;
    out' = out.push(1);
  }.out;
  fenwick_build(counts)
};

/// `O(log n)` prefix search in `fw`.
probe_fenwick_find(fw: Fenwick, target: int) -> int = match fenwick_find(fw, target) {
  #some(p) -> p[0] + 1,
  #none -> -1,
};

/// Entry point required by the workspace loader.
main() -> int {
  1
}
"#;

/// Separate minimal module with zero indirect calls so `fenwick_total` allocates `0` bytes.
const FENWICK_TOTAL_GLUE: &str = r#"//! `O(1)` zero-allocation Fenwick total query probe.
import verify.law_replay.btree_seq.{Fenwick, fenwick_total};

/// `O(1)` zero-allocation total query on `fw`.
probe_fenwick_total(fw: Fenwick) -> int = fenwick_total(fw);

/// Entry point required by the workspace loader.
main() -> int {
  1
}
"#;

fn build_farkas_chain_wire(n: usize) -> Vec<u8> {
    let mut premises = Vec::with_capacity(n + 1);
    premises.push(LinearIneq::from_pairs(&[(0, 1)], 0));
    for k in 0..n {
        premises.push(LinearIneq::from_pairs(
            &[(k as u32, -1), ((k + 1) as u32, 1)],
            0,
        ));
    }
    premises.push(LinearIneq::from_pairs(&[(n as u32, -1)], -1));
    let mut steps = Vec::with_capacity(2 * n + 3);
    steps.push(FarkasStep::Premise(0));
    let mut acc_step = 0_u32;
    for k in 1..=(n + 1) {
        let p_step = steps.len() as u32;
        steps.push(FarkasStep::Premise(k as u32));
        let next_step = steps.len() as u32;
        steps.push(FarkasStep::add_scaled(
            Int::from(1),
            acc_step,
            Int::from(1),
            p_step,
        ));
        acc_step = next_step;
    }
    encode_linear_witness(&LinearWitness {
        problem: LinearProblem {
            domains: vec![VarDomain::Int; n + 1],
            premises,
            goal: None,
        },
        cert: FarkasCert { steps },
    })
}

fn build_bilinear_diag_wire(n: usize) -> Vec<u8> {
    let cert = BilinearCert {
        dim_a: n as u32,
        dim_b: n as u32,
        dim_c: n as u32,
        rank_count: n as u32,
        scale: Int::from(1),
        target: (0..n as u32)
            .map(|k| TensorEntry::new(k, k, k, 1))
            .collect(),
        u: (0..n as u32).map(|k| FactorEntry::new(k, k, 1)).collect(),
        v: (0..n as u32).map(|k| FactorEntry::new(k, k, 1)).collect(),
        w: (0..n as u32).map(|k| FactorEntry::new(k, k, 1)).collect(),
    };
    encode_bilinear_cert(&cert)
}

fn build_verify_cert_wire(n: usize) -> Vec<u8> {
    let digs: Vec<_> = (0..=n)
        .map(|k| Hasher::hash_str(Domain::Cert, &format!("state-{k}")))
        .collect();
    let steps = (0..n)
        .map(|k| RewriteStep {
            before: digs[k],
            after: digs[k + 1],
            matched: vec![k as u32],
            justification: StepJustification::Law {
                law: AlgebraLawId::IdentityReindex,
                side: None,
            },
        })
        .collect();
    encode_verify_cert(&VerifyCert {
        initial: digs[0],
        final_addr: digs[n],
        steps,
    })
}

fn alloc_bytes(rt: &mut RtContext, bytes: &[u8]) -> Result<OwnedWord, Box<dyn Error>> {
    Ok(kernel_to_word(rt, &bytes_val(bytes))?)
}

fn measure(
    sh: &Oracle,
    rt: &mut RtContext,
    label: &str,
    fn_name: &str,
    small_n: usize,
    args: [&[&OwnedWord]; 2],
) -> Result<ScalingReport, Box<dyn Error>> {
    let sym = sh.sym(fn_name)?;
    let pick = |n: usize| if n == small_n { args[0] } else { args[1] };
    let reps = if cfg!(debug_assertions) { 3 } else { 5 };
    let rep = check_scaling(label, small_n, reps, pick, |a| {
        let v = sh
            .call_sym_owned(sym, rt, a)
            .ok()
            .and_then(|out| {
                let iv = out.as_ref(&rt.heap).ok().and_then(|r| r.as_int());
                let _ = rt.heap.release(out);
                iv
            })
            .unwrap_or(-1);
        assert!(v > 0, "{fn_name} returned {v}");
        black_box(v)
    })?;
    eprintln!(
        "[r8_selfhost_port_verify_scaling] {}: metric={:?} work={:.2}x ({}->{}) bytes={:?} ({}->{})",
        rep.name,
        rep.metric,
        rep.work_ratio,
        rep.work_small,
        rep.work_large,
        rep.bytes_ratio,
        rep.bytes_small,
        rep.bytes_large,
    );
    assert!(
        rep.work_ratio < HARD_CAP,
        "{label} work {:.2}x >= {HARD_CAP}x",
        rep.work_ratio
    );
    Ok(rep)
}

fn check_linear(
    sh: &Oracle,
    rt: &mut RtContext,
    label: &str,
    fn_name: &str,
    small_n: usize,
    args: [&[&OwnedWord]; 2],
) -> BenchRes {
    let rep = measure(sh, rt, label, fn_name, small_n, args)?;
    rep.assert_work(WorkExpectation::Linear { min_ratio: 4.0 })?;
    rep.assert_bytes(BytesExpectation::MustAllocate)?;
    assert!(
        !rep.above_preferred && rep.work_ratio <= PREFERRED,
        "{label} work {:.2}x > {PREFERRED}x",
        rep.work_ratio
    );
    if let Some(b) = rep.bytes_ratio {
        assert!(b <= PREFERRED, "{label} bytes {b:.2}x > {PREFERRED}x");
    }
    Ok(())
}

fn release_all(rt: &mut RtContext, words: Vec<OwnedWord>) -> BenchRes {
    for w in words {
        rt.heap.release(w).map_err(|e| format!("{e:?}"))?;
    }
    assert_eq!(rt.heap.live_objects(), 0, "Perceus RC leak");
    Ok(())
}

#[test]
fn scaling_verify_farkas_and_cert_validate_linear_must_allocate() -> BenchRes {
    let small_n = if cfg!(debug_assertions) { 16 } else { 32 };
    let sh = Oracle::compile_staged(
        "scaling_farkas_cert",
        LINEAR_GLUE,
        &[
            "bench_dec_lin",
            "bench_dec_cert",
            "probe_farkas",
            "probe_cert_validate",
        ],
    )?;
    let mut rt = RtContext::default();
    let lb_s = alloc_bytes(&mut rt, &build_farkas_chain_wire(small_n))?;
    let lb_l = alloc_bytes(&mut rt, &build_farkas_chain_wire(small_n * 8))?;
    let lw_s = sh.call_owned(&mut rt, "bench_dec_lin", &[&lb_s])?;
    let lw_l = sh.call_owned(&mut rt, "bench_dec_lin", &[&lb_l])?;
    check_linear(
        &sh,
        &mut rt,
        &format!("verify_farkas_chain_{small_n}_to_{}", small_n * 8),
        "probe_farkas",
        small_n,
        [&[&lw_s][..], &[&lw_l][..]],
    )?;

    let cb_s = alloc_bytes(&mut rt, &build_verify_cert_wire(small_n))?;
    let cb_l = alloc_bytes(&mut rt, &build_verify_cert_wire(small_n * 8))?;
    let vc_s = sh.call_owned(&mut rt, "bench_dec_cert", &[&cb_s])?;
    let vc_l = sh.call_owned(&mut rt, "bench_dec_cert", &[&cb_l])?;
    check_linear(
        &sh,
        &mut rt,
        &format!("verify_cert_validate_{small_n}_to_{}", small_n * 8),
        "probe_cert_validate",
        small_n,
        [&[&vc_s][..], &[&vc_l][..]],
    )?;
    release_all(
        &mut rt,
        vec![lb_s, lb_l, lw_s, lw_l, cb_s, cb_l, vc_s, vc_l],
    )
}

#[test]
fn scaling_verify_bilinear_sparse_linear_must_allocate() -> BenchRes {
    let small_n = if cfg!(debug_assertions) { 16 } else { 32 };
    let sh = Oracle::compile_staged(
        "scaling_bilinear",
        LINEAR_GLUE,
        &["bench_dec_bi", "probe_bilinear"],
    )?;
    let mut rt = RtContext::default();
    let bb_s = alloc_bytes(&mut rt, &build_bilinear_diag_wire(small_n))?;
    let bb_l = alloc_bytes(&mut rt, &build_bilinear_diag_wire(small_n * 8))?;
    let bc_s = sh.call_owned(&mut rt, "bench_dec_bi", &[&bb_s])?;
    let bc_l = sh.call_owned(&mut rt, "bench_dec_bi", &[&bb_l])?;
    check_linear(
        &sh,
        &mut rt,
        &format!("verify_bilinear_sparse_{small_n}_to_{}", small_n * 8),
        "probe_bilinear",
        small_n,
        [&[&bc_s][..], &[&bc_l][..]],
    )?;
    release_all(&mut rt, vec![bb_s, bb_l, bc_s, bc_l])
}

#[test]
fn scaling_verify_fenwick_sublinear_and_constant_expect_zero() -> BenchRes {
    let small_n = if cfg!(debug_assertions) { 32 } else { 64 };
    let large_n = small_n * 8;
    let sh = Oracle::compile_staged(
        "scaling_fenwick",
        FENWICK_GLUE,
        &["bench_fenwick", "probe_fenwick_find"],
    )?;
    let q_tot = Oracle::compile_staged(
        "scaling_fenwick_tot",
        FENWICK_TOTAL_GLUE,
        &["probe_fenwick_total"],
    )?;
    let mut rt = RtContext::default();
    let fw_s = sh.call_owned(&mut rt, "bench_fenwick", &[&OwnedWord::int(small_n as i64)])?;
    let fw_l = sh.call_owned(&mut rt, "bench_fenwick", &[&OwnedWord::int(large_n as i64)])?;
    let tgt_s = OwnedWord::int((small_n - 1) as i64);
    let tgt_l = OwnedWord::int((large_n - 1) as i64);
    let rep_log = measure(
        &sh,
        &mut rt,
        &format!("verify_fenwick_find_{small_n}_to_{large_n}"),
        "probe_fenwick_find",
        small_n,
        [&[&fw_s, &tgt_s][..], &[&fw_l, &tgt_l][..]],
    )?;
    rep_log.assert_work(WorkExpectation::Sublinear { max_ratio: 2.0 })?;
    if let Some(b) = rep_log.bytes_ratio {
        assert!(b <= 2.0, "verify_fenwick_find bytes {b:.2}x > 2.0x");
    }

    let tot_args = [&[&fw_s][..], &[&fw_l][..]];
    for a in tot_args {
        let out = q_tot.call_owned(&mut rt, "probe_fenwick_total", a)?;
        let v = out.as_ref(&rt.heap)?.as_int();
        rt.heap.release(out).map_err(|e| format!("{e:?}"))?;
        assert!(v.is_some_and(|x| x > 0), "fenwick_total returned {v:?}");
    }
    let rep_c = measure(
        &q_tot,
        &mut rt,
        &format!("verify_fenwick_total_{small_n}_to_{large_n}"),
        "probe_fenwick_total",
        small_n,
        tot_args,
    )?;
    rep_c.assert_work(WorkExpectation::Sublinear { max_ratio: 1.5 })?;
    rep_c.assert_bytes(BytesExpectation::ExpectZero)?;
    release_all(&mut rt, vec![fw_s, fw_l])
}

#[test]
fn scaling_verify_negative_controls() -> BenchRes {
    let quad = check_scaling(
        "r8_verify_neg_quad",
        64,
        3,
        |n| n,
        |&n| {
            let mut acc = 0u64;
            for i in 0..n {
                for j in 0..n {
                    acc = acc.wrapping_add((i * 31 + j) as u64);
                }
            }
            black_box(acc)
        },
    );
    assert!(matches!(quad, Err(BenchError::WorkLimitExceeded { .. })));

    let rep_alloc = check_scaling_fresh(
        "r8_verify_neg_alloc",
        32,
        3,
        |n| n,
        |n| {
            let buf: Vec<u64> = (0..n).map(|i| i as u64).collect();
            black_box(buf.len())
        },
    )?;
    assert!(matches!(
        rep_alloc.assert_bytes(BytesExpectation::ExpectZero),
        Err(BenchError::UnexpectedAllocation { .. })
    ));

    let rep_lin = check_scaling(
        "r8_verify_neg_sublin",
        256,
        3,
        |n| (0..n).map(|i| (i as i64) * 10).collect::<Vec<_>>(),
        |v| {
            let mut sum = 0_i64;
            for &x in v {
                sum = sum.wrapping_add(x);
            }
            black_box(sum)
        },
    )?;
    assert!(matches!(
        rep_lin.assert_work(WorkExpectation::Sublinear { max_ratio: 2.0 }),
        Err(BenchError::SublinearLimitExceeded { .. })
    ));
    Ok(())
}
