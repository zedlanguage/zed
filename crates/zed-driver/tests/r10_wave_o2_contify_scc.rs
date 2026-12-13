//! Wave O2-A integration, 4-way differential parity, ZIR structural audit,
//! tampered-certificate fail-closed, and negative-control suite for Mutual
//! Tail-Call SCC Contification (`contify_scc`).

#![forbid(unsafe_code)]

#[expect(dead_code, reason = "shared test helper module")]
#[path = "r8_selfhost_port_opt/helpers.rs"]
mod opt_helpers;

use std::error::Error;
use zed_driver::{
    CompileConfig, MAX_STANDALONE_AOT_BYTES, MiddleEndLevel, OracleConfig, RunConfig, SyntaxMode,
    compile_source_with_mode, run_jit, verify_differential_with_mode,
};
use zed_opt::{ContifySccConfig, contify_scc_module};
use zed_verify::{Grade, verify_contify_scc_cert};
use zed_zir::{ApplyTarget, FuncId, NodeKind, ZirModule};

type TestRes = Result<(), Box<dyn Error>>;

/// N-body shaped 3-phase deterministic-chain cycle with 16 `f64` params + step counter.
const NBODY_CHAIN_SRC: &str = r#"
local step_p1(
    n: int,
    x0: f64, y0: f64, vx0: f64, vy0: f64,
    x1: f64, y1: f64, vx1: f64, vy1: f64,
    x2: f64, y2: f64, vx2: f64, vy2: f64,
    m0: f64, m1: f64, m2: f64, dt: f64,
) -> f64 =
    if n <= 0 {
        x0 + y0 + x1 + y1 + x2 + y2 + vx0 + vy0 + vx1 + vy1 + vx2 + vy2
    } else {
        step_p2(n, x0, y0, vx0, vy0, x1, y1, vx1, vy1, x2, y2, vx2, vy2, m0, m1, m2, dt)
    };

local step_p2(
    n: int,
    x0: f64, y0: f64, vx0: f64, vy0: f64,
    x1: f64, y1: f64, vx1: f64, vy1: f64,
    x2: f64, y2: f64, vx2: f64, vy2: f64,
    m0: f64, m1: f64, m2: f64, dt: f64,
) -> f64 = {
    dx01 = x0 - x1;
    dy01 = y0 - y1;
    inv01 = dt / (dx01 * dx01 + dy01 * dy01 + 1.0);
    dx02 = x0 - x2;
    dy02 = y0 - y2;
    inv02 = dt / (dx02 * dx02 + dy02 * dy02 + 1.0);
    nvx0 = vx0 - dx01 * m1 * inv01 - dx02 * m2 * inv02;
    nvy0 = vy0 - dy01 * m1 * inv01 - dy02 * m2 * inv02;
    nvx1 = vx1 + dx01 * m0 * inv01;
    nvy1 = vy1 + dy01 * m0 * inv01;
    nvx2 = vx2 + dx02 * m0 * inv02;
    nvy2 = vy2 + dy02 * m0 * inv02;
    step_p3(n, x0, y0, nvx0, nvy0, x1, y1, nvx1, nvy1, x2, y2, nvx2, nvy2, m0, m1, m2, dt)
};

local step_p3(
    n: int,
    x0: f64, y0: f64, vx0: f64, vy0: f64,
    x1: f64, y1: f64, vx1: f64, vy1: f64,
    x2: f64, y2: f64, vx2: f64, vy2: f64,
    m0: f64, m1: f64, m2: f64, dt: f64,
) -> f64 =
    step_p1(
        n - 1,
        x0 + dt * vx0, y0 + dt * vy0, vx0, vy0,
        x1 + dt * vx1, y1 + dt * vy1, vx1, vy1,
        x2 + dt * vx2, y2 + dt * vy2, vx2, vy2,
        m0, m1, m2, dt,
    );

main() -> int = {
    res = step_p1(
        200,
        1.0, 0.5, 0.01, -0.02,
        -1.0, 0.25, -0.01, 0.03,
        0.2, -1.5, 0.02, 0.01,
        1.5, 0.8, 0.6, 0.01,
    );
    int(res * 1000000.0) else #notFinite -> -1
};
"#;

/// Word-freq-hash shaped 2-state branching mutual-SCC (`scan_bytes <-> probe_slot`).
const WORD_FREQ_SCC_SRC: &str = r#"
local scan_bytes(pos: int, n: int, h: int, words: int, acc: int, table: [int]) -> int =
    if pos >= n {
        acc + words * 131
    } else {
        b = (pos * 37 + 17) mod 32;
        if b < 4 {
            if h == 0 {
                scan_bytes(pos + 1, n, 0, words, acc, table)
            } else {
                probe_slot(pos + 1, n, h mod 16, h, words + 1, acc, table)
            }
        } else {
            nh = (h * 31 + b) mod 1000003;
            scan_bytes(pos + 1, n, nh, words, acc, table)
        }
    };

local probe_slot(pos: int, n: int, slot: int, h: int, words: int, acc: int, table: [int]) -> int = {
    cur = table[slot] else #outOfBounds -> 0;
    if cur == 0 || cur == h {
        nt = table.set(slot, h) else #outOfBounds -> table;
        scan_bytes(pos, n, 0, words, acc + slot + cur mod 17, nt)
    } else {
        probe_slot(pos, n, (slot + 1) mod 16, h, words, acc + 1, table)
    }
};

run_word_freq(n: int) -> int = {
    tbl = [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0];
    scan_bytes(0, n, 0, 0, 0, tbl)
};

main() -> int = run_word_freq(300);
"#;

/// Dijkstra-shaped 4-state branching mutual-SCC with heterogeneous parameter lists.
const DIJK_4STATE_SRC: &str = r#"
local dijk_pop(step: int, limit: int, acc: int) -> int =
    if step >= limit {
        acc
    } else {
        sift_down(step, limit, (step * 7 + 3) mod 11, acc + 1)
    };

local sift_down(step: int, limit: int, idx: int, acc: int) -> int =
    if idx <= 0 {
        settle(step, limit, acc + step)
    } else {
        sift_down(step, limit, idx - 2, acc + idx)
    };

local settle(step: int, limit: int, acc: int) -> int =
    if step mod 3 == 0 {
        relax(step, limit, 3, acc + 5)
    } else {
        dijk_pop(step + 1, limit, acc + 2)
    };

local relax(step: int, limit: int, rem: int, acc: int) -> int =
    if rem <= 0 {
        dijk_pop(step + 1, limit, acc)
    } else {
        relax(step, limit, rem - 1, acc + rem * 3)
    };

run_dijk(limit: int) -> int = dijk_pop(0, limit, 0);

main() -> int = run_dijk(120);
"#;

const CRYPTOSAFE_NEG_SRC: &str = r#"
@cryptosafe
local cs_a(n: int, acc: int) -> int = if n <= 0 { acc } else { cs_b(n - 1, acc + n) };

@cryptosafe
local cs_b(n: int, acc: int) -> int = if n <= 0 { acc } else { cs_a(n - 1, acc + 1) };

main() -> int = cs_a(20, 0);
"#;

const FUEL_NEG_SRC: &str = r#"
@fuel(200)
local fl_a(n: int, acc: int) -> int | #fuelExhausted = if n <= 0 { acc } else { fl_b(n - 1, acc + n) };

@fuel(200)
local fl_b(n: int, acc: int) -> int | #fuelExhausted = if n <= 0 { acc } else { fl_a(n - 1, acc + 1) };

main() -> int | #fuelExhausted = fl_a(20, 0);
"#;

const ESCAPING_CLOSURE_NEG_SRC: &str = r#"
local ping(n: int, acc: int) -> int = if n <= 0 { acc } else { pong(n - 1, acc + n) };

local pong(n: int, acc: int) -> int = if n <= 0 { acc } else { ping(n - 1, acc + 1) };

make_esc() -> (int) -> int = (x: int) -> ping(x, 0);

main() -> int = {
    f = make_esc();
    f(15)
};
"#;

const NON_TAIL_NEG_SRC: &str = r#"
local nt_a(n: int) -> int = if n <= 0 { 0 } else { 1 + nt_b(n - 1) };

local nt_b(n: int) -> int = if n <= 0 { 0 } else { 2 + nt_a(n - 1) };

main() -> int = nt_a(12);
"#;

fn count_thetas_and_intra_applies(
    module: &ZirModule,
    root_func: FuncId,
    scc_members: &[FuncId],
) -> (usize, usize) {
    let mut thetas = 0usize;
    let mut intra = 0usize;
    let Some(fdef) = module.funcs.get(root_func) else {
        return (0, 0);
    };
    let mut stack = vec![fdef.body];
    while let Some(rid) = stack.pop() {
        let Some(reg) = module.regions.get(rid) else {
            continue;
        };
        for &nid in &reg.nodes {
            let Some(node) = module.nodes.get(nid) else {
                continue;
            };
            match node.kind {
                NodeKind::Theta { body } => {
                    thetas += 1;
                    stack.push(body);
                }
                NodeKind::Gamma { branches } => {
                    for &br in module.gamma_branches(branches).unwrap_or(&[]) {
                        stack.push(br);
                    }
                }
                NodeKind::Apply {
                    target: ApplyTarget::Direct(c),
                } if scc_members.contains(&c) => {
                    intra += 1;
                }
                _ => {}
            }
        }
    }
    (thetas, intra)
}

fn assert_4way_and_aot(name: &str, src: &str) -> TestRes {
    let diff = verify_differential_with_mode(
        &format!("{name}.zed"),
        src,
        &OracleConfig::default(),
        SyntaxMode::DotAssign,
    )?;
    assert_eq!(
        diff.kernel_canonical, diff.jit_pre_pe_canonical,
        "{name}: kernel != Pre-PE JIT"
    );
    assert_eq!(
        diff.kernel_canonical, diff.jit_post_pe_canonical,
        "{name}: kernel != Post-PE JIT"
    );
    assert_eq!(
        diff.kernel_canonical, diff.aot_canonical,
        "{name}: kernel != AOT ELF"
    );
    assert!(
        diff.aot_size_bytes <= MAX_STANDALONE_AOT_BYTES,
        "{name}: AOT ELF {} B exceeds budget {} B",
        diff.aot_size_bytes,
        MAX_STANDALONE_AOT_BYTES
    );

    let unit = compile_source_with_mode(
        &format!("{name}_jit.zed"),
        src,
        CompileConfig::at(MiddleEndLevel::Release),
        SyntaxMode::DotAssign,
    )?;
    let run_out = run_jit(&unit, &RunConfig::default(), None)?;
    assert_eq!(
        run_out.live_objects, 0,
        "{name}: leaked {} live objects after JIT run",
        run_out.live_objects
    );
    Ok(())
}

#[test]
fn deterministic_chain_nbody_3phase_16f64_fuses_and_passes_4way() -> TestRes {
    let unit = compile_source_with_mode(
        "nbody_chain.zed",
        NBODY_CHAIN_SRC,
        CompileConfig::at(MiddleEndLevel::Release),
        SyntaxMode::DotAssign,
    )?;
    assert!(!unit.has_errors(), "compile errors: {:?}", unit.diagnostics);
    let rep = unit
        .middle_end
        .as_ref()
        .ok_or("missing middle_end report")?;
    assert_eq!(rep.contify_sccs_fused, 1, "expected 1 fused chain SCC");
    assert_eq!(rep.contify_scc_funcs_fused, 3, "expected 3 fused funcs");

    let zir = &unit
        .staged
        .residual
        .as_ref()
        .ok_or("no residual")?
        .residual_module;
    let scc_ids: Vec<FuncId> = zir
        .funcs
        .iter_enumerated()
        .filter(|(_, f)| {
            let n = unit.interner.resolve(f.name);
            matches!(n, Some("step_p1" | "step_p2" | "step_p3"))
        })
        .map(|(fid, _)| fid)
        .collect();
    let step_p1 = zir
        .funcs
        .iter_enumerated()
        .find(|(_, f)| unit.interner.resolve(f.name) == Some("step_p1"))
        .map(|(fid, _)| fid)
        .ok_or("step_p1 not found")?;
    let (thetas, intra) = count_thetas_and_intra_applies(zir, step_p1, &scc_ids);
    assert_eq!(thetas, 1, "step_p1 must have exactly 1 fused Theta");
    assert_eq!(intra, 0, "step_p1 must have 0 intra-SCC Apply nodes");

    assert_4way_and_aot("nbody_chain", NBODY_CHAIN_SRC)
}

#[test]
fn general_2state_word_freq_scc_fuses_and_passes_4way() -> TestRes {
    let unit = compile_source_with_mode(
        "word_freq_scc.zed",
        WORD_FREQ_SCC_SRC,
        CompileConfig::at(MiddleEndLevel::Release),
        SyntaxMode::DotAssign,
    )?;
    assert!(!unit.has_errors(), "compile errors: {:?}", unit.diagnostics);
    let rep = unit
        .middle_end
        .as_ref()
        .ok_or("missing middle_end report")?;
    assert_eq!(rep.contify_sccs_fused, 1, "expected 1 fused 2-state SCC");
    assert_eq!(rep.contify_scc_funcs_fused, 2, "expected 2 fused funcs");

    let zir = &unit
        .staged
        .residual
        .as_ref()
        .ok_or("no residual")?
        .residual_module;
    let scc_ids: Vec<FuncId> = zir
        .funcs
        .iter_enumerated()
        .filter(|(_, f)| {
            let n = unit.interner.resolve(f.name);
            matches!(n, Some("scan_bytes" | "probe_slot"))
        })
        .map(|(fid, _)| fid)
        .collect();
    // The dedicated fused helper is the last function with a Theta and 0 intra-SCC Applies.
    let fused_fid = zir
        .funcs
        .iter_enumerated()
        .rev()
        .find(|&(fid, _)| count_thetas_and_intra_applies(zir, fid, &scc_ids).0 >= 1)
        .map(|(fid, _)| fid)
        .ok_or("fused Theta helper not found")?;
    let (thetas, intra) = count_thetas_and_intra_applies(zir, fused_fid, &scc_ids);
    assert_eq!(thetas, 1, "fused helper must have exactly 1 Theta");
    assert_eq!(intra, 0, "fused helper must have 0 intra-SCC Apply nodes");

    assert_4way_and_aot("word_freq_scc", WORD_FREQ_SCC_SRC)
}

#[test]
fn general_4state_dijkstra_scc_fuses_and_passes_4way() -> TestRes {
    let unit = compile_source_with_mode(
        "dijk_4state.zed",
        DIJK_4STATE_SRC,
        CompileConfig::at(MiddleEndLevel::Release),
        SyntaxMode::DotAssign,
    )?;
    assert!(!unit.has_errors(), "compile errors: {:?}", unit.diagnostics);
    let rep = unit
        .middle_end
        .as_ref()
        .ok_or("missing middle_end report")?;
    assert_eq!(rep.contify_sccs_fused, 1, "expected 1 fused 4-state SCC");
    assert_eq!(rep.contify_scc_funcs_fused, 4, "expected 4 fused funcs");

    let zir = &unit
        .staged
        .residual
        .as_ref()
        .ok_or("no residual")?
        .residual_module;
    let scc_ids: Vec<FuncId> = zir
        .funcs
        .iter_enumerated()
        .filter(|(_, f)| {
            matches!(
                unit.interner.resolve(f.name),
                Some("dijk_pop" | "sift_down" | "settle" | "relax")
            )
        })
        .map(|(fid, _)| fid)
        .collect();
    let fused_fid = zir
        .funcs
        .iter_enumerated()
        .rev()
        .find(|&(fid, _)| count_thetas_and_intra_applies(zir, fid, &scc_ids).0 >= 1)
        .map(|(fid, _)| fid)
        .ok_or("fused 4-state Theta helper not found")?;
    let (thetas, intra) = count_thetas_and_intra_applies(zir, fused_fid, &scc_ids);
    assert_eq!(thetas, 1, "4-state fused helper must have 1 Theta");
    assert_eq!(
        intra, 0,
        "4-state fused helper must have 0 intra-SCC Apply nodes"
    );

    assert_4way_and_aot("dijk_4state", DIJK_4STATE_SRC)
}

#[test]
fn tampered_contify_scc_cert_fails_closed() -> TestRes {
    let unopt = compile_source_with_mode(
        "nbody_unopt.zed",
        NBODY_CHAIN_SRC,
        CompileConfig::at(MiddleEndLevel::Off),
        SyntaxMode::DotAssign,
    )?;
    let mut before = unopt
        .staged
        .residual
        .as_ref()
        .ok_or("no residual")?
        .residual_module
        .clone();
    before.ddg_ranks.clear();
    let before = &before;
    let res = contify_scc_module(before, &unopt.interner, &ContifySccConfig::release())?;
    assert_eq!(res.stats.sccs_contified, 1);

    let audit = verify_contify_scc_cert(before, &res.module, &res.cert, &unopt.interner)?;
    assert_eq!(audit.grade, Grade::Proved);

    // Tamper cert_digest -> must fail closed.
    let mut bad1 = res.cert.clone();
    let mut raw = *bad1.cert_digest.as_bytes();
    raw[0] ^= 0xff;
    bad1.cert_digest = zed_hash::Digest::from_bytes(raw);
    assert!(verify_contify_scc_cert(before, &res.module, &bad1, &unopt.interner).is_err());

    // Tamper groups (empty groups on changed module) -> must fail closed.
    let mut bad2 = res.cert.clone();
    bad2.groups.clear();
    bad2.cert_digest = zed_verify::compute_contify_scc_cert_digest(
        bad2.before_digest,
        bad2.after_digest,
        &bad2.groups,
    );
    assert!(verify_contify_scc_cert(before, &res.module, &bad2, &unopt.interner).is_err());
    Ok(())
}

#[test]
fn negative_controls_do_not_contify() -> TestRes {
    for (name, src, level) in [
        ("cryptosafe", CRYPTOSAFE_NEG_SRC, MiddleEndLevel::Release),
        ("fuel", FUEL_NEG_SRC, MiddleEndLevel::Release),
        (
            "escaping_closure",
            ESCAPING_CLOSURE_NEG_SRC,
            MiddleEndLevel::Release,
        ),
        ("non_tail", NON_TAIL_NEG_SRC, MiddleEndLevel::Release),
        ("debug_mode", NBODY_CHAIN_SRC, MiddleEndLevel::Debug),
    ] {
        let unit = compile_source_with_mode(
            &format!("{name}.zed"),
            src,
            CompileConfig::at(level),
            SyntaxMode::DotAssign,
        )?;
        assert!(!unit.has_errors(), "compile errors: {:?}", unit.diagnostics);
        let rep = unit
            .middle_end
            .as_ref()
            .ok_or("missing middle_end report")?;
        assert_eq!(
            rep.contify_sccs_fused, 0,
            "negative control '{name}' must NOT be contified"
        );
    }
    Ok(())
}

#[test]
fn selfhost_contify_scc_and_check_runtime_parity() -> TestRes {
    let glue = r#"
import opt.contify_scc.{default_max_scc_nodes};
import verify.contify_scc_check.{contify_scc_kind_tag_byte};
main() -> int = default_max_scc_nodes() + contify_scc_kind_tag_byte(#deterministicChain);
"#;
    assert_eq!(
        opt_helpers::run_staged_jit("contify_selfhost", glue)?,
        "2049"
    );
    Ok(())
}
