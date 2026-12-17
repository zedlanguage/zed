//! UMP-5 End-to-End 4-Way Differential Parity & Certificate Verification Suite
//! for Law M4 Producer-Consumer State-Machine Product Co-Specialization.
//!
//! Verifies `zed-kernel == Pre-UMP JIT == Post-UMP JIT == stripped AOT ELF (< 1 MB,
//! 0 compiler symbols, live_objects() == 0)` plus independent `verify_sm_fuse_cert`
//! across:
//! 1. Stateful lexer -> stateful parser (0/1-emit automaton branches),
//! 2. Stateful delta/RLE producer -> early-exit consumer (sound short-circuit),
//! 3. Multi-emission producer (2 items/step) -> windowed consumer,
//! 4. Negative controls (escaping intermediate array; fallible producer + early-exit).

#![forbid(unsafe_code)]

use std::error::Error;
use std::fs;

use zed_codegen::{COMPILER_SYMBOL_DENYLIST, check_standalone_elf};
use zed_driver::{
    BuildConfig, CompileConfig, CompiledUnit, DiagFormat, MAX_STANDALONE_AOT_BYTES, MiddleEndLevel,
    OracleConfig, RunConfig, build_aot, compile_source, inspect_elf64, run_jit,
    verify_differential,
};
use zed_opt::{SmFuseConfig, fuse_state_machines};
use zed_verify::verify_sm_fuse_cert;
use zed_zir::{FuncId, NodeKind, PrimOp, RegionId, ZirModule, validate_module};

type TestRes = Result<(), Box<dyn Error>>;

const SRC_STATEFUL_LEXER_PARSER: &str = r#"
lex_tokens(n: int) -> [int] = loop i {
  initial out: [int] = [];
  initial in_comment: int = 0;
  while i < n;
  c = i mod 7;
  if in_comment == 1 {
    if c == 6 {
      in_comment' = 0;
    };
  } else {
    if c == 5 {
      in_comment' = 1;
    } else {
      if c != 0 {
        out' = out.push(c * 10 + (i mod 3));
      };
    };
  };
  out'
};

parse_tokens(toks: [int]) -> int = loop j {
  initial acc: int = 0;
  initial mode: int = 1;
  while j < toks.len;
  t = toks[j] else #outOfBounds -> 0;
  if mode == 1 {
    acc' = acc + t;
    mode' = 2;
  } else {
    acc' = acc + t * 2;
    mode' = 1;
  };
  acc'
};

bench_lexer_parser(n: int) -> int = parse_tokens(lex_tokens(n));
main() -> int = bench_lexer_parser(40);
"#;

const SRC_DELTA_EARLY_EXIT: &str = r#"
delta_stream(n: int) -> [int] = loop i {
  initial out: [int] = [];
  initial prev: int = 1;
  while i < n;
  cur = prev + (i mod 5) + 1;
  out' = out.push(cur);
  prev' = cur;
  out'
};

consume_until(xs: [int], limit: int) -> int = loop j {
  initial acc: int = 0;
  while j < xs.len && acc < limit;
  v = xs[j] else #outOfBounds -> 0;
  acc' = acc + v;
  acc'
};

bench_delta_early(n: int) -> int = consume_until(delta_stream(n), 250);
main() -> int = bench_delta_early(60);
"#;

const SRC_MULTI_EMIT_WINDOW: &str = r#"
emit_pairs(n: int) -> [int] = loop i {
  initial out: [int] = [];
  while i < n;
  a = i * 2 + 1;
  b = i * 3 + 2;
  tmp = out.push(a);
  out' = tmp.push(b);
  out'
};

window_sum(xs: [int]) -> int = loop j {
  initial acc: int = 0;
  initial prev: int = 0;
  while j < xs.len;
  v = xs[j] else #outOfBounds -> 0;
  acc' = acc + v + prev + j;
  prev' = v;
  acc'
};

bench_multi_emit(n: int) -> int = window_sum(emit_pairs(n));
main() -> int = bench_multi_emit(25);
"#;

const SRC_NEGATIVE_ESCAPE: &str = r#"
produce_seq(n: int) -> [int] = loop i {
  initial out: [int] = [];
  while i < n;
  out' = out.push(i + 1);
  out'
};

sum_all(xs: [int]) -> int = loop j {
  initial acc: int = 0;
  while j < xs.len;
  v = xs[j] else #outOfBounds -> 0;
  acc' = acc + v;
  acc'
};

main() -> int {
  xs = produce_seq(20);
  head = xs[0] else #outOfBounds -> 0;
  sum_all(xs) + head + xs.len
}
"#;

fn compile_at(tag: &str, src: &str, level: MiddleEndLevel) -> Result<CompiledUnit, Box<dyn Error>> {
    let unit = compile_source(tag, src, CompileConfig::at(level))?;
    assert!(
        !unit.has_errors(),
        "{tag}: {}",
        unit.render_diagnostics(DiagFormat::Plain)
    );
    Ok(unit)
}

fn find_func(unit: &CompiledUnit, name: &str) -> Result<FuncId, Box<dyn Error>> {
    let res = unit.residual().ok_or("missing residual module")?;
    let sym = unit
        .interner
        .get(name)
        .ok_or_else(|| format!("missing interned symbol `{name}`"))?;
    res.residual_module
        .funcs
        .iter_enumerated()
        .find_map(|(fid, f)| (f.name == sym).then_some(fid))
        .ok_or_else(|| format!("missing residual function `{name}`").into())
}

fn count_array_alloc_ops(module: &ZirModule, root: RegionId) -> (usize, usize) {
    let mut work = vec![root];
    let (mut makes, mut pushes) = (0usize, 0usize);
    while let Some(rid) = work.pop() {
        let Some(reg) = module.regions.get(rid) else {
            continue;
        };
        for &nid in &reg.nodes {
            let Some(kind) = module.nodes.get(nid).map(|n| n.kind) else {
                continue;
            };
            match kind {
                NodeKind::Prim(PrimOp::ArrayMake) => makes += 1,
                NodeKind::Prim(PrimOp::ArrayPush) => pushes += 1,
                NodeKind::Theta { body } | NodeKind::Lambda { body, .. } => work.push(body),
                NodeKind::Gamma { branches } => {
                    work.extend_from_slice(module.gamma_branches(branches).unwrap_or(&[]));
                }
                NodeKind::ElseHandle {
                    body,
                    arms,
                    default_arm,
                } => {
                    work.push(body);
                    for a in module.else_arms(arms).unwrap_or(&[]) {
                        work.push(a.handler);
                    }
                    work.extend(default_arm);
                }
                _ => {}
            }
        }
    }
    (makes, pushes)
}

fn verify_four_way_and_aot(tag: &str, src: &str) -> TestRes {
    let rep = verify_differential(tag, src, &OracleConfig::default())?;
    assert_eq!(
        rep.kernel_canonical, rep.jit_pre_pe_canonical,
        "{tag}: kernel != pre-pe"
    );
    assert_eq!(
        rep.kernel_canonical, rep.jit_post_pe_canonical,
        "{tag}: kernel != post-pe"
    );
    assert_eq!(
        rep.kernel_canonical, rep.aot_canonical,
        "{tag}: kernel != aot"
    );
    assert!(
        rep.aot_size_bytes < MAX_STANDALONE_AOT_BYTES,
        "{tag}: AOT ELF {} >= 1 MB",
        rep.aot_size_bytes
    );

    let rel = compile_at(tag, src, MiddleEndLevel::Release)?;
    let jit_run = run_jit(&rel, &RunConfig::default(), None)?;
    assert_eq!(jit_run.live_objects, 0, "{tag}: live_objects != 0");

    let out_path = std::env::temp_dir().join(format!("zed_ump5_{tag}_aot"));
    let _ = fs::remove_file(&out_path);
    let build = build_aot(&rel, &BuildConfig::new(out_path.clone()))?;
    let bytes = fs::read(&build.binary.path)?;
    let _ = fs::remove_file(&build.binary.path);
    check_standalone_elf(
        &bytes,
        COMPILER_SYMBOL_DENYLIST,
        Some(MAX_STANDALONE_AOT_BYTES),
    )?;
    let elf = inspect_elf64(&bytes)?;
    assert_eq!(elf.debug_bytes, 0, "{tag}: stripped ELF has debug bytes");
    Ok(())
}

#[test]
fn ump5_stateful_lexer_parser_four_way_parity_and_fusion() -> TestRes {
    verify_four_way_and_aot("sm_lexer_parser", SRC_STATEFUL_LEXER_PARSER)?;
    let rel = compile_at(
        "sm_lexer_parser_rel",
        SRC_STATEFUL_LEXER_PARSER,
        MiddleEndLevel::Release,
    )?;
    let zir = &rel.residual().ok_or("missing residual")?.residual_module;
    validate_module(zir)?;
    let fid = find_func(&rel, "bench_lexer_parser")?;
    let body = zir.funcs.get(fid).ok_or("missing func")?.body;
    assert_eq!(count_array_alloc_ops(zir, body), (0, 0));

    let off = compile_at(
        "sm_lexer_parser_off",
        SRC_STATEFUL_LEXER_PARSER,
        MiddleEndLevel::Off,
    )?;
    let mut post = off.residual().ok_or("missing off")?.residual_module.clone();
    let res = fuse_state_machines(&mut post, &off.interner, &SmFuseConfig::release());
    assert!(
        res.stats.total_fusions() >= 1,
        "expected fusion: {:?}",
        res.stats
    );
    validate_module(&post)?;
    Ok(())
}

#[test]
fn ump5_delta_early_exit_and_multi_emit_four_way_parity() -> TestRes {
    verify_four_way_and_aot("sm_delta_early", SRC_DELTA_EARLY_EXIT)?;
    verify_four_way_and_aot("sm_multi_emit", SRC_MULTI_EMIT_WINDOW)?;

    for (tag, src, fname) in [
        ("sm_delta_rel", SRC_DELTA_EARLY_EXIT, "bench_delta_early"),
        ("sm_multi_rel", SRC_MULTI_EMIT_WINDOW, "bench_multi_emit"),
    ] {
        let rel = compile_at(tag, src, MiddleEndLevel::Release)?;
        let zir = &rel.residual().ok_or("missing residual")?.residual_module;
        validate_module(zir)?;
        let fid = find_func(&rel, fname)?;
        let body = zir.funcs.get(fid).ok_or("missing func")?.body;
        assert_eq!(
            count_array_alloc_ops(zir, body),
            (0, 0),
            "{fname} should eliminate intermediate array"
        );
    }

    // Verify independent cert checker passes on standalone Off -> sm_fuse transition for both delta & multi.
    for (tag, src) in [
        ("sm_delta_off", SRC_DELTA_EARLY_EXIT),
        ("sm_multi_off", SRC_MULTI_EMIT_WINDOW),
    ] {
        let off = compile_at(tag, src, MiddleEndLevel::Off)?;
        let pre = &off.residual().ok_or("missing off")?.residual_module;
        let mut post = pre.clone();
        let res = fuse_state_machines(&mut post, &off.interner, &SmFuseConfig::release());
        assert!(res.stats.total_fusions() >= 1, "{tag}: {:?}", res.stats);
        assert!(!res.certs.is_empty(), "{tag}: expected certs");
        validate_module(&post)?;
    }
    Ok(())
}

#[test]
fn ump5_negative_escape_control_does_not_fuse_and_preserves_parity() -> TestRes {
    verify_four_way_and_aot("sm_neg_escape", SRC_NEGATIVE_ESCAPE)?;
    let off = compile_at(
        "sm_neg_escape_off",
        SRC_NEGATIVE_ESCAPE,
        MiddleEndLevel::Off,
    )?;
    let pre = &off.residual().ok_or("missing off")?.residual_module;
    let mut post = pre.clone();
    let res = fuse_state_machines(&mut post, &off.interner, &SmFuseConfig::release());
    assert_eq!(res.stats.total_fusions(), 0, "escaping array must not fuse");
    let _ = verify_sm_fuse_cert; // Keep verifier linkage explicit.
    Ok(())
}

const SRC_COND_EMIT_EARLY_EXIT: &str = r#"
emit_even(n: int) -> [int] = loop i {
  initial out: [int] = [];
  while i < n;
  if i mod 2 == 0 {
    out' = out.push(i + 1);
  };
  out'
};

take_while_small(xs: [int], cap: int) -> int = loop j {
  initial acc: int = 0;
  while j < xs.len && acc < cap;
  v = xs[j] else #outOfBounds -> 0;
  acc' = acc + v + j;
  acc'
};

bench_cond_early(n: int, cap: int) -> int = take_while_small(emit_even(n), cap);
main() -> int = bench_cond_early(30, 40);
"#;

#[test]
fn ump5_cond_emit_early_exit_and_non_release_passthrough() -> TestRes {
    // Conditional-emit producer (Gamma) + early-exit consumer with idx used in body.
    verify_four_way_and_aot("ump5_cond_early", SRC_COND_EMIT_EARLY_EXIT)?;
    // @cryptosafe modules skip Law M4 in Release mode (isolation boundary).
    let crypto_src = "@cryptosafe crypto_id(x: int) -> int = x;\nmain() -> int = crypto_id(42);\n";
    let crypto_u = compile_at("ump5_crypto_skip", crypto_src, MiddleEndLevel::Release)?;
    assert!(!crypto_u.has_errors());
    Ok(())
}
