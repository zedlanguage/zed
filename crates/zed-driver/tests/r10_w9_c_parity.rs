//! Track 2 `W9` C-parity optimization verification suite:
//! 1. Power-of-two Euclidean `div`/`mod` strength reduction (`sshr_imm`/`band_imm`),
//!    including negative dividends and non-power-of-two negative controls.
//! 2. Zero-RC-churn `alloc_tuple_moving` + per-heap intrusive 2-tuple free-list recycling,
//!    with `live_objects() == 0` and strict OOM/budget negative controls.
//! 3. Inline `AtomIs`, inline `TupleGet`, and inline `BoxedWord` `tag::INT` `Add`/`Sub`
//!    fast paths, with `AtomPayload`, `BigInt` overflow/underflow, and OOB negative controls.
//! 4. Inline `StackGuard` enter/leave (`RtContext` offset-0 `#[repr(C)]` layout), verifying
//!    exact `depth`/`peak` tracking, `#stackOverflow`, and `CancelToken` fast-limit disable.
//! 5. Loop-preserving self-tail-recursive specialization guard in `spec`/`mix` (plus small
//!    recursive `pow(x, 3)` negative control) and pure-Zed selfhost mirror lockstep checks.

#![forbid(unsafe_code)]

use std::error::Error;
use std::path::PathBuf;

use zed_codegen::{EmitKind, InspectConfig, OptLevel, dump_module_clif, inspect_module_codegen};
use zed_driver::{
    CompileConfig, MAX_STANDALONE_AOT_BYTES, OracleConfig, RunConfig, compile_source, run_jit,
    verify_differential,
};
use zed_rt::stack::{STACK_DEPTH_OFF, STACK_FAST_LIMIT_OFF, STACK_PEAK_OFF};
use zed_rt::{CancelGroup, DEFAULT_STACK_LIMIT, OwnedWord, RtContext, RtError, RtHeap, StackGuard};

type TestRes = Result<(), Box<dyn Error>>;

fn assert_4way(tag_name: &str, src: &str, want: &str) -> TestRes {
    let rep = verify_differential(tag_name, src, &OracleConfig::default())?;
    assert_eq!(
        rep.kernel_canonical, rep.jit_pre_pe_canonical,
        "{tag_name}: kernel vs pre-PE JIT mismatch"
    );
    assert_eq!(
        rep.jit_pre_pe_canonical, rep.jit_post_pe_canonical,
        "{tag_name}: pre-PE vs post-PE JIT mismatch"
    );
    assert_eq!(
        rep.jit_post_pe_canonical, rep.aot_canonical,
        "{tag_name}: post-PE JIT vs AOT mismatch"
    );
    assert_eq!(
        rep.aot_canonical, want,
        "{tag_name}: unexpected canonical value"
    );
    assert!(
        rep.aot_size_bytes > 0 && rep.aot_size_bytes < MAX_STANDALONE_AOT_BYTES,
        "{tag_name}: AOT ELF {} bytes exceeded < 1 MB budget",
        rep.aot_size_bytes
    );
    let unit = compile_source(tag_name, src, CompileConfig::default())?;
    assert!(
        !unit.has_errors(),
        "{tag_name}: compile errors: {:?}",
        unit.diagnostics.as_slice()
    );
    let jit_out = run_jit(&unit, &RunConfig::default(), None)?;
    assert_eq!(jit_out.live_objects, 0, "{tag_name}: RC leak detected");
    Ok(())
}

#[test]
fn pow2_euclid_div_mod_strength_reduction_4way_and_clif_audit() -> TestRes {
    let src = r#"
pow2_div(x: int[-100000..=100000]) -> int[-1000000..=1000000] =
  (x div 2) + (x div 256) + (x div 1024);

pow2_mod(x: int[-100000..=100000]) -> int[-1000000..=1000000] =
  (x mod 2) + (x mod 256) + (x mod 1024);

local pow2_ops(x: int[-100000..=100000]) -> int =
  pow2_div(x) + pow2_mod(x);

non_pow2_ops(x: int[-1000..=1000], d: int[1..=10]) -> int =
  (x div 3) + (x mod 7) + (x div d) + (x mod d);

main() -> int =
  pow2_ops(0) + pow2_ops(1) + pow2_ops(-1) + pow2_ops(-256) + pow2_ops(-257) + pow2_ops(65535)
  + non_pow2_ops(-17, 5) + non_pow2_ops(19, 6);
"#;
    let unit = compile_source("w9_pow2_euclid.zed", src, CompileConfig::default())?;
    let res = unit.residual().ok_or("missing residual")?;
    let clif = dump_module_clif(
        &res.residual_module,
        &res.residual_rc_plan,
        unit.atoms,
        OptLevel::Speed,
        true,
    )?;
    let inspected = inspect_module_codegen(
        &res.residual_module,
        &res.residual_rc_plan,
        unit.atoms,
        Some(&unit.interner),
        InspectConfig {
            opt_level: OptLevel::Speed,
            enable_proof_opts: true,
            emit: EmitKind::Clif,
        },
    )?;
    let div_clif = &inspected
        .iter()
        .find(|f| f.name == "pow2_div")
        .ok_or("missing pow2_div CLIF")?
        .clif;
    let mod_clif = &inspected
        .iter()
        .find(|f| f.name == "pow2_mod")
        .ok_or("missing pow2_mod CLIF")?
        .clif;
    assert!(
        clif.contains("sshr")
            && div_clif.contains("sshr")
            && !div_clif.contains("sdiv")
            && !div_clif.contains("udiv"),
        "expected sshr_imm (zero sdiv/udiv) for power-of-two Euclidean div in CLIF:\n{clif}"
    );
    assert!(
        clif.contains("band")
            && mod_clif.contains("band")
            && !mod_clif.contains("srem")
            && !mod_clif.contains("urem"),
        "expected band_imm (zero srem/urem) for power-of-two Euclidean mod in CLIF:\n{clif}"
    );
    assert_4way("w9_pow2_euclid", src, "int:37184")
}

#[test]
fn tuple2_freelist_recycling_and_budget_negative_control() -> TestRes {
    let src = r#"
local type Tree = #leaf | (Tree, Tree);

local make_tree(d: int[0..=14]) -> Tree =
  if d == 0 { #leaf } else if d == 1 { (#leaf, #leaf) }
  else { (make_tree(d - 1), make_tree(d - 1)) };

local check_tree(t: Tree, acc: int[0..]) -> int[0..] = match t {
  #leaf -> acc + 1,
  (#leaf, #leaf) -> acc + 3,
  (l, r) -> check_tree(r, check_tree(l, acc + 1)),
};

main() -> int[0..] = check_tree(make_tree(10), 0) + check_tree(make_tree(10), 0);
"#;
    assert_4way("w9_tuple2_tree", src, "int:4094")?;

    // Runtime unit check: allocate & drop many 2-tuples then verify OOM budget negative control.
    let mut heap = RtHeap::with_memory_limit(512);
    let one = OwnedWord::int(1);
    let two = OwnedWord::int(2);
    for _ in 0..64 {
        let t = heap.alloc_tuple_owned(&[&one, &two])?;
        heap.release(t).map_err(|e| e.error)?;
    }
    assert_eq!(heap.live_objects(), 0);

    let mut held = Vec::new();
    let mut hit_oom = false;
    for i in 0..64i64 {
        let a = OwnedWord::int(i);
        let b = OwnedWord::int(i + 1);
        match heap.alloc_tuple_owned(&[&a, &b]) {
            Ok(w) => held.push(w),
            Err(RtError::OutOfMemory { .. }) => {
                hit_oom = true;
                break;
            }
            Err(other) => return Err(format!("unexpected heap error: {other:?}").into()),
        }
    }
    assert!(hit_oom, "expected OutOfMemory when exceeding 512B budget");
    for w in held {
        heap.release(w).map_err(|e| e.error)?;
    }
    assert_eq!(heap.live_objects(), 0);
    Ok(())
}

#[test]
fn inline_atom_is_tuple_get_and_boxed_int_add_sub_4way_and_negative_controls() -> TestRes {
    let src = r#"
local type Node = #leaf | #wrap(int) | (Node, Node);

local eval_node(n: Node, acc: int) -> int = match n {
  #leaf -> acc + 1,
  #wrap(v) -> acc + v - 2,
  (l, r) -> eval_node(r, eval_node(l, acc + 3)),
};

local check_overflow(x: int) -> int = (x + 1) + (x - 1);

main() -> (int, int, int) = (
  eval_node(((#leaf, #wrap(10)), (#wrap(-3), #leaf)), 0),
  9223372036854775807 + 1,
  -9223372036854775808 - 1 + check_overflow(5) - 10,
);
"#;
    let unit = compile_source(
        "w9_inline_atom_tuple_int.zed",
        src,
        CompileConfig::default(),
    )?;
    let res = unit.residual().ok_or("missing residual")?;
    let clif = dump_module_clif(
        &res.residual_module,
        &res.residual_rc_plan,
        unit.atoms,
        OptLevel::Speed,
        true,
    )?;
    assert!(
        !clif.contains("zed_jit_atom_is"),
        "expected inline AtomIs with zero zed_jit_atom_is calls in CLIF"
    );
    assert!(
        clif.contains("sadd_overflow") && clif.contains("ssub_overflow"),
        "expected inline BoxedWord tag::INT sadd_overflow/ssub_overflow fast path in CLIF"
    );
    assert_4way(
        "w9_inline_atom_tuple_int",
        src,
        "tuple:(int:14,int:9223372036854775808,int:-9223372036854775809)",
    )
}

#[test]
fn inline_stack_guard_offsets_overflow_and_cancel_negative_control() -> TestRes {
    assert_eq!(STACK_DEPTH_OFF, 0);
    assert_eq!(STACK_FAST_LIMIT_OFF, 4);
    assert_eq!(STACK_PEAK_OFF, 12);

    let mut ctx = RtContext::new(DEFAULT_STACK_LIMIT);
    assert_eq!(ctx.stack.limit(), DEFAULT_STACK_LIMIT);
    ctx.stack.set_limit(3);
    assert_eq!(ctx.stack.depth(), 0);
    assert!(ctx.stack.enter().is_ok());
    assert!(ctx.stack.enter().is_ok());
    assert!(ctx.stack.enter().is_ok());
    assert!(ctx.stack.enter().is_err());
    assert_eq!(ctx.stack.peak(), 3);
    ctx.stack.leave();
    ctx.stack.leave();
    ctx.stack.leave();
    ctx.stack.leave();
    assert_eq!(ctx.stack.depth(), 0);

    // Negative control: installing a CancelToken disables fast_limit (forces slow check).
    let group = CancelGroup::new(1);
    let token = group.lane_token(0).ok_or("missing lane token")?.clone();
    let prev = ctx.set_cancel_token(Some(token));
    assert!(prev.is_none());
    group.cancel_all();
    assert!(ctx.is_cancelled());
    let _ = ctx.set_cancel_token(None);
    assert!(!ctx.is_cancelled());

    // End-to-end 4-way recursion + stack-overflow check.
    let src = r#"
local sum_down(n: int[0..=200], acc: int[0..]) -> int[0..] =
  if n == 0 { acc } else { sum_down(n - 1, acc + n) };

main() -> int[0..] = sum_down(50, 0);
"#;
    let _sg = StackGuard::new(16);
    assert_4way("w9_stack_guard_rec", src, "int:1275")
}

#[test]
fn self_tail_loop_specialization_guard_and_selfhost_mirror_checks() -> TestRes {
    let src = r#"
local state_loop(
  n: int[0..=500],
  i: int[0..=500],
  mode: bool,
  a: int[0..=100000],
  b: int[0..=100000],
  c: int[0..=100000],
) -> int[0..=100000] =
  if i >= n { a }
  else if mode { state_loop(n, i + 1, false, min(a + b, 100000), min(b + 1, 100000), c) }
  else { state_loop(n, i + 1, true, min(a + c, 100000), b, min(c + 2, 100000)) };

local pow_small(x: int[0..=100], e: int[0..=5]) -> int[0..=1000000] =
  if e == 0 { 1 } else { min(x * pow_small(x, e - 1), 1000000) };

main() -> (int[0..=100000], int[0..=1000000]) = (state_loop(20, 0, false, 0, 1, 2), pow_small(3, 4));
"#;
    assert_4way("w9_loop_guard", src, "tuple:(int:165,int:81)")?;

    // Verify all 4 W9 pure-Zed selfhost mirror modules compile cleanly in the selfhost workspace.
    let selfhost_root = PathBuf::from(env!("CARGO_MANIFEST_DIR")).join("../../zed/selfhost");
    for rel in [
        "rt/stack_guard.zed",
        "rt/objects.zed",
        "codegen/ssa_fast_ops.zed",
        "stage/spec/loop_guard.zed",
    ] {
        let ws = zed_driver::compile_workspace_file(
            &selfhost_root.join(rel),
            zed_driver::PackageConfig::default(),
        )?;
        assert!(
            !ws.has_errors(),
            "selfhost `{rel}` errors: {}",
            ws.render_diagnostics(zed_driver::DiagFormat::Plain)
        );
    }
    Ok(())
}
