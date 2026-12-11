//! Differential parity (`lower_gen_unit_to_zir` == `lower_unit_to_kernel`),
//! 256 KiB constant-stack execution over a 100,000-deep `#cons` chain, and
//! `lower_unit_to_kernel` unsupported-expression rejection tests.

#![forbid(unsafe_code)]

mod t4_zir_vm;

use std::error::Error;

use t4_zir_vm::{V, assert_zir_kernel_parity, eval_zir_entry};
use zed_check::check_module_source;
use zed_check::elab::{ElabError, lower_gen_unit_to_zir, lower_unit_to_kernel};
use zed_intern::Interner;
use zed_kernel::Value;
use zed_num::Int;
use zed_span::FileId;

type TestResult = Result<(), Box<dyn Error>>;

#[test]
fn rec_fold_and_map_single_mutual_struct_nonrec_and_fallible_parity() -> TestResult {
    let src = r#"
type Tree(A) = #leaf(A) | #branch(Tree(A), Tree(A));

type Expr = #lit(int) | #seq([Stmt]);
type Stmt = #eval(Expr) | #nop;

struct Chain(A) {
  head: A,
  tail: #end | Chain(A),
}

struct PairBox(A, B) {
  first: A,
  second: B,
}

maybe_tree(ok: bool) -> Tree(int) | #badRecv =
  if ok { #branch(#leaf(3), #leaf(4)) } else { #badRecv };

main() {
  local t0: Tree(int) = #branch(#leaf(2), #branch(#leaf(3), #leaf(5)));
  local t1 = t0.map(A: (x: int) -> x * 10);
  local sum_t = t1.fold((layer: #leaf(int) | #branch(int, int)) -> match layer {
    #leaf(v) -> v,
    #branch(l, r) -> l + r,
  });

  local prog: Expr = #seq([#eval(#lit(7)), #nop, #eval(#lit(8))]);
  local prog_sum = prog.fold(
    Expr: (el: #lit(int) | #seq([int])) -> match el {
      #lit(n) -> n,
      #seq(xs) -> {
        local s = loop i {
          while i < xs.len();
          initial acc = 0;
          v = xs[i] else #outOfBounds -> 0;
          acc' = acc + v;
        };
        s.acc
      },
    },
    Stmt: (sl: #eval(int) | #nop) -> match sl {
      #eval(v) -> v,
      #nop -> 0,
    },
  );

  local ch: Chain(int) = Chain(head: 1, tail: Chain(head: 2, tail: #end));
  local ch2 = ch.map(A: (x: int) -> x + 10);
  local ch_sum = ch2.fold((cl: { head: int, tail: #end | int }) -> match cl.tail {
    #end -> cl.head,
    rest -> cl.head + rest,
  });

  local pb: PairBox(int, Utf8String) = PairBox(first: 6, second: "ok");
  local pb2 = pb.map(A: (n: int) -> n * 7);

  local r_bad = maybe_tree(false).fold((l: #leaf(int) | #branch(int, int)) -> match l { #leaf(v) -> v, #branch(a, b) -> a + b }) is #badRecv;
  local r_ok = match maybe_tree(true).fold((l: #leaf(int) | #branch(int, int)) -> match l { #leaf(v) -> v, #branch(a, b) -> a + b }) {
    #badRecv -> -1,
    n -> n,
  };
  local abort_fold = t0.fold((l: #leaf(int) | #branch(int, int)) -> match l {
    #leaf(v) -> if v == 3 { #boom } else { v },
    #branch(a, b) -> a + b,
  }) is #boom;
  local abort_map = t0.map(A: (x: int) -> if x == 3 { #stopMap } else { x + 1 }) is #stopMap;

  (sum_t, prog_sum, ch_sum, pb2.first, r_bad, r_ok, abort_fold, abort_map)
}
"#;
    let (val, _) = assert_zir_kernel_parity(src)?;
    assert_eq!(
        val,
        V::Tuple(vec![
            V::Int(100),
            V::Int(15),
            V::Int(23),
            V::Int(42),
            V::Bool(true),
            V::Int(7),
            V::Bool(true),
            V::Bool(true),
        ])
    );
    Ok(())
}

#[test]
fn rec_fold_and_map_100k_deep_chain_runs_in_256kib_constant_stack() -> TestResult {
    // Run on an explicit 256 KiB native OS thread stack: any recursive emission or
    // recursive evaluation over a 100,000-deep `#cons` chain would immediately
    // overflow 256 KiB (`100,000 * 64B = 6.4 MB >> 256 KiB`)!
    let src = r#"
type List(A) = #nil | #cons(A, List(A));

mk_list(n: int) -> List(int) {
  local sim = loop t {
    while t < n;
    initial acc: List(int) = #nil;
    acc' = #cons(1, acc);
  };
  sim.acc
}

run_deep(n: int) -> int {
  local xs = mk_list(n);
  local ys = xs.map(A: (v: int) -> v + 1);
  ys.fold((layer: #nil | #cons(int, int)) -> match layer {
    #nil -> 0,
    #cons(h, t) -> h + t,
  })
}

main() -> int = run_deep(100000);
"#;
    let mut interner = Interner::new();
    let (parsed, resolved, typed) = check_module_source(FileId(0), src, &mut interner);
    assert!(parsed.errors.is_empty() && resolved.errors.is_empty() && !typed.has_errors());
    let z_unit = lower_gen_unit_to_zir(
        &parsed.arena,
        &parsed.top_decls,
        &resolved,
        &typed,
        &interner,
    )?;

    let handle = std::thread::Builder::new()
        .name("rec-256kib-proof".to_owned())
        .stack_size(256 * 1024)
        .spawn(move || -> Result<(), String> {
            let z_ans = eval_zir_entry(&z_unit.module, &interner)?;
            if z_ans != V::Int(200_000) {
                return Err(format!("expected 200000 from ZIR, got {z_ans:?}"));
            }
            Ok(())
        })?;
    handle
        .join()
        .map_err(|_| "256 KiB stack thread panicked")??;

    let src_k = src.replace("run_deep(100000)", "run_deep(2000)");
    let mut ki = Interner::new();
    let (kp, kr, kt) = check_module_source(FileId(0), &src_k, &mut ki);
    let k_oracle = lower_unit_to_kernel(&kp.arena, &kp.top_decls, &kr, &kt, &ki)?;
    assert_eq!(
        k_oracle.eval_entry(&mut ki)?,
        Some(Value::Int(Int::from(4_000)))
    );
    Ok(())
}

#[test]
fn kernel_bridge_rejects_unsupported_for_expr() {
    for bad in [
        "f(x: int) -> int = 1 + (if x < 0 { return -1; } else { x });\n",
        "f(x: f64) -> int = round(x);\n",
        "f(x: [int]) -> int = match x { [a] -> a, _ -> 0, };\n",
    ] {
        let mut i = Interner::new();
        let (p2, r2, t2) = check_module_source(FileId(0), bad, &mut i);
        assert!(matches!(
            lower_unit_to_kernel(&p2.arena, &p2.top_decls, &r2, &t2, &i),
            Err(ElabError::UnsupportedExpr { .. })
        ));
    }
    for ok_src in [
        "f(x: int) -> Utf8String = show(x);\n",
        "f(x: int | Utf8String) -> bool = x is int;\n",
        "f(x: any) -> int = match x { #a -> 1, #b(0) -> 2, #c(0, 1) -> 3, () -> 4, _ -> 5, };\n",
    ] {
        let mut i3 = Interner::new();
        let (p3, r3, t3) = check_module_source(FileId(0), ok_src, &mut i3);
        assert!(
            lower_unit_to_kernel(&p3.arena, &p3.top_decls, &r3, &t3, &i3).is_ok(),
            "expected kernel lowering Ok for `{ok_src}`"
        );
    }
}
