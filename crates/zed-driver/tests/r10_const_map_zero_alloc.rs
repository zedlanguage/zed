//! End-to-end 4-way differential parity (`zed-kernel == Pre-PE JIT == Post-PE
//! JIT == stripped AOT ELF < 1 MB`), `@cryptosafe` guard verification, and
//! selfhost `opt.const_map_lower` lockstep parity for zero-allocation
//! constant-map lowering.

#![forbid(unsafe_code)]

#[expect(dead_code, reason = "shared selfhost opt test helper")]
#[path = "r8_selfhost_port_opt/helpers.rs"]
mod opt_helpers;

use std::error::Error;
use std::fs;
use std::process::Command;

use zed_driver::{
    BuildConfig, CompileConfig, OracleConfig, SyntaxMode, build_aot, compile_source_with_mode,
    verify_differential_with_mode,
};
use zed_zir::{NodeKind, PrimOp};

type Res = Result<(), Box<dyn Error>>;

const PARITY_SRC: &str = r#"
local A64_LOGIC = {
  #bic -> 10,
  #orn -> 20,
  #eon -> 30,
  #add -> 40,
  #sub -> 50,
  #mul -> 60,
};

local INT_MAP = {
  1 -> 100,
  2 -> 200,
  3 -> 300,
  1 -> 111,
};

local BOOL_MAP = {
  true -> 7,
  false -> 3,
};

local STR_MAP = {
  "alpha" -> 11,
  "beta" -> 22,
};

type LogicOp = #bic | #orn | #eon | #add | #sub | #mul;
type MaybeOp = LogicOp | #unknown;

pick_op(i: int) -> LogicOp {
  r = i mod 6;
  if r == 0 {
    #bic
  } else if r == 1 {
    #orn
  } else if r == 2 {
    #eon
  } else if r == 3 {
    #add
  } else if r == 4 {
    #sub
  } else {
    #mul
  }
}

pick_maybe(i: int) -> MaybeOp {
  if i mod 7 == 6 {
    #unknown
  } else {
    pick_op(i)
  }
}

eval_all(n: int) -> int {
  c_hit = A64_LOGIC[#eon];
  c_len = A64_LOGIC.len + INT_MAP.len;
  c_has = if A64_LOGIC.contains(#bic) && !A64_LOGIC.contains(#unknown) { 1 } else { 0 };
  b_val = BOOL_MAP[n mod 2 == 0] + BOOL_MAP[n mod 2 != 0];
  s_val = STR_MAP["alpha"] + (STR_MAP["gamma"] else #notFound -> 5);
  loop {
    initial i = 0;
    initial .acc = c_hit + c_len + c_has + b_val + s_val;
    while i < n;
    op = pick_op(i);
    mop = pick_maybe(i);
    v_total = A64_LOGIC[op];
    v_opt = A64_LOGIC[mop] else #notFound -> -1;
    v_has = if A64_LOGIC.contains(mop) { 2 } else { 0 };
    k = (i mod 4) + 1;
    v_int = INT_MAP[k] else #outOfBounds -> 9;
    acc' = acc + v_total + v_opt + v_has + v_int;
    i' = i + 1;
  }.acc
}

main() -> int = eval_all(14);
"#;

#[test]
fn const_map_four_way_differential_parity_and_stripped_aot_elf() -> Res {
    let diff = verify_differential_with_mode(
        "const_map_parity.zed",
        PARITY_SRC,
        &OracleConfig::default(),
        SyntaxMode::DotAssign,
    )?;
    assert_eq!(diff.kernel_canonical, diff.jit_pre_pe_canonical);
    assert_eq!(diff.jit_pre_pe_canonical, diff.jit_post_pe_canonical);
    assert_eq!(diff.jit_post_pe_canonical, diff.aot_canonical);
    let expected = diff
        .kernel_canonical
        .strip_prefix("int:")
        .ok_or("expected int canonical output")?;

    // Verify MiddleEndLevel::Debug also lowers constant maps cleanly.
    let dbg_unit = compile_source_with_mode(
        "const_map_parity_dbg.zed",
        PARITY_SRC,
        CompileConfig::at(zed_driver::MiddleEndLevel::Debug),
        SyntaxMode::DotAssign,
    )?;
    assert!(dbg_unit.staged.residual.is_some());

    let unit = compile_source_with_mode(
        "const_map_parity.zed",
        PARITY_SRC,
        CompileConfig::default(),
        SyntaxMode::DotAssign,
    )?;
    let res = unit.staged.residual.as_ref().ok_or("missing residual")?;
    // Verify eval_all has zero MapMake / MapGet / MapContains / MapLen after middle-end lowering.
    let eval_fid = res
        .residual_module
        .funcs
        .iter_enumerated()
        .find(|(_, f)| unit.interner.resolve(f.name) == Some("eval_all"))
        .map(|(fid, _)| fid);
    if let Some(fid) = eval_fid {
        let body = res.residual_module.funcs.get(fid).ok_or("missing fn")?.body;
        let mut stack = vec![body];
        let mut map_ops = 0usize;
        while let Some(rid) = stack.pop() {
            if let Some(reg) = res.residual_module.regions.get(rid) {
                for &nid in &reg.nodes {
                    if let Some(node) = res.residual_module.nodes.get(nid) {
                        if matches!(
                            node.kind,
                            NodeKind::Prim(PrimOp::MapGet | PrimOp::MapContains | PrimOp::MapLen)
                        ) {
                            map_ops += 1;
                        }
                        match node.kind {
                            NodeKind::Theta { body: b } | NodeKind::Lambda { body: b, .. } => {
                                stack.push(b);
                            }
                            NodeKind::Gamma { branches }
                            | NodeKind::ParFork { branches, .. }
                            | NodeKind::ParBool { branches, .. } => {
                                stack.extend_from_slice(
                                    res.residual_module.gamma_branches(branches).unwrap_or(&[]),
                                );
                            }
                            _ => {}
                        }
                    }
                }
            }
        }
        assert_eq!(
            map_ops, 0,
            "eval_all should have 0 runtime map ops after constant-map lowering"
        );
    }

    let tmp = std::env::temp_dir().join(format!("zed_const_map_aot_{}", std::process::id()));
    let mut scfg = BuildConfig::new(&tmp);
    scfg.strip = true;
    let built = build_aot(&unit, &scfg)?;
    let bin_bytes = fs::metadata(&built.binary.path)?.len();
    assert!(
        bin_bytes > 0 && bin_bytes < 1_048_576,
        "stripped ELF must be < 1 MB, got {bin_bytes}"
    );
    let out = Command::new(&built.binary.path).output()?;
    let _ = fs::remove_file(&built.binary.path);
    assert!(out.status.success(), "AOT binary exited non-zero: {out:?}");
    let stdout = String::from_utf8_lossy(&out.stdout);
    assert!(
        stdout.trim().contains(expected),
        "expected {expected} in AOT stdout, got {stdout:?}"
    );
    eprintln!(
        "CONST_MAP_4WAY_PARITY={} STRIPPED_ELF_BYTES={bin_bytes}",
        diff.kernel_canonical
    );
    Ok(())
}

#[test]
fn selfhost_const_map_lower_runtime_parity() -> Res {
    let glue = r#"
import opt.const_map_lower.{
  ConstMapEntry,
  MapQuery,
  const_map_report_changed,
  const_map_report_empty,
  decide_map_contains,
  decide_map_get,
  decide_map_len,
  dedup_const_map_entries,
  lower_const_map_batch,
};

main() -> bool {
  raw = [
    ConstMapEntry(key: #atom(1), val_cid: 10),
    ConstMapEntry(key: #atom(2), val_cid: 20),
    ConstMapEntry(key: #atom(1), val_cid: 99),
  ];
  dedup = dedup_const_map_entries(raw);
  ok_dedup = dedup.len == 2 && match decide_map_len(dedup) {
    #foldInt(n) -> n == 2,
    _ -> false,
  };
  ok_get = match decide_map_get(dedup, #atom(1), true, false) {
    #foldVal(c) -> c == 99,
    _ -> false,
  };
  ok_miss = match decide_map_get(dedup, #atom(9), true, false) {
    #foldNotFound -> true,
    _ -> false,
  };
  ok_dyn_total = match decide_map_get(dedup, #none, false, false) {
    #gammaChain(steps, cm) -> steps == 1 && !cm,
    _ -> false,
  };
  ok_dyn_miss = match decide_map_get(dedup, #none, true, false) {
    #gammaChain(steps, cm) -> steps == 2 && cm,
    _ -> false,
  };
  ok_crypto = match decide_map_get(dedup, #none, true, true) {
    #skip -> true,
    _ -> false,
  } && match decide_map_contains(dedup, #none, true) {
    #skip -> true,
    _ -> false,
  };
  qs = [
    MapQuery(op: #get, key: #atom(1), can_miss: true, in_crypto: false),
    MapQuery(op: #get, key: #none, can_miss: false, in_crypto: false),
    MapQuery(op: #contains, key: #none, can_miss: true, in_crypto: false),
    MapQuery(op: #len, key: #none, can_miss: false, in_crypto: false),
  ];
  rep = lower_const_map_batch(raw, qs, false);
  ok_rep = const_map_report_changed(rep)
    && !const_map_report_changed(const_map_report_empty())
    && rep.const_ops_folded == 2
    && rep.dynamic_ops_lowered == 2
    && rep.dead_maps_eliminated == 1;
  ok_dedup && ok_get && ok_miss && ok_dyn_total && ok_dyn_miss && ok_crypto && ok_rep
}
"#;
    assert_eq!(
        opt_helpers::run_staged_jit("const_map_lower_selfhost", glue)?,
        "true"
    );
    Ok(())
}
