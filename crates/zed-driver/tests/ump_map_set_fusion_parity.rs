//! Phase UMP-4 end-to-end 4-way differential parity & stripped AOT ELF suite
//! for Algebraic Map & Set Cross-Function Fusion (Laws M1, M2a, M2b, M3) and
//! fail-closed negative controls.

#![forbid(unsafe_code)]

use std::error::Error;
use std::fs;

use zed_codegen::{COMPILER_SYMBOL_DENYLIST, check_standalone_elf};
use zed_driver::{
    BuildConfig, CompileConfig, CompiledUnit, DiagFormat, MAX_STANDALONE_AOT_BYTES, MiddleEndLevel,
    OracleConfig, RunConfig, build_aot, compile_source, inspect_elf64, run_jit,
    verify_differential,
};
use zed_zir::{FuncId, NodeKind, PrimOp, RegionId, ZirModule};

type TestRes = Result<(), Box<dyn Error>>;

/// Law M1a: `MapContains` point-query inversion with `MapRemove`.
const SRC_LAW_M1_CONTAINS: &str = r#"
build_map(n: int) -> Map(int, int) = loop i {
  initial m: Map(int, int) = Map();
  while i < n;
  m1 = m.set(i, i * 10);
  m' = if i == 5 then m1.remove(5) else m1;
  m'
};
query_has(n: int, q: int) -> bool = build_map(n).contains(q);
main() -> int {
  h3 = if query_has(10, 3) then 100 else 0;
  h5 = if query_has(10, 5) then 10 else 0;
  h99 = if query_has(10, 99) then 1 else 0;
  h3 + h5 + h99
}
"#;

/// Law M1b: `ElseHandle(MapGet)` with duplicate-key last-write-wins (`i mod 7`) and `MapRemove`.
const SRC_LAW_M1_GET_ELSE: &str = r#"
build_mod_map(n: int) -> Map(int, int) = loop i {
  initial m: Map(int, int) = Map();
  while i < n;
  m1 = m.set(i mod 7, i * 3 + 1);
  m' = if i == 10 then m1.remove(3) else m1;
  m'
};
query_get(n: int, q: int) -> int = build_mod_map(n)[q] else #notFound -> -1;
main() -> int {
  a = query_get(15, 2);
  b = query_get(15, 3);
  c = query_get(15, 99);
  a * 100 + b * 10 + c
}
"#;

/// Law M2a: Injective affine keys (`2 * i + 1`) -> `MapLen` and `MapValues >< (+)`.
const SRC_LAW_M2A_INJECTIVE: &str = r#"
build_affine(n: int) -> Map(int, int) = loop i {
  initial m: Map(int, int) = Map();
  while i < n;
  m' = m.set(i * 2 + 1, i * 3 + 2);
  m'
};
count_affine(n: int) -> int = build_affine(n).len;
sum_affine_vals(n: int) -> int = build_affine(n).values >< (+) else #empty -> 0;
main() -> int = count_affine(10) * 1000 + sum_affine_vals(10);
"#;

/// Law M2b: Non-injective `i mod 7` keys -> idempotent `MapKeys >< (max)`.
const SRC_LAW_M2B_IDEMPOTENT: &str = r#"
build_mod(n: int) -> Map(int, int) = loop i {
  initial m: Map(int, int) = Map();
  while i < n;
  m' = m.set(i mod 7, i * 5);
  m'
};
max_mod_key(n: int) -> int = build_mod(n).keys >< (max) else #empty -> -1;
main() -> int = max_mod_key(25);
"#;

/// Law M3a & M3b: `SetContains` (with `SetRemove`) and injective `SetLen`.
const SRC_LAW_M3_SET: &str = r#"
build_set_rem(n: int) -> Set(int) = loop i {
  initial s: Set(int) = Set();
  while i < n;
  s1 = s.insert(i);
  s' = if i == 4 then s1.remove(4) else s1;
  s'
};
build_set_inj(n: int) -> Set(int) = loop i {
  initial s: Set(int) = Set();
  while i < n;
  s' = s.insert(i * 2 + 1);
  s'
};
has_in_set(n: int, q: int) -> bool = build_set_rem(n).contains(q);
count_set(n: int) -> int = build_set_inj(n).len;
main() -> int {
  a = if has_in_set(10, 3) then 100 else 0;
  b = if has_in_set(10, 4) then 10 else 0;
  a + b + count_set(10)
}
"#;

/// Negative control: non-injective `i mod 7` `MapLen` MUST NOT fuse (must return 7, not 20).
const SRC_NEG_NON_INJECTIVE_LEN: &str = r#"
build_mod(n: int) -> Map(int, int) = loop i {
  initial m: Map(int, int) = Map();
  while i < n;
  m' = m.set(i mod 7, i);
  m'
};
count_mod(n: int) -> int = build_mod(n).len;
main() -> int = count_mod(20);
"#;

fn compile_release(tag: &str, src: &str) -> Result<CompiledUnit, Box<dyn Error>> {
    let unit = compile_source(tag, src, CompileConfig::at(MiddleEndLevel::Release))?;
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

fn count_coll_makes(module: &ZirModule, root: RegionId) -> (usize, usize) {
    let mut work = vec![root];
    let (mut maps, mut sets) = (0usize, 0usize);
    while let Some(rid) = work.pop() {
        let Some(reg) = module.regions.get(rid) else {
            continue;
        };
        for &nid in &reg.nodes {
            let Some(kind) = module.nodes.get(nid).map(|n| n.kind) else {
                continue;
            };
            match kind {
                NodeKind::Prim(PrimOp::MapMake) => maps += 1,
                NodeKind::Prim(PrimOp::SetMake) => sets += 1,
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
    (maps, sets)
}

fn assert_4way_and_stripped_elf(
    tag: &str,
    src: &str,
    fused_fns: &[&str],
    want_canon: &str,
    expected_fused: usize,
) -> TestRes {
    let unit = compile_release(tag, src)?;
    let me = unit
        .middle_end
        .as_ref()
        .ok_or("missing middle_end report")?;
    assert_eq!(
        me.cross_fn_collections_fused, expected_fused,
        "{tag}: unexpected cross_fn_collections_fused count"
    );

    let diff = verify_differential(tag, src, &OracleConfig::default())?;
    assert_eq!(
        diff.kernel_canonical, diff.jit_pre_pe_canonical,
        "{tag}: kernel != pre-PE"
    );
    assert_eq!(
        diff.jit_pre_pe_canonical, diff.jit_post_pe_canonical,
        "{tag}: pre-PE != post-PE"
    );
    assert_eq!(
        diff.jit_post_pe_canonical, diff.aot_canonical,
        "{tag}: JIT != AOT"
    );
    assert_eq!(
        diff.aot_canonical, want_canon,
        "{tag}: unexpected canonical output"
    );
    assert!(
        diff.aot_size_bytes < MAX_STANDALONE_AOT_BYTES,
        "{tag}: AOT >= 1 MB ({})",
        diff.aot_size_bytes
    );

    let res = unit.residual().ok_or("missing residual")?;
    for &fname in fused_fns {
        let fid = find_func(&unit, fname)?;
        let body = res
            .residual_module
            .funcs
            .get(fid)
            .ok_or("missing func")?
            .body;
        let (maps, sets) = count_coll_makes(&res.residual_module, body);
        assert_eq!(
            (maps, sets),
            (0, 0),
            "{tag}::{fname}: expected 0 MapMake/SetMake in residual ZIR, got ({maps}, {sets})"
        );
    }

    let jit_run = run_jit(&unit, &RunConfig::default(), None)?;
    assert_eq!(jit_run.canonical, want_canon);
    assert_eq!(jit_run.live_objects, 0, "{tag}: RC leak after JIT run");

    let out_elf =
        std::env::temp_dir().join(format!("zed_ump4_parity_{tag}_{}.elf", std::process::id()));
    let built = build_aot(&unit, &BuildConfig::new(&out_elf))?;
    let elf_bytes = fs::read(&built.binary.path)?;
    let _ = fs::remove_file(&built.binary.path);
    check_standalone_elf(
        &elf_bytes,
        COMPILER_SYMBOL_DENYLIST,
        Some(MAX_STANDALONE_AOT_BYTES),
    )?;
    let elf = inspect_elf64(&elf_bytes)?;
    assert_eq!(
        elf.debug_bytes, 0,
        "{tag}: stripped AOT ELF has debug sections"
    );
    Ok(())
}

#[test]
fn ump4_laws_m1_m2a_m2b_m3_and_negatives_four_way_parity() -> TestRes {
    assert_4way_and_stripped_elf(
        "law_m1_contains",
        SRC_LAW_M1_CONTAINS,
        &["query_has"],
        "int:100",
        1,
    )?;
    assert_4way_and_stripped_elf(
        "law_m1_get_else",
        SRC_LAW_M1_GET_ELSE,
        &["query_get"],
        "int:2789",
        1,
    )?;
    assert_4way_and_stripped_elf(
        "law_m2a_injective",
        SRC_LAW_M2A_INJECTIVE,
        &["count_affine", "sum_affine_vals"],
        "int:10155",
        2,
    )?;
    assert_4way_and_stripped_elf(
        "law_m2b_idempotent",
        SRC_LAW_M2B_IDEMPOTENT,
        &["max_mod_key"],
        "int:6",
        1,
    )?;
    assert_4way_and_stripped_elf(
        "law_m3_set",
        SRC_LAW_M3_SET,
        &["has_in_set", "count_set"],
        "int:110",
        2,
    )?;
    assert_4way_and_stripped_elf(
        "neg_non_injective_len",
        SRC_NEG_NON_INJECTIVE_LEN,
        &[],
        "int:7",
        0,
    )?;
    Ok(())
}
