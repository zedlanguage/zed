//! 4-way differential parity (`zed-kernel == Pre-PE JIT == Post-PE JIT ==
//! stripped AOT ELF < 1 MB`, `live_objects() == 0`) and lockstep selfhost
//! parity suite for Offline Z3 Superoptimization Pass 4 (`ZedVerify.Z3OptPass4`).

#![forbid(unsafe_code)]

use std::error::Error;
use std::fs;
use std::path::{Path, PathBuf};

use zed_driver::{
    CompileConfig, MAX_STANDALONE_AOT_BYTES, OracleConfig, PackageConfig, RunConfig,
    compile_source, run_jit, run_workspace_jit, verify_differential,
};

type TestRes = Result<(), Box<dyn Error>>;

fn assert_4way(tag_name: &str, src: &str, want: &str) -> TestRes {
    let rep = verify_differential(tag_name, src, &OracleConfig::default())?;
    assert_eq!(rep.kernel_canonical, rep.jit_pre_pe_canonical, "{tag_name}");
    assert_eq!(
        rep.jit_pre_pe_canonical, rep.jit_post_pe_canonical,
        "{tag_name}"
    );
    assert_eq!(rep.jit_post_pe_canonical, rep.aot_canonical, "{tag_name}");
    assert_eq!(rep.aot_canonical, want, "{tag_name}");
    assert!(
        rep.aot_size_bytes < MAX_STANDALONE_AOT_BYTES,
        "{tag_name}: AOT ELF {} B >= 1 MB",
        rep.aot_size_bytes
    );
    let unit = compile_source(tag_name, src, CompileConfig::default())?;
    assert!(
        !unit.has_errors(),
        "{tag_name}: {:?}",
        unit.diagnostics.as_slice()
    );
    let jit_out = run_jit(&unit, &RunConfig::default(), None)?;
    assert_eq!(jit_out.live_objects, 0, "{tag_name}: RC leak detected");
    Ok(())
}

fn copy_zed_tree(src_dir: &Path, dst_dir: &Path) -> TestRes {
    fs::create_dir_all(dst_dir)?;
    for entry in fs::read_dir(src_dir)? {
        let entry = entry?;
        let p = entry.path();
        let target = dst_dir.join(entry.file_name());
        if p.is_dir() {
            copy_zed_tree(&p, &target)?;
        } else if p.extension().and_then(|e| e.to_str()) == Some("zed") {
            fs::copy(&p, &target)?;
        }
    }
    Ok(())
}

#[test]
fn four_way_parity_pass4_algebraic_bitwise_and_twos_complement_identities() -> TestRes {
    let src = r#"
f_add_neg(x: int) -> int = x + (-x);
f_sub_zero(x: int) -> int = 0 - x;
f_sub_neg(x: int, y: int) -> int = x - (-y);
f_abs_neg(x: int) -> int = abs(-x);
f_mul_neg1(x: int) -> int = x * -1;
f_mul_neg3(x: int) -> int = x * -3;
f_mul_neg5(x: int) -> int = x * -5;
f_mul_neg9(x: int) -> int = x * -9;
f_add_self(x: int) -> int = x + x;
f_bit_not_and(x: int) -> int = bitAnd(x, bitXor(x, -1));
f_bit_not_or(x: int) -> int = bitOr(x, bitXor(x, -1));
f_bit_not_xor(x: int) -> int = bitXor(x, bitXor(x, -1));
f_xor_neg1(x: int) -> int = bitXor(x, -1);
f_and_absorb(x: int, y: int) -> int = bitAnd(x, bitOr(x, y));
f_or_absorb(x: int, y: int) -> int = bitOr(x, bitAnd(x, y));
f_xor_cancel(x: int, y: int) -> int = bitXor(x, bitXor(x, y));
f_twos_neg(x: int) -> int = bitXor(x, -1) + 1;
f_neg_bitnot(x: int) -> int = -bitXor(x, -1);
f_bitnot_neg(x: int) -> int = bitXor(-x, -1);

main() -> [int] = [
    f_add_neg(42),
    f_sub_zero(17),
    f_sub_neg(10, 25),
    f_abs_neg(-99),
    f_mul_neg1(13),
    f_mul_neg3(7),
    f_mul_neg5(7),
    f_mul_neg9(7),
    f_add_self(21),
    f_bit_not_and(12345),
    f_bit_not_or(12345),
    f_bit_not_xor(12345),
    f_xor_neg1(5),
    f_and_absorb(42, 99),
    f_or_absorb(42, 99),
    f_xor_cancel(42, 99),
    f_twos_neg(19),
    f_neg_bitnot(19),
    f_bitnot_neg(19),
    f_abs_neg(-9223372036854775808),
];
"#;
    assert_4way(
        "pass4_algebraic_4way.zed",
        src,
        "array:[int:0,int:-17,int:35,int:99,int:-13,int:-21,int:-35,int:-63,int:42,int:0,int:-1,int:-1,int:-6,int:42,int:42,int:99,int:-19,int:20,int:18,int:9223372036854775808]",
    )
}

#[test]
fn selfhost_lockstep_pass4_congruence_egraph_and_verifier_parity() -> TestRes {
    let root = Path::new(env!("CARGO_MANIFEST_DIR"))
        .parent()
        .and_then(Path::parent)
        .ok_or("workspace root")?;
    let selfhost_dir = root.join("zed/selfhost");
    let stage_root: PathBuf =
        std::env::temp_dir().join(format!("zed-pass4-selfhost-{}", std::process::id()));
    let _ = fs::remove_dir_all(&stage_root);
    fs::create_dir_all(&stage_root)?;
    fs::write(
        stage_root.join("zed.manifest"),
        "version = \"0.1.0\";\ncompiler = \"0.1.0\";\n",
    )?;
    for pkg in [
        "domains", "opt", "verify", "zir", "span", "hash", "ds", "intern", "num",
    ] {
        copy_zed_tree(&selfhost_dir.join(pkg), &stage_root.join(pkg))?;
    }
    let probe = r#"
import domains.congruence.{cong_bitAnd, cong_bitOr, cong_eq, cong_max, cong_min, cong_new, cong_singleton, cong_top};
import opt.egraph.acyclicity.{adm_err_is_ok, check_weak_term_acyclicity};
import opt.egraph.rules_catalog.{standard_algebraic_rules};
import verify.egraph_verify.rules_match.{match_builtin_rule};
import verify.egraph_verify.term.{CertAcNode, CertBinaryNode, CertNode, CertUnaryNode};

main() -> int {
  top = cong_top();
  z = cong_singleton(0);
  m1 = cong_singleton(-1);
  c_and_ok = cong_eq(cong_bitAnd(z, top), z)
    && cong_eq(cong_bitAnd(cong_new(8, 0), top), cong_new(8, 0))
    && cong_eq(cong_bitAnd(cong_new(8, 4), top), cong_new(4, 0));
  c_or_ok = cong_eq(cong_bitOr(m1, top), m1)
    && cong_eq(cong_bitOr(cong_new(8, 7), top), cong_new(8, 7))
    && cong_eq(cong_bitOr(cong_new(8, 3), top), cong_new(4, 3));
  c_mm_ok = cong_eq(cong_min(cong_singleton(3), cong_singleton(9)), cong_singleton(3))
    && cong_eq(cong_max(cong_singleton(3), cong_singleton(9)), cong_singleton(9))
    && cong_eq(cong_min(cong_new(4, 1), cong_new(4, 3)), cong_new(2, 1));

  rules = standard_algebraic_rules();
  acyc = check_weak_term_acyclicity(rules);
  acyc_ok = adm_err_is_ok(acyc.err) && acyc.report.vertices > 0;
  cat_ok = rules.len == 47 && acyc_ok;

  terms: [CertNode] = [
    #cnVar(0),
    #cnConstInt(0),
    #cnConstInt(1),
    #cnConstInt(-1),
    #cnUnary(CertUnaryNode(op: #cuNeg, arg: 0)),
    #cnUnary(CertUnaryNode(op: #cuBitNot, arg: 0)),
    #cnAcMulti(CertAcNode(op: #caAdd, args: [0, 4])),
    #cnBinary(CertBinaryNode(op: #cbSub, lhs: 1, rhs: 0)),
    #cnAcMulti(CertAcNode(op: #caBitXor, args: [0, 3])),
    #cnAcMulti(CertAcNode(op: #caAdd, args: [5, 2])),
    #cnUnary(CertUnaryNode(op: #cuBitNot, arg: 4)),
    #cnBinary(CertBinaryNode(op: #cbSub, lhs: 0, rhs: 2)),
  ];
  ver_ok = match_builtin_rule(terms, 31, 6, 1)
    && match_builtin_rule(terms, 32, 7, 4)
    && match_builtin_rule(terms, 41, 8, 5)
    && match_builtin_rule(terms, 45, 9, 4)
    && match_builtin_rule(terms, 47, 10, 11)
    && !match_builtin_rule(terms, 31, 6, 0);

  if c_and_ok && c_or_ok && c_mm_ok && cat_ok && ver_ok then 1 else 0
}
"#;
    let entry = stage_root.join("pass4_probe.zed");
    fs::write(&entry, probe)?;
    let out = run_workspace_jit(
        &entry,
        PackageConfig::default(),
        &RunConfig::default(),
        None,
    )?;
    let _ = fs::remove_dir_all(&stage_root);
    assert_eq!(out.canonical, "int:1");
    assert_eq!(out.live_objects, 0);
    Ok(())
}
