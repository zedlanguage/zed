//! Regression tests for `A17` WP-B (`P0-2` + `P1-10` hardening in `repl/{parse,session}.zed`):
//! - Lambda alpha-normalization preserves field names after `.` and argument labels before `:`
//! - String scanning tracks `${...}` interpolation nesting and inner `"..."` strings
//! - Baseline alpha-invariance (`p -> p + 1` == `q -> q + 1`) remains intact
//! - `rsess_commit_cell` rejects cache hits when `op` or `rhs` differs despite colliding `alpha_hash`
//!
//! Verified under 4-way differential parity (`zed-kernel == Pre-PE JIT == Post-PE JIT == stripped AOT ELF < 1 MB`).

#![forbid(unsafe_code)]

use std::error::Error;
use std::fs;
use std::path::Path;

use zed_driver::{
    CompileConfig, DiagFormat, MAX_STANDALONE_AOT_BYTES, OracleConfig, SyntaxMode,
    compile_source_with_mode, verify_differential_with_mode,
};

type TestRes = Result<(), Box<dyn Error>>;

fn load_zed(rel: &str) -> Result<String, Box<dyn Error>> {
    Ok(fs::read_to_string(
        Path::new(env!("CARGO_MANIFEST_DIR"))
            .join("../..")
            .join(rel),
    )?)
}

fn bytes_lit(raw: &[u8]) -> String {
    let mut s = String::from("Bytes(");
    for (i, &b) in raw.iter().enumerate() {
        if i > 0 {
            s.push_str(", ");
        }
        s.push_str(&b.to_string());
    }
    s.push(')');
    s
}

fn build_repl_driver() -> String {
    let b_p = bytes_lit(b"f = p -> p + 1;");
    let b_q = bytes_lit(b"f = q -> q + 1;");
    let f_p = bytes_lit(b"f = p -> r.p;");
    let f_q = bytes_lit(b"f = q -> r.q;");
    let l_p = bytes_lit(b"f = p -> g(p: 1);");
    let l_q = bytes_lit(b"f = q -> g(q: 1);");
    let s_1 = bytes_lit(b"s = \"${g(\"//\")}\" + 1;");
    let s_2 = bytes_lit(b"s = \"${g(\"//\")}\" + 2;");

    format!(
        r#"
local cell_alpha(bs: Bytes) -> int = match rparse_cell_bytes(bs, 0) {{
    #unclosedComment -> -1,
    #unclosedString -> -2,
    #invalidScript -> -3,
    info -> info.alpha_hash,
}};

local commit_val_hit(s: RsessState, sym: int, alpha: int, op: int, rhs: int, d0: int) -> (bool, bool, int, RsessState) =
    match rsess_commit_cell(s, sym, alpha, op, rhs, d0, -1, 1, 0, 0) {{
        #invalidCapability -> (false, false, -1, s),
        #permissionDenied -> (false, false, -1, s),
        #invalidSymbol -> (false, false, -1, s),
        #unboundSymbol -> (false, false, -1, s),
        #typeError -> (false, false, -1, s),
        #divByZero -> (false, false, -1, s),
        #cyclicDependency -> (false, false, -1, s),
        r -> (true, r.cache_hit, r.val, r.session),
    }};

main() -> (bool, bool, bool, bool, bool, bool) = {{
    base_eq = cell_alpha({b_p}) >= 0 && cell_alpha({b_p}) == cell_alpha({b_q});
    field_diff = cell_alpha({f_p}) >= 0 && cell_alpha({f_q}) >= 0 && cell_alpha({f_p}) != cell_alpha({f_q});
    label_diff = cell_alpha({l_p}) >= 0 && cell_alpha({l_q}) >= 0 && cell_alpha({l_p}) != cell_alpha({l_q});
    str_diff = cell_alpha({s_1}) >= 0 && cell_alpha({s_2}) >= 0 && cell_alpha({s_1}) != cell_alpha({s_2});

    // Session hardening: identical (sym_id, alpha_hash) with distinct (op, rhs) must miss & re-evaluate.
    ok1 = match rsess_new(8, 5) {{
        #invalidConfig -> (false, false),
        s0 -> {{
            c_base = commit_val_hit(s0, 1, 111, 0, 10, -1);
            c1 = commit_val_hit(c_base[3], 0, 777, 1, 5, 1);
            c2 = commit_val_hit(c1[3], 0, 777, 2, 7, 1);
            (c_base[0] && c1[0] && c2[0] && !c2[1], c2[2] == 17 && c2[2] != c1[2])
        }},
    }};
    (base_eq, field_diff, label_diff, str_diff, ok1[0], ok1[1])
}};
"#
    )
}

#[test]
fn alpha_hash_respects_fields_labels_strings() -> TestRes {
    let parse_src = load_zed("zed/tooling/repl/parse.zed")?;
    let sess_src = load_zed("zed/tooling/repl/session.zed")?;
    let sess_commit_src = load_zed("zed/tooling/repl/session_commit.zed")?;
    let driver = build_repl_driver();

    let full = format!("{parse_src}\n\n{sess_src}\n\n{sess_commit_src}\n\n{driver}\n");
    let unit = compile_source_with_mode(
        "r9_a17_repl_regress.zed",
        &full,
        CompileConfig::default(),
        SyntaxMode::DotAssign,
    )?;
    assert!(
        !unit.has_errors(),
        "compile errors:\n{}",
        unit.render_diagnostics(DiagFormat::Plain)
    );
    let rep = verify_differential_with_mode(
        "r9_a17_repl_regress",
        &full,
        &OracleConfig::default(),
        SyntaxMode::DotAssign,
    )?;
    assert_eq!(rep.kernel_canonical, rep.jit_pre_pe_canonical);
    assert_eq!(rep.jit_pre_pe_canonical, rep.jit_post_pe_canonical);
    assert_eq!(rep.jit_post_pe_canonical, rep.aot_canonical);
    assert_eq!(
        rep.aot_canonical,
        "tuple:(bool:true,bool:true,bool:true,bool:true,bool:true,bool:true)"
    );
    assert!(rep.aot_size_bytes < MAX_STANDALONE_AOT_BYTES);
    Ok(())
}
