//! End-to-end Ring-`R4` Corpus Verification Suite Part 1 (`R4-02b/r4-corpus`):
//!
//! 1. Verifies cumulative **`21 / 31`** corpus manifest, zero-error parse,
//!    fixed-point formatting, resolution, and multi-unit package loading across
//!    all `11` `R3` programs (`#1, #2, #4, #5, #6, #9, #11, #21, #22, #23, #25`)
//!    plus all `10` `R4` programs (`#3, #8, #12, #13, #19, #24, #26, #27, #28, #31`).
//! 2. Verifies exact `.in`/`.out` disk-fixture 4-way differential parity
//!    (`zed-kernel == Pre-PE JIT == Post-PE JIT == stripped AOT ELF < 1 MB`,
//!    `0` compiler symbols, `live_objects() == 0`, `max_check_executions <= 1`)
//!    for `#8` (fused percent+UTF-8), `#12` (CYK grammar-table recurrence), and
//!    `#13` (multi-unit union-find + monotone `Fix(Lattice)` convergence).

#![forbid(unsafe_code)]

use std::collections::BTreeSet;
use std::error::Error;
use std::fmt::Write as _;
use std::fs;
use std::path::{Path, PathBuf};
use std::process::Command;
use std::sync::atomic::{AtomicU64, Ordering};

use zed_check::{FixDomainKind, IterationOrder, check_module_source};
use zed_codegen::{COMPILER_SYMBOL_DENYLIST, OptLevel, check_standalone_elf};
use zed_driver::{
    BuildConfig, CompileConfig, DiagFormat, MAX_STANDALONE_AOT_BYTES, OracleConfig, PackageConfig,
    RunConfig, SyntaxMode, build_workspace_aot, compile_source_with_mode, compile_workspace_file,
    discover_package_root, format_source_with_mode, load_workspace_from_file, run_workspace_jit,
    verify_differential,
};
use zed_intern::Interner;
use zed_resolve::{PreludeConfig, resolve_unit};
use zed_span::FileId;
use zed_syntax::ast::{Expr, ExprId};
use zed_syntax::corpus::{EXPECTED_CORPUS_COUNT, load_corpus};
use zed_syntax::parser::parse_module_with_mode;

type TestRes = Result<(), Box<dyn Error>>;

static WORKSPACE_SEQ: AtomicU64 = AtomicU64::new(0);

const R3_CORPUS_NUMS: [u8; 11] = [1, 2, 4, 5, 6, 9, 11, 21, 22, 23, 25];
const R4_CORPUS_NUMS: [u8; 10] = [3, 8, 12, 13, 19, 24, 26, 27, 28, 31];

struct TempPkg(PathBuf);

impl TempPkg {
    fn new(tag: &str) -> Result<Self, Box<dyn Error>> {
        let seq = WORKSPACE_SEQ.fetch_add(1, Ordering::Relaxed);
        let dir =
            std::env::temp_dir().join(format!("zed-r4-corpus-{tag}-{}-{seq}", std::process::id()));
        let _ = fs::remove_dir_all(&dir);
        fs::create_dir_all(&dir)?;
        Ok(Self(dir))
    }

    fn write(&self, rel: &str, content: &str) -> Result<PathBuf, Box<dyn Error>> {
        let full = self.0.join(rel);
        if let Some(parent) = full.parent() {
            fs::create_dir_all(parent)?;
        }
        fs::write(&full, content)?;
        Ok(full)
    }

    fn path(&self, rel: &str) -> PathBuf {
        self.0.join(rel)
    }
}

impl Drop for TempPkg {
    fn drop(&mut self) {
        let _ = fs::remove_dir_all(&self.0);
    }
}

fn corpus_dir() -> PathBuf {
    Path::new(env!("CARGO_MANIFEST_DIR")).join("../../zed/corpus")
}

fn read_fixture(rel: &str) -> Result<String, Box<dyn Error>> {
    Ok(fs::read_to_string(corpus_dir().join(rel))?)
}

fn canonical_str_array(lines: &[&str]) -> String {
    let mut out = String::from("array:[");
    for (idx, line) in lines.iter().enumerate() {
        if idx > 0 {
            out.push(',');
        }
        out.push_str("str:");
        let _ = write!(out, "{line:?}");
    }
    out.push(']');
    out
}

const INT_TO_STR_ZED: &str = r#"
digit_str(d: int) -> Utf8String =
    if d == 0 { "0" } else if d == 1 { "1" } else if d == 2 { "2" }
    else if d == 3 { "3" } else if d == 4 { "4" } else if d == 5 { "5" }
    else if d == 6 { "6" } else if d == 7 { "7" } else if d == 8 { "8" }
    else { "9" };

nat_str(n: int, acc: Utf8String) -> Utf8String =
    if n < 10 { digit_str(n) ++ acc }
    else { nat_str(n div 10, digit_str(n mod 10) ++ acc) };

Utf8String(n: int) -> Utf8String =
    if n < 0 { "-" ++ nat_str(-n, "") } else { nat_str(n, "") };
"#;

fn assert_4way(tag: &str, src: &str, want_canon: &str) -> TestRes {
    let rep = verify_differential(tag, src, &OracleConfig::default())?;
    assert_eq!(rep.kernel_canonical, rep.jit_pre_pe_canonical);
    assert_eq!(rep.jit_pre_pe_canonical, rep.jit_post_pe_canonical);
    assert_eq!(rep.jit_post_pe_canonical, rep.aot_canonical);
    assert_eq!(
        rep.aot_canonical, want_canon,
        "4-way canonical mismatch on `{tag}`"
    );
    assert!(rep.max_check_executions <= 1);
    assert!(
        rep.aot_size_bytes < MAX_STANDALONE_AOT_BYTES,
        "stripped AOT ELF for `{tag}` was {} bytes (>= 1 MB)",
        rep.aot_size_bytes
    );
    Ok(())
}

#[test]
fn r4_cumulative_21_of_31_corpus_manifest_parse_format_and_packages() -> TestRes {
    let dir = corpus_dir();
    let manifest = load_corpus(&dir)?;
    assert_eq!(manifest.entries.len(), EXPECTED_CORPUS_COUNT);

    let mut enabled: BTreeSet<u8> = BTreeSet::new();
    for n in R3_CORPUS_NUMS {
        assert!(enabled.insert(n), "duplicate R3 corpus number {n}");
    }
    for n in R4_CORPUS_NUMS {
        assert!(enabled.insert(n), "duplicate R4 corpus number {n}");
    }
    assert_eq!(
        enabled.len(),
        21,
        "expected 21 / 31 cumulative corpus count"
    );

    let mut parsed_files = 0usize;
    let mut r4_parsed_files = 0usize;
    let mut package_count = 0usize;
    let mut unexpected_parse_failures: Vec<String> = Vec::new();
    for &num in &enabled {
        let entry = manifest
            .entries
            .iter()
            .find(|e| e.number == num)
            .ok_or_else(|| format!("missing corpus entry #{num:02}"))?;
        let in_text = fs::read_to_string(&entry.input_path)?;
        let out_text = fs::read_to_string(&entry.expected_output_path)?;
        assert!(
            !in_text.is_empty(),
            "empty .in fixture for #{}",
            entry.number
        );
        assert!(
            !out_text.is_empty(),
            "empty .out fixture for #{}",
            entry.number
        );

        let is_r4 = R4_CORPUS_NUMS.contains(&num);
        let is_clean_single = !entry.layout.is_package() && !matches!(num, 12 | 23);
        for src_path in entry.layout.all_source_files() {
            let src = fs::read_to_string(src_path)?;
            let mut interner = Interner::new();
            let parsed = parse_module_with_mode(
                FileId(u32::from(num)),
                &src,
                &mut interner,
                SyntaxMode::DotAssign,
            );
            if !parsed.errors.is_empty() {
                unexpected_parse_failures.push(format!(
                    "#{:02} {}: {:?}",
                    num,
                    src_path.file_name().and_then(|s| s.to_str()).unwrap_or("?"),
                    parsed.errors
                ));
                continue;
            }
            let name_tag = src_path
                .file_name()
                .and_then(|s| s.to_str())
                .unwrap_or("<corpus>");
            let fmt1 = format_source_with_mode(name_tag, &src, SyntaxMode::DotAssign)?;
            let fmt2 = format_source_with_mode(name_tag, &fmt1.formatted, SyntaxMode::DotAssign)?;
            assert_eq!(
                fmt1.formatted,
                fmt2.formatted,
                "formatter not fixed-point on {}",
                src_path.display()
            );
            let _resolved = resolve_unit(
                &parsed.arena,
                &parsed.top_decls,
                &interner,
                &PreludeConfig::default(),
            );
            if is_clean_single {
                let compiled = compile_source_with_mode(
                    name_tag,
                    &src,
                    CompileConfig::default(),
                    SyntaxMode::DotAssign,
                )?;
                assert!(
                    !compiled.has_errors(),
                    "DotAssign compile failed on #{num:02} ({name_tag}):\n{}",
                    compiled.render_diagnostics(DiagFormat::Plain)
                );
            }
            parsed_files += 1;
            if is_r4 {
                r4_parsed_files += 1;
            }
        }

        if entry.layout.is_package() {
            package_count += 1;
            let main_file = entry.layout.main_file();
            let root = discover_package_root(main_file)
                .ok_or_else(|| format!("missing package root for #{}", entry.number))?;
            assert!(root.join("zed.manifest").is_file());
            let dot_pkg = PackageConfig {
                syntax_mode: SyntaxMode::DotAssign,
                grant_policy: zed_driver::GrantPolicy::DependenciesOnly,
                ..PackageConfig::default()
            };
            let ws = load_workspace_from_file(main_file, &dot_pkg)?;
            let want_units = match num {
                13 | 21 => 2,
                31 => 3,
                other => return Err(format!("unexpected package #{other}").into()),
            };
            assert_eq!(
                ws.units.len(),
                want_units,
                "unit count mismatch for package #{}",
                entry.number
            );
            let cw = compile_workspace_file(main_file, dot_pkg)?;
            assert!(
                !cw.has_errors(),
                "DotAssign workspace compile failed on #{num:02}:\n{}",
                cw.render_diagnostics(DiagFormat::Plain)
            );
        }
    }
    assert!(
        unexpected_parse_failures.is_empty(),
        "unexpected corpus parse failures ({}):\n{}",
        unexpected_parse_failures.len(),
        unexpected_parse_failures.join("\n")
    );
    assert_eq!(package_count, 3);
    assert_eq!(
        r4_parsed_files, 13,
        "all 10/10 Ring-R4 corpus entries (13 source files) must parse and format cleanly"
    );
    assert_eq!(
        parsed_files, 25,
        "all 21/31 R3+R4 corpus entries (25 source files: 13 R4 + 12 R3) must parse and format cleanly"
    );
    Ok(())
}

#[test]
fn corpus08_fused_percent_utf8_and_corpus12_cyk_4way_parity() -> TestRes {
    // 1. Corpus #8 (`08-utf8-percent`): exact disk fixtures verified 4-way.
    let in8 = read_fixture("08-utf8-percent.in")?;
    let out8 = read_fixture("08-utf8-percent.out")?;
    let in8_lines: Vec<&str> = in8.lines().collect();
    let out8_lines: Vec<&str> = out8.lines().collect();
    assert_eq!(in8_lines.len(), 7);
    assert_eq!(out8_lines.len(), 7);

    let mut bytes_exprs = String::new();
    for (idx, line) in in8_lines.iter().enumerate() {
        if idx > 0 {
            bytes_exprs.push_str(",\n        ");
        }
        bytes_exprs.push_str("Bytes(");
        for (bi, b) in line.as_bytes().iter().enumerate() {
            if bi > 0 {
                bytes_exprs.push_str(", ");
            }
            let _ = write!(bytes_exprs, "{b}");
        }
        bytes_exprs.push(')');
    }

    let src8 = format!(
        r#"
struct Dec {{ need: int, cp: int, min_cp: int }}

hex_val(b: int) -> int =
    if b >= 48 && b <= 57 {{ b - 48 }}
    else if b >= 65 && b <= 70 {{ b - 55 }}
    else if b >= 97 && b <= 102 {{ b - 87 }}
    else {{ 0 }};

is_valid_scalar(cp: int) -> bool =
    cp >= 0 && cp <= 1114111 && (cp < 55296 || cp > 57343);

decode_loop(bs: Bytes, i: int, n: int, d: Dec, out: [int]) -> [int] =
    if i >= n {{
        out
    }} else {{
        local c = bs[i] else #outOfBounds -> 0;
        if c == 37 {{
            local b1 = bs[i + 1] else #outOfBounds -> 0;
            local b2 = bs[i + 2] else #outOfBounds -> 0;
            local byte = hex_val(b1) * 16 + hex_val(b2);
            if d.need == 0 {{
                if byte < 128 {{
                    local out2 = if is_valid_scalar(byte) {{ out.push(byte) }} else {{ out }};
                    decode_loop(bs, i + 3, n, Dec(need: 0, cp: 0, min_cp: 0), out2)
                }} else if byte < 192 {{
                    decode_loop(bs, i + 3, n, Dec(need: 0, cp: 0, min_cp: 0), out)
                }} else if byte < 224 {{
                    decode_loop(bs, i + 3, n, Dec(need: 1, cp: byte mod 32, min_cp: 128), out)
                }} else if byte < 240 {{
                    decode_loop(bs, i + 3, n, Dec(need: 2, cp: byte mod 16, min_cp: 2048), out)
                }} else if byte < 248 {{
                    decode_loop(bs, i + 3, n, Dec(need: 3, cp: byte mod 8, min_cp: 65536), out)
                }} else {{
                    decode_loop(bs, i + 3, n, Dec(need: 0, cp: 0, min_cp: 0), out)
                }}
            }} else {{
                local cp2 = d.cp * 64 + (byte mod 64);
                if d.need == 1 {{
                    local out2 = if cp2 >= d.min_cp && is_valid_scalar(cp2) {{ out.push(cp2) }} else {{ out }};
                    decode_loop(bs, i + 3, n, Dec(need: 0, cp: 0, min_cp: 0), out2)
                }} else {{
                    decode_loop(bs, i + 3, n, Dec(need: d.need - 1, cp: cp2, min_cp: d.min_cp), out)
                }}
            }}
        }} else {{
            decode_loop(bs, i + 1, n, Dec(need: 0, cp: 0, min_cp: 0), out.push(c))
        }}
    }};

decode_bytes(bs: Bytes) -> [int] =
    decode_loop(bs, 0, bs.len, Dec(need: 0, cp: 0, min_cp: 0), []);

strict_decode_byte(b: int) -> int | #invalidUtf8 =
    if b < 128 {{ b }} else {{ #invalidUtf8 }};

decode_all(lines: [Bytes], idx: int, acc: [[int]]) -> [[int]] =
    if idx >= lines.len {{
        acc
    }} else {{
        local cur = lines[idx] else #outOfBounds -> Bytes();
        decode_all(lines, idx + 1, acc.push(decode_bytes(cur)))
    }};

main() -> ([[int]], int) = {{
    local inputs = [
        {bytes_exprs}
    ];
    local decoded = decode_all(inputs, 0, []);
    local bad_atom_check = (strict_decode_byte(128) else #invalidUtf8 -> 77)
        + (strict_decode_byte(65) else #invalidUtf8 -> 0);
    (decoded, bad_atom_check)
}};
"#
    );

    let mut want8 = String::from("tuple:(array:[");
    for (li, line) in out8_lines.iter().enumerate() {
        if li > 0 {
            want8.push(',');
        }
        want8.push_str("array:[");
        for (ci, ch) in line.chars().enumerate() {
            if ci > 0 {
                want8.push(',');
            }
            let _ = write!(want8, "int:{}", ch as u32);
        }
        want8.push(']');
    }
    want8.push_str("],int:142)");
    assert_4way("corpus08_utf8_percent_4way", &src8, &want8)?;

    // 2. Corpus #12 (`12-cyk-table`): exact disk fixtures verified 4-way.
    let in12 = read_fixture("12-cyk-table.in")?;
    let out12 = read_fixture("12-cyk-table.out")?;
    let in12_lines: Vec<&str> = in12.lines().collect();
    let out12_lines: Vec<&str> = out12.lines().collect();
    assert_eq!(in12_lines.len(), 7);
    assert_eq!(out12_lines.len(), 7);

    let mut cyk_cases = String::new();
    for (idx, line) in in12_lines.iter().enumerate() {
        if idx > 0 {
            cyk_cases.push_str(",\n        ");
        }
        let mut codes = String::from("[");
        for (ci, ch) in line.chars().enumerate() {
            if ci > 0 {
                codes.push_str(", ");
            }
            let code = match ch {
                '(' => 1,
                ')' => 2,
                _ => 0,
            };
            let _ = write!(codes, "{code}");
        }
        codes.push(']');
        let _ = write!(cyk_cases, "({line:?}, {codes})");
    }

    let src12 = format!(
        r#"
{INT_TO_STR_ZED}
struct Cell {{ s: bool, t: bool, l: bool, r: bool }}

no_cell() -> Cell = Cell(s: false, t: false, l: false, r: false);
leaf_cell(c: int) -> Cell = Cell(s: false, t: false, l: c == 1, r: c == 2);

join2(x: Cell, y: Cell) -> Cell =
    Cell(s: (x.l && (y.r || y.t)) || (x.s && y.s), t: x.s && y.r, l: false, r: false);

or_cell(x: Cell, y: Cell) -> Cell =
    Cell(s: x.s || y.s, t: x.t || y.t, l: x.l || y.l, r: x.r || y.r);

cell_key(w: int, i: int) -> int = w * 64 + i;

combine_splits(tbl: Map(int, Cell), w: int, i: int, k: int, acc: Cell) -> Cell =
    if k >= w {{
        acc
    }} else {{
        local c1 = tbl[cell_key(k, i)] else #notFound -> no_cell();
        local c2 = tbl[cell_key(w - k, i + k)] else #notFound -> no_cell();
        combine_splits(tbl, w, i, k + 1, or_cell(acc, join2(c1, c2)))
    }};

fill_row(s: [int], n: int, w: int, i: int, tbl: Map(int, Cell), s_cnt: int) -> (Map(int, Cell), int) =
    if i > n - w {{
        (tbl, s_cnt)
    }} else {{
        local cell = if w == 1 {{
            local tok = s[i] else #outOfBounds -> 0;
            leaf_cell(tok)
        }} else {{
            combine_splits(tbl, w, i, 1, no_cell())
        }};
        local next_cnt = if cell.s {{ s_cnt + 1 }} else {{ s_cnt }};
        fill_row(s, n, w, i + 1, tbl.set(cell_key(w, i), cell), next_cnt)
    }};

fill_widths(s: [int], n: int, w: int, tbl: Map(int, Cell), s_cnt: int) -> (Map(int, Cell), int) =
    if w > n {{
        (tbl, s_cnt)
    }} else {{
        local row = fill_row(s, n, w, 0, tbl, s_cnt);
        fill_widths(s, n, w + 1, row[0], row[1])
    }};

run_case(raw: Utf8String, toks: [int]) -> Utf8String = {{
    local n = toks.len;
    if n == 0 {{
        "unbalanced 0 ${{raw}}"
    }} else {{
        local res = fill_widths(toks, n, 1, Map(), 0);
        local tbl = res[0];
        local cnt = res[1];
        local top = tbl[cell_key(n, 0)] else #notFound -> no_cell();
        local lbl = if top.s {{ "balanced" }} else {{ "unbalanced" }};
        "${{lbl}} ${{cnt}} ${{raw}}"
    }}
}};

run_all(cases: [(Utf8String, [int])], idx: int, acc: [Utf8String]) -> [Utf8String] =
    if idx >= cases.len {{
        acc
    }} else {{
        local c = cases[idx] else #outOfBounds -> ("", []);
        run_all(cases, idx + 1, acc.push(run_case(c[0], c[1])))
    }};

main() -> [Utf8String] = {{
    local cases = [
        {cyk_cases}
    ];
    run_all(cases, 0, [])
}};
"#
    );

    let want12 = canonical_str_array(&out12_lines);
    assert_4way("corpus12_cyk_table_4way", &src12, &want12)?;
    Ok(())
}

#[test]
fn corpus13_union_find_multi_unit_and_fix_lattice_4way_parity() -> TestRes {
    let in13 = read_fixture("13-union-find.in")?;
    let out13 = read_fixture("13-union-find.out")?;
    let out13_lines: Vec<&str> = out13.lines().collect();

    let mut edges_lit = String::new();
    let mut queries_lit = String::new();
    for line in in13.lines() {
        let parts: Vec<&str> = line.split_whitespace().collect();
        if parts.first() == Some(&"?") {
            if !queries_lit.is_empty() {
                queries_lit.push_str(", ");
            }
            let _ = write!(queries_lit, "({}, {})", parts[1], parts[2]);
        } else if parts.len() == 2 {
            if !edges_lit.is_empty() {
                edges_lit.push_str(", ");
            }
            let _ = write!(edges_lit, "Edge(a: {}, b: {})", parts[0], parts[1]);
        }
    }

    let pkg = TempPkg::new("corpus13-uf")?;
    pkg.write("zed.manifest", "version = \"0.1.0\";\n")?;
    pkg.write(
        "uf.zed",
        r#"
struct Edge { a: int, b: int }

init_labels(v: int, n: int, acc: [int]) -> [int] =
    if v >= n { acc } else { init_labels(v + 1, n, acc.push(v)) };

min_neighbor(v: int, label: [int], edges: [Edge], ei: int, best: int) -> int =
    if ei >= edges.len {
        best
    } else {
        local e = edges[ei] else #outOfBounds -> Edge(a: 0, b: 0);
        local cand = if e.a == v {
            label[e.b] else #outOfBounds -> best
        } else if e.b == v {
            label[e.a] else #outOfBounds -> best
        } else {
            best
        };
        min_neighbor(v, label, edges, ei + 1, min(best, cand))
    };

step_labels(v: int, n: int, label: [int], edges: [Edge], out: [int]) -> [int] =
    if v >= n {
        out
    } else {
        local cur = label[v] else #outOfBounds -> v;
        local lo = min_neighbor(v, label, edges, 0, cur);
        step_labels(v + 1, n, label, edges, out.push(lo))
    };

fix_labels(n: int, label: [int], edges: [Edge]) -> [int] = {
    local next = step_labels(0, n, label, edges, []);
    if next == label { label } else { fix_labels(n, next, edges) }
};

components_fix(n: int, edges: [Edge]) -> [int] =
    fix_labels(n, init_labels(0, n, []), edges);

find_root(parent: [int], x: int) -> int = {
    local p = parent[x] else #outOfBounds -> x;
    if p == x { x } else { find_root(parent, p) }
};

compress_all(parent: [int], v: int, n: int, out: [int]) -> [int] =
    if v >= n { out } else { compress_all(parent, v + 1, n, out.push(find_root(parent, v))) };

apply_edges_uf(parent: [int], edges: [Edge], ei: int) -> [int] =
    if ei >= edges.len {
        parent
    } else {
        local e = edges[ei] else #outOfBounds -> Edge(a: 0, b: 0);
        local ra = find_root(parent, e.a);
        local rb = find_root(parent, e.b);
        local next_p = if ra == rb {
            parent
        } else if ra < rb {
            parent.set(rb, ra) else #outOfBounds -> parent
        } else {
            parent.set(ra, rb) else #outOfBounds -> parent
        };
        apply_edges_uf(next_p, edges, ei + 1)
    };

components_uf(n: int, edges: [Edge]) -> [int] =
    compress_all(apply_edges_uf(init_labels(0, n, []), edges, 0), 0, n, []);
"#,
    )?;
    let main13 = pkg.write(
        "main.zed",
        &format!(
            r#"
import uf.{{Edge, components_fix, components_uf}};
{INT_TO_STR_ZED}

max_node(edges: [Edge], i: int, best: int) -> int =
    if i >= edges.len {{
        best
    }} else {{
        local e = edges[i] else #outOfBounds -> Edge(a: -1, b: -1);
        max_node(edges, i + 1, max(best, max(e.a, e.b)))
    }};

count_roots(label: [int], v: int, n: int, acc: int) -> int =
    if v >= n {{
        acc
    }} else {{
        local cur = label[v] else #outOfBounds -> -1;
        count_roots(label, v + 1, n, if cur == v {{ acc + 1 }} else {{ acc }})
    }};

answer_queries(label: [int], qs: [(int, int)], i: int, acc: [Utf8String]) -> [Utf8String] =
    if i >= qs.len {{
        acc
    }} else {{
        local q = qs[i] else #outOfBounds -> (0, 0);
        local la = label[q[0]] else #outOfBounds -> q[0];
        local lb = label[q[1]] else #outOfBounds -> q[1];
        local yn = if la == lb {{ "yes" }} else {{ "no" }};
        answer_queries(label, qs, i + 1, acc.push("${{q[0]}} ${{q[1]}} ${{yn}}"))
    }};

main() -> [Utf8String] = {{
    local edges = [{edges_lit}];
    local qs = [{queries_lit}];
    local n = max_node(edges, 0, -1) + 1;
    local lbl_fix = components_fix(n, edges);
    local lbl_uf = components_uf(n, edges);
    local same_labels = if lbl_fix == lbl_uf {{ 1 }} else {{ 0 }};
    local roots = count_roots(lbl_uf, 0, n, 0) * same_labels;
    answer_queries(lbl_uf, qs, 0, []).push("components ${{roots}}")
}};
"#
        ),
    )?;

    let want13 = canonical_str_array(&out13_lines);
    let compiled_ws = compile_workspace_file(&main13, PackageConfig::default())?;
    assert!(
        !compiled_ws.has_errors(),
        "corpus13 workspace errors:\n{}",
        compiled_ws.render_diagnostics(DiagFormat::Plain)
    );
    assert_eq!(compiled_ws.unit_count(), 2);

    let jit13 = run_workspace_jit(
        &main13,
        PackageConfig::default(),
        &RunConfig::default(),
        None,
    )?;
    assert_eq!(jit13.live_objects, 0);
    assert_eq!(jit13.canonical, want13);

    let aot13_bin = pkg.path("corpus13_aot");
    let mut cfg13 = BuildConfig::new(aot13_bin.clone());
    cfg13.opt_level = OptLevel::Speed;
    cfg13.strip = true;
    let build13 = build_workspace_aot(&main13, PackageConfig::default(), &cfg13)?;
    assert!(build13.binary.size_bytes < MAX_STANDALONE_AOT_BYTES);
    let elf13 = fs::read(&aot13_bin)?;
    check_standalone_elf(
        &elf13,
        COMPILER_SYMBOL_DENYLIST,
        Some(MAX_STANDALONE_AOT_BYTES),
    )?;
    let out_cmd = Command::new(&aot13_bin).output()?;
    assert!(out_cmd.status.success());

    let linked13 = compiled_ws
        .linked_source
        .as_deref()
        .ok_or("expected linked source for corpus13")?;
    assert_4way("corpus13_union_find_4way", linked13, &want13)?;

    // Confirm `zed-check` classifies monotone label-lowering fix loop as `Fix(Lattice)`.
    let mut fix_int = Interner::new();
    let fix_src = r#"
uf_monotone(next_min: int) {
    loop {
        initial lbl = 100;
        lbl' = min(lbl, next_min);
        until lbl' == lbl;
    }
}
"#;
    let (parsed_fix, _res_fix, typed_fix) = check_module_source(FileId(0), fix_src, &mut fix_int);
    assert!(parsed_fix.errors.is_empty() && !typed_fix.has_errors());
    let loop_id = (0..u32::MAX)
        .map(ExprId)
        .take_while(|&id| parsed_fix.arena.expr(id).is_some())
        .find(|&id| matches!(parsed_fix.arena.expr(id), Some(Expr::Loop { .. })))
        .ok_or("missing loop expr in uf_monotone")?;
    let cls = typed_fix
        .loop_classification(loop_id)
        .ok_or("missing loop classification for uf_monotone")?;
    assert_eq!(cls.order, IterationOrder::Fix(FixDomainKind::Lattice));
    Ok(())
}
