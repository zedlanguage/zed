//! Regression verification suite for `docs/site/tests/doc_verify.zed` (`P19` W4):
//! Proves via 4-way `< 1 MB` stripped AOT ELF parity that:
//! 1. `dv_verify_profile_commutation` enforces `observed_cutoffs` (`[0,2,2,2]` -> `0`,
//!    tampered `[0,0,0,0]` / `[2,2,2,2]` -> `-8`, `NEW-P1-1`);
//! 2. `dv_verify_directives` fails closed on empty `expected` strings (`P1-4`);
//! 3. Real `toc.json` vs `pages/*.json` directives pass (`failed == 0`), while mutating
//!    a single source fails closed (`failed == 1`, `P1-4`).

#![forbid(unsafe_code)]

use std::collections::BTreeMap;
use std::error::Error;
use std::fs;
use std::path::{Path, PathBuf};
use std::process::Command;
use std::sync::atomic::{AtomicU64, Ordering};

use zed_codegen::ffi_call::{extract_elf_rpaths, extract_elf_symbol_records};
use zed_codegen::{
    AotConfig, AotOutputMode, COMPILER_SYMBOL_DENYLIST, LinkConfig, OptLevel, emit_module_object,
    link_executable,
};
use zed_driver::{
    CompileConfig, DiagFormat, MAX_STANDALONE_AOT_BYTES, OracleConfig, compile_source,
    inspect_elf64, verify_differential,
};

type TestRes = Result<(), Box<dyn Error>>;
static TMP_SEQ: AtomicU64 = AtomicU64::new(0);

struct TempDirGuard(PathBuf);
impl TempDirGuard {
    fn new(tag: &str) -> Result<Self, Box<dyn Error>> {
        let dir = std::env::temp_dir().join(format!(
            "zed_r9_dv_reg_{tag}_{}_{}",
            std::process::id(),
            TMP_SEQ.fetch_add(1, Ordering::Relaxed)
        ));
        fs::create_dir_all(&dir)?;
        Ok(Self(fs::canonicalize(&dir)?))
    }
    fn path(&self) -> &Path {
        &self.0
    }
}
impl Drop for TempDirGuard {
    fn drop(&mut self) {
        let _ = fs::remove_dir_all(&self.0);
    }
}

fn repo_root() -> PathBuf {
    PathBuf::from(env!("CARGO_MANIFEST_DIR")).join("../..")
}

fn strip_main_decl(src: &str) -> String {
    match src.find("\nmain() ->") {
        Some(idx) => src[..idx].to_owned(),
        None => src.to_owned(),
    }
}

fn escape_zed_str(s: &str) -> String {
    let mut out = String::with_capacity(s.len() + 2);
    out.push('"');
    for ch in s.chars() {
        match ch {
            '\\' => out.push_str("\\\\"),
            '"' => out.push_str("\\\""),
            '\n' => out.push_str("\\n"),
            '\r' => out.push_str("\\r"),
            '\t' => out.push_str("\\t"),
            c => out.push(c),
        }
    }
    out.push('"');
    out
}

fn zed_str_vec(xs: &[String]) -> String {
    let parts: Vec<String> = xs.iter().map(|s| escape_zed_str(s)).collect();
    format!("[{}]", parts.join(", "))
}

fn verify_4way_and_elf(tag: &str, src: &str, expected: &str) -> TestRes {
    let unit = compile_source(&format!("{tag}.zed"), src, CompileConfig::default())?;
    assert!(
        !unit.has_errors(),
        "[{tag}] {}",
        unit.render_diagnostics(DiagFormat::Plain)
    );
    let rep = verify_differential(tag, src, &OracleConfig::default())?;
    assert!(
        rep.kernel_canonical == expected
            && rep.jit_pre_pe_canonical == expected
            && rep.jit_post_pe_canonical == expected
            && rep.aot_canonical == expected
            && rep.max_check_executions <= 1
            && rep.aot_size_bytes < MAX_STANDALONE_AOT_BYTES
    );
    let res = unit.residual().ok_or("missing residual")?;
    let obj = emit_module_object(
        &res.residual_module,
        &res.residual_rc_plan,
        None,
        Some(&unit.interner),
        &AotConfig {
            atoms: unit.atoms,
            opt_level: OptLevel::Speed,
            output_mode: AotOutputMode::PrintResult,
            emit_dwarf: false,
            ..AotConfig::default()
        },
    )?;
    assert!(
        !extract_elf_symbol_records(&obj.bytes)?.is_empty()
            && extract_elf_rpaths(&obj.bytes)?.is_empty()
    );
    let tmp = TempDirGuard::new(tag)?;
    let mut lcfg = LinkConfig::new(tmp.path().join(tag));
    lcfg.strip = true;
    let linked = link_executable(&obj, &lcfg)?;
    assert!(linked.size_bytes < MAX_STANDALONE_AOT_BYTES);
    let elf = fs::read(&linked.path)?;
    let info = inspect_elf64(&elf)?;
    for sym in info
        .defined
        .iter()
        .map(|s| s.name.as_str())
        .chain(info.undefined.iter().map(String::as_str))
    {
        let low = sym.to_ascii_lowercase();
        for bad in COMPILER_SYMBOL_DENYLIST {
            assert!(!low.contains(bad), "[{tag}] leaked compiler symbol `{sym}`");
        }
    }
    assert!(extract_elf_rpaths(&elf)?.is_empty());
    let out = Command::new(&linked.path).output()?;
    assert!(out.status.success() && String::from_utf8(out.stdout)?.trim() == expected);
    Ok(())
}

// Minimal iterative JSON reader for loading real `toc.json` and `pages/*.json`.
enum JVal {
    Other,
    Str(String),
    Arr(Vec<JVal>),
    Obj(BTreeMap<String, JVal>),
}
enum JFrame {
    Arr(Vec<JVal>),
    Obj(BTreeMap<String, JVal>, String),
}
fn json_skip_ws(b: &[u8], p: &mut usize) {
    while matches!(b.get(*p), Some(b' ' | b'\n' | b'\r' | b'\t')) {
        *p += 1;
    }
}

fn json_read_str(b: &[u8], p: &mut usize) -> Result<String, String> {
    if b.get(*p) != Some(&b'"') {
        return Err(format!("expected quote at {}", *p));
    }
    *p += 1;
    let mut s = String::new();
    while let Some(&c) = b.get(*p) {
        *p += 1;
        if c == b'"' {
            return Ok(s);
        }
        if c == b'\\' {
            let e = *b.get(*p).ok_or("eof esc")?;
            *p += 1;
            match e {
                b'"' => s.push('"'),
                b'\\' => s.push('\\'),
                b'/' => s.push('/'),
                b'n' => s.push('\n'),
                b'r' => s.push('\r'),
                b't' => s.push('\t'),
                b'u' => {
                    let hs = std::str::from_utf8(b.get(*p..*p + 4).ok_or("short u")?)
                        .map_err(|e| e.to_string())?;
                    let cp = u32::from_str_radix(hs, 16).map_err(|e| e.to_string())?;
                    *p += 4;
                    s.push(char::from_u32(cp).ok_or("bad scalar")?);
                }
                _ => return Err("bad esc".to_owned()),
            }
        } else {
            let st = *p - 1;
            let ch = std::str::from_utf8(&b[st..])
                .map_err(|e| e.to_string())?
                .chars()
                .next()
                .ok_or("utf8")?;
            s.push(ch);
            *p = st + ch.len_utf8();
        }
    }
    Err("unterminated str".to_owned())
}

fn json_unwind_stack(
    b: &[u8],
    p: &mut usize,
    stack: &mut Vec<JFrame>,
    mut cur: JVal,
) -> Result<Option<JVal>, String> {
    loop {
        match stack.pop() {
            None => return Ok(Some(cur)),
            Some(JFrame::Arr(mut xs)) => {
                xs.push(cur);
                json_skip_ws(b, p);
                if b.get(*p) == Some(&b',') {
                    *p += 1;
                    stack.push(JFrame::Arr(xs));
                    return Ok(None);
                }
                if b.get(*p) != Some(&b']') {
                    return Err("bad arr".to_owned());
                }
                *p += 1;
                cur = JVal::Arr(xs);
            }
            Some(JFrame::Obj(mut mp, k)) => {
                mp.insert(k, cur);
                json_skip_ws(b, p);
                if b.get(*p) == Some(&b',') {
                    *p += 1;
                    json_skip_ws(b, p);
                    let nk = json_read_str(b, p)?;
                    json_skip_ws(b, p);
                    if b.get(*p) != Some(&b':') {
                        return Err("expected :".to_owned());
                    }
                    *p += 1;
                    stack.push(JFrame::Obj(mp, nk));
                    return Ok(None);
                }
                if b.get(*p) != Some(&b'}') {
                    return Err("bad obj".to_owned());
                }
                *p += 1;
                cur = JVal::Obj(mp);
            }
        }
    }
}

fn parse_json(src: &str) -> Result<JVal, String> {
    let b = src.as_bytes();
    let (mut p, mut stack) = (0usize, Vec::new());
    loop {
        json_skip_ws(b, &mut p);
        let cur = match b.get(p) {
            Some(&b'[') => {
                p += 1;
                json_skip_ws(b, &mut p);
                if b.get(p) == Some(&b']') {
                    p += 1;
                    JVal::Arr(Vec::new())
                } else {
                    stack.push(JFrame::Arr(Vec::new()));
                    continue;
                }
            }
            Some(&b'{') => {
                p += 1;
                json_skip_ws(b, &mut p);
                if b.get(p) == Some(&b'}') {
                    p += 1;
                    JVal::Obj(BTreeMap::new())
                } else {
                    let k = json_read_str(b, &mut p)?;
                    json_skip_ws(b, &mut p);
                    if b.get(p) != Some(&b':') {
                        return Err("expected :".to_owned());
                    }
                    p += 1;
                    stack.push(JFrame::Obj(BTreeMap::new(), k));
                    continue;
                }
            }
            Some(&b'"') => JVal::Str(json_read_str(b, &mut p)?),
            Some(&b't') if b[p..].starts_with(b"true") => {
                p += 4;
                JVal::Other
            }
            Some(&b'f') if b[p..].starts_with(b"false") => {
                p += 5;
                JVal::Other
            }
            Some(&b'n') if b[p..].starts_with(b"null") => {
                p += 4;
                JVal::Other
            }
            Some(b'-' | b'0'..=b'9') => {
                while matches!(
                    b.get(p),
                    Some(b'-' | b'+' | b'.' | b'e' | b'E' | b'0'..=b'9')
                ) {
                    p += 1;
                }
                JVal::Other
            }
            _ => return Err(format!("bad json at {p}")),
        };
        if let Some(done) = json_unwind_stack(b, &mut p, &mut stack, cur)? {
            return Ok(done);
        }
    }
}

fn j_field<'a>(v: &'a JVal, k: &str) -> Result<&'a JVal, Box<dyn Error>> {
    match v {
        JVal::Obj(m) => m.get(k).ok_or_else(|| format!("missing {k}").into()),
        _ => Err("not obj".into()),
    }
}
fn j_str(v: &JVal) -> Result<&str, Box<dyn Error>> {
    match v {
        JVal::Str(s) => Ok(s.as_str()),
        _ => Err("not str".into()),
    }
}
fn j_arr(v: &JVal) -> Result<&[JVal], Box<dyn Error>> {
    match v {
        JVal::Arr(a) => Ok(a.as_slice()),
        _ => Err("not arr".into()),
    }
}

#[test]
fn doc_verify_observed_cutoffs_and_empty_expected_4way_elf() -> TestRes {
    let dv_lib = strip_main_decl(&fs::read_to_string(
        repo_root().join("docs/site/tests/doc_verify.zed"),
    )?);
    let src = format!(
        r#"{dv_lib}

main() -> (int, int, int, int) = {{
    local waves = [42, 45, 73, 79, 12];
    local outs = [
        767, 767, 800, 800, 752,
        767, 767, 800, 800, 752,
        767, 767, 800, 800, 752,
        767, 767, 800, 800, 752,
    ];
    local ok = dv_verify_profile_commutation(waves, outs, 0, [0, 2, 2, 2]);
    local bad0 = dv_verify_profile_commutation(waves, outs, 0, [0, 0, 0, 0]);
    local bad2 = dv_verify_profile_commutation(waves, outs, 0, [2, 2, 2, 2]);
    local emp = dv_verify_directives(["a"], ["sigA"], ["srcA"], [1], ["int"], [2], ["a"], [""], [""], [1]);
    (ok.status, bad0.status, bad2.status, emp.failed)
}};
"#
    );
    verify_4way_and_elf(
        "r9_dv_reg_cutoffs_emp",
        &src,
        "tuple:(int:0,int:-8,int:-8,int:1)",
    )
}

struct DirectiveInputs {
    d_names: Vec<String>,
    d_sigs: Vec<String>,
    d_srcs: Vec<String>,
    d_pub: Vec<String>,
    k_kinds: Vec<String>,
    k_tgts: Vec<String>,
    k_exps: Vec<String>,
    k_acts: Vec<String>,
    k_flgs: Vec<String>,
}

fn collect_toc_vs_page_directives(site: &Path) -> Result<DirectiveInputs, Box<dyn Error>> {
    let toc = parse_json(&fs::read_to_string(site.join("toc.json"))?)?;
    let mut out = DirectiveInputs {
        d_names: Vec::new(),
        d_sigs: Vec::new(),
        d_srcs: Vec::new(),
        d_pub: Vec::new(),
        k_kinds: Vec::new(),
        k_tgts: Vec::new(),
        k_exps: Vec::new(),
        k_acts: Vec::new(),
        k_flgs: Vec::new(),
    };
    for tier in j_arr(j_field(&toc, "tiers")?)? {
        for topic in j_arr(j_field(tier, "topics")?)? {
            let id = j_str(j_field(topic, "id")?)?.to_owned();
            let tex = j_field(topic, "example")?;
            let t_code = j_str(j_field(tex, "code")?)?.to_owned();
            let t_out = j_str(j_field(tex, "expectedOutput")?)?.to_owned();
            let t_sig = j_arr(j_field(tex, "expectedTypes")?)?
                .first()
                .and_then(|v| j_str(v).ok())
                .unwrap_or("")
                .to_owned();
            let page = parse_json(&fs::read_to_string(site.join(format!("pages/{id}.json")))?)?;
            let pex = &j_arr(j_field(&page, "examples")?)?[0];
            let p_code = j_str(j_field(pex, "code")?)?.to_owned();
            let p_out = j_str(j_field(pex, "expectedOutput")?)?.to_owned();
            let p_sig = j_arr(j_field(pex, "expectedTypes")?)?
                .first()
                .and_then(|v| j_str(v).ok())
                .unwrap_or("")
                .to_owned();

            out.d_names.push(id.clone());
            out.d_sigs.push(p_sig);
            out.d_srcs.push(p_code);
            out.d_pub.push("1".to_owned());
            for (kind, exp, act) in [
                (2, t_sig, String::new()),
                (3, t_code, String::new()),
                (4, p_out, t_out),
            ] {
                out.k_kinds.push(kind.to_string());
                out.k_tgts.push(id.clone());
                out.k_exps.push(exp);
                out.k_acts.push(act);
                out.k_flgs.push("1".to_owned());
            }
        }
    }
    Ok(out)
}

#[test]
fn doc_verify_real_toc_vs_pages_directives_4way_elf() -> TestRes {
    let site = repo_root().join("docs/site");
    let dv_lib = strip_main_decl(&fs::read_to_string(site.join("tests/doc_verify.zed"))?);
    let inp = collect_toc_vs_page_directives(&site)?;
    let mut bad_exps = inp.k_exps.clone();
    bad_exps[1].push('x');

    let src = format!(
        r#"{dv_lib}

main() -> (int, int) = {{
    local dn = {dn};
    local ds = {ds};
    local dc = {dc};
    local dp = [{dp}];
    local kt = ["int"];
    local dk = [{dk}];
    local dt = {dt};
    local da = {da};
    local df = [{df}];
    local ok = dv_verify_directives(dn, ds, dc, dp, kt, dk, dt, {de}, da, df);
    local bad = dv_verify_directives(dn, ds, dc, dp, kt, dk, dt, {be}, da, df);
    (ok.failed, bad.failed)
}};
"#,
        dn = zed_str_vec(&inp.d_names),
        ds = zed_str_vec(&inp.d_sigs),
        dc = zed_str_vec(&inp.d_srcs),
        dp = inp.d_pub.join(", "),
        dk = inp.k_kinds.join(", "),
        dt = zed_str_vec(&inp.k_tgts),
        de = zed_str_vec(&inp.k_exps),
        be = zed_str_vec(&bad_exps),
        da = zed_str_vec(&inp.k_acts),
        df = inp.k_flgs.join(", "),
    );
    verify_4way_and_elf("r9_dv_reg_real_toc_pages", &src, "tuple:(int:0,int:1)")
}
