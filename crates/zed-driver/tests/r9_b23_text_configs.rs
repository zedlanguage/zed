//! PB23 W5 `#1077` regressions for `text_configs.zed`, `toml.zed`, and `csv_tsv.zed`:
//! - `NEW-P0-2` / `NEW-P1-2`: deterministic 31-bit `tc_mix` hash-collision pair `A`/`B`
//!   must not alias in TOML keys or YAML anchors;
//! - `NEW-P1-7`: TOML 1.0 canonical quoted/dotted keys, strict value rejection, multi-line
//!   `"""` strings (`s == "x\n"`), and multi-line `[...]` arrays;
//! - `NEW-P1-5`: CSV/TSV `mode < 2 && sep != 9` rejected with `#invalidConfig`;
//! - `NEW-P1-1`: RFC 3629 §4 UTF-8 validation across YAML, TOML, NDJSON, and INI.

#![forbid(unsafe_code)]

use std::collections::HashMap;
use std::error::Error;
use std::fs;
use std::path::PathBuf;

use zed_codegen::{AtomTable, JitConfig, JitModule, OptLevel};
use zed_driver::format_word_surface;
use zed_intern::Interner;
use zed_rt::{DEFAULT_STACK_LIMIT, ObjTag, OwnedWord, RtContext, Word};
use zed_span::FileId;
use zed_stage::{StageLimits, compile_unit_interleaved_with_mode};
use zed_syntax::SyntaxMode;

type TestRes = Result<(), Box<dyn Error>>;

struct Lib {
    jit: JitModule,
    interner: Interner,
}

impl Lib {
    fn compile(rel: &str) -> Result<Self, Box<dyn Error>> {
        let p = PathBuf::from(env!("CARGO_MANIFEST_DIR"))
            .join("../../zed/lib")
            .join(rel);
        let raw = fs::read_to_string(&p)?;
        let src = if raw.starts_with("import ") || raw.contains("\nimport ") {
            let pkg = zed_driver::PackageConfig {
                syntax_mode: SyntaxMode::DotAssign,
                ..zed_driver::PackageConfig::default()
            };
            let ws = zed_driver::load_workspace_from_file(&p, &pkg)?;
            assert!(!ws.has_errors(), "{:?}", ws.diagnostics);
            zed_driver::link_workspace_to_source(&ws)
        } else {
            raw
        };
        let mut interner = Interner::new();
        let staged = compile_unit_interleaved_with_mode(
            FileId(0),
            &src,
            zed_check::intrinsics::IntrinsicCheckConfig::default(),
            &mut interner,
            StageLimits::default(),
            SyntaxMode::DotAssign,
        )?;
        assert!(staged.parsed.errors.is_empty() && staged.resolved.errors.is_empty());
        assert!(!staged.typed.has_errors(), "{:?}", staged.typed.diags);
        let elab = staged.elaborated.as_ref().ok_or("missing elaborated")?;
        let atoms = AtomTable::from_interner(&mut interner);
        let jit = JitModule::compile(
            &elab.module,
            &elab.rc_plan,
            JitConfig {
                atoms,
                opt_level: OptLevel::Speed,
                ..JitConfig::default()
            },
        )?;
        Ok(Self { jit, interner })
    }

    fn call(
        &self,
        ctx: &mut RtContext,
        name: &str,
        args: &[&OwnedWord],
    ) -> Result<OwnedWord, Box<dyn Error>> {
        let sym = self
            .interner
            .get(name)
            .ok_or_else(|| format!("missing `{name}`"))?;
        Ok(self.jit.call_by_name_owned(sym, ctx, args)?)
    }

    fn surface_bytes(
        &self,
        ctx: &mut RtContext,
        name: &str,
        raw: &[u8],
        extra: &[&OwnedWord],
    ) -> Result<String, Box<dyn Error>> {
        let bw = alloc_bytes(ctx, raw)?;
        let mut args = Vec::with_capacity(1 + extra.len());
        args.push(&bw);
        args.extend_from_slice(extra);
        let out = self.call(ctx, name, &args)?;
        let s = format_word_surface(ctx, out.as_ref(&ctx.heap)?, &self.interner);
        ctx.heap.release(out)?;
        ctx.heap.release(bw)?;
        Ok(s)
    }
}

fn alloc_bytes(ctx: &mut RtContext, bs: &[u8]) -> Result<OwnedWord, Box<dyn Error>> {
    let mut elems = Vec::with_capacity(bs.len());
    for &b in bs {
        elems.push(OwnedWord::from_scalar(Word::int(i64::from(b)))?);
    }
    let refs: Vec<&OwnedWord> = elems.iter().collect();
    let arr = ctx.heap.alloc_array_owned(&refs)?;
    for w in elems {
        ctx.heap.release(w)?;
    }
    Ok(arr)
}

fn field_i64(surface: &str, key: &str) -> Result<i64, Box<dyn Error>> {
    let needle = format!("{key}: ");
    let start = surface
        .find(&needle)
        .ok_or_else(|| format!("missing `{key}` in `{surface}`"))?
        + needle.len();
    let rest = &surface[start..];
    let end = rest
        .find(|c: char| !c.is_ascii_digit() && c != '-')
        .unwrap_or(rest.len());
    Ok(rest[..end].parse::<i64>()?)
}

fn tc_mix(h: i128, x: i128) -> i128 {
    let r = (h * 1_315_423_911 + x * 2_654_435_761 + 17) % 2_147_483_647;
    if r < 0 { r + 2_147_483_647 } else { r }
}

fn tc_hash_bytes(bs: &[u8]) -> i128 {
    let mut h = 2_166_136_261i128;
    for &b in bs {
        h = tc_mix(h, i128::from(b));
    }
    h
}

fn find_tc_mix_collision() -> Result<(String, String), Box<dyn Error>> {
    let mut seen: HashMap<i128, String> = HashMap::with_capacity(262_144);
    for i in 0..350_000u32 {
        let v = i.wrapping_mul(2_654_435_761) ^ (i >> 7);
        let k = format!("a{:06x}", v & 0x00FF_FFFF);
        let h = tc_hash_bytes(k.as_bytes());
        if let Some(prev) = seen.insert(h, k.clone())
            && prev != k
        {
            return Ok((prev, k));
        }
    }
    Err("expected 31-bit tc_mix collision within 350k hex keys".into())
}

fn assert_toml_yaml_utf8(toml: &Lib, tcfg: &Lib, ctx: &mut RtContext) -> TestRes {
    let (d8, d64) = (OwnedWord::int(8), OwnedWord::int(64));
    for bad in [
        &b"\xFF"[..],
        b"\xC0\x80",
        b"\xED\xA0\x80",
        b"\xF4\x90\x80\x80",
    ] {
        let mut t_in = b"s = \"".to_vec();
        t_in.extend_from_slice(bad);
        t_in.extend_from_slice(b"\"\n");
        assert_eq!(
            toml.surface_bytes(ctx, "tcfg_parse_toml", &t_in, &[])?,
            "#tomlSyntaxError"
        );
        let mut y_in = b"a: ".to_vec();
        y_in.extend_from_slice(bad);
        y_in.push(b'\n');
        assert_eq!(
            tcfg.surface_bytes(ctx, "tcfg_parse_yaml_safe", &y_in, &[&d8, &d64])?,
            "#yamlSyntaxError"
        );
    }
    for ok in [&b"\xE2\x82\xAC"[..], b"\xF4\x8F\xBF\xBF"] {
        let mut t_in = b"s = \"".to_vec();
        t_in.extend_from_slice(ok);
        t_in.extend_from_slice(b"\"\n");
        let r = toml.surface_bytes(ctx, "tcfg_parse_toml", &t_in, &[])?;
        assert_eq!(field_i64(&r, "entries")?, 1);
        let mut y_in = b"a: ".to_vec();
        y_in.extend_from_slice(ok);
        y_in.push(b'\n');
        let yr = tcfg.surface_bytes(ctx, "tcfg_parse_yaml_safe", &y_in, &[&d8, &d64])?;
        assert_eq!(field_i64(&yr, "entries")?, 1);
    }
    Ok(())
}

#[test]
fn new_p0_2_new_p1_2_hash_collision_and_new_p1_7_toml10_and_utf8() -> TestRes {
    let (a, b) = find_tc_mix_collision()?;
    assert_ne!(a, b);
    assert_eq!(tc_hash_bytes(a.as_bytes()), tc_hash_bytes(b.as_bytes()));

    let toml = Lib::compile("formats/toml.zed")?;
    let tcfg = Lib::compile("formats/text_configs.zed")?;
    let mut ctx = RtContext::new(DEFAULT_STACK_LIMIT);

    let toml_col = format!("{a} = 1\n{b} = 2\n");
    let ts = toml.surface_bytes(&mut ctx, "tcfg_parse_toml", toml_col.as_bytes(), &[])?;
    assert_eq!(field_i64(&ts, "entries")?, 2, "got {ts}");

    let yaml_col = format!("a: &{a} 1\nb: &{b} [1,2,3]\nc: *{a}\n");
    let (d8, d64) = (OwnedWord::int(8), OwnedWord::int(64));
    let ys = tcfg.surface_bytes(
        &mut ctx,
        "tcfg_parse_yaml_safe",
        yaml_col.as_bytes(),
        &[&d8, &d64],
    )?;
    assert_eq!(field_i64(&ys, "sections")?, 2, "distinct anchors: {ys}");
    assert_eq!(field_i64(&ys, "entries")?, 6, "A=1, B=3, c=1+1: {ys}");

    assert_eq!(
        toml.surface_bytes(&mut ctx, "tcfg_parse_toml", b"\"a\" = 1\na = 2\n", &[])?,
        "#tomlDuplicateKey"
    );
    assert_eq!(
        toml.surface_bytes(&mut ctx, "tcfg_parse_toml", b"a.b = 1\na.b = 2\n", &[])?,
        "#tomlDuplicateKey"
    );
    assert_eq!(
        toml.surface_bytes(&mut ctx, "tcfg_parse_toml", b"a = garbage\n", &[])?,
        "#tomlSyntaxError"
    );
    let ml_str =
        toml.surface_bytes(&mut ctx, "tcfg_parse_toml", b"s = \"\"\"\nx\n\"\"\"\n", &[])?;
    assert_eq!(field_i64(&ml_str, "entries")?, 1);
    assert!(
        ml_str.contains("last_val: [120, 10]"),
        "expected s == \"x\\n\", got {ml_str}"
    );
    let ml_arr = toml.surface_bytes(&mut ctx, "tcfg_parse_toml", b"arr = [\n1,\n2\n]\n", &[])?;
    assert_eq!(field_i64(&ml_arr, "entries")?, 1);
    assert_toml_yaml_utf8(&toml, &tcfg, &mut ctx)?;
    assert_eq!(ctx.heap.live_objects(), 0);
    Ok(())
}

fn take_bytes(ctx: &mut RtContext, w: OwnedWord) -> Result<Vec<u8>, Box<dyn Error>> {
    let items = match ctx.heap.inspect_obj_tag(w.as_ref(&ctx.heap)?)? {
        ObjTag::Array => ctx.heap.inspect_array_items(w.as_ref(&ctx.heap)?)?,
        ObjTag::PVecRoot | ObjTag::FlatI64 | ObjTag::FlatF64 => {
            ctx.heap.inspect_pvec_items(w.as_ref(&ctx.heap)?)?
        }
        ObjTag::PamSeq => ctx.heap.inspect_pam_seq_items(w.as_ref(&ctx.heap)?)?,
        other => return Err(format!("expected list, got {other:?}").into()),
    };
    let out: Vec<u8> = items
        .into_iter()
        .filter_map(|v| v.as_int().and_then(|n| u8::try_from(n).ok()))
        .collect();
    ctx.heap.release(w)?;
    Ok(out)
}

#[test]
fn new_p1_5_csv_tsv_mode_separator_validation() -> TestRes {
    let csv = Lib::compile("formats/csv_tsv.zed")?;
    let mut ctx = RtContext::new(DEFAULT_STACK_LIMIT);
    let (m0, m1, m2, sep_tab, sep_com, crlf_f) = (
        OwnedWord::int(0),
        OwnedWord::int(1),
        OwnedWord::int(2),
        OwnedWord::int(9),
        OwnedWord::int(44),
        OwnedWord::from_scalar(Word::bool(false))?,
    );
    for m in [&m0, &m1] {
        assert_eq!(
            csv.surface_bytes(&mut ctx, "csvt_decode_table", b"a,b\nc,d\n", &[m, &sep_com])?,
            "#invalidConfig"
        );
    }
    let bw_tsv = alloc_bytes(&mut ctx, b"a\tb\nc\td\n")?;
    let tbl = csv.call(&mut ctx, "csvt_decode_table", &[&bw_tsv, &m0, &sep_tab])?;
    ctx.heap.release(bw_tsv)?;
    for m in [&m0, &m1] {
        let bad = csv.call(&mut ctx, "csvt_encode_table", &[&tbl, m, &sep_com, &crlf_f])?;
        assert_eq!(
            format_word_surface(&ctx, bad.as_ref(&ctx.heap)?, &csv.interner),
            "#invalidConfig"
        );
        ctx.heap.release(bad)?;
    }
    let ok_e0 = csv.call(
        &mut ctx,
        "csvt_encode_table",
        &[&tbl, &m0, &sep_tab, &crlf_f],
    )?;
    assert_eq!(take_bytes(&mut ctx, ok_e0)?, b"a\tb\nc\td\n");
    ctx.heap.release(tbl)?;
    let ok_csv = csv.surface_bytes(
        &mut ctx,
        "csvt_decode_table",
        b"a,b\nc,d\n",
        &[&m2, &sep_com],
    )?;
    assert!(ok_csv.contains("row_count: 2"));
    assert_eq!(ctx.heap.live_objects(), 0);
    Ok(())
}
