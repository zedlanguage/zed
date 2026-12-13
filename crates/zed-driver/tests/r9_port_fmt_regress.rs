//! Regression tests for P24 Pure-Zed formatter (`format.zed` & `format/doc.zed`):
//! - `P0-1`: fail-closed `fmt_err_comment_loss()` when formatting would drop an interior comment;
//! - `P0-2`: unbounded `fmt_parse_module` handling `> 4096` declarations without truncation
//!   and rejecting trailing unparsed tokens;
//! - `P1-16`: parenthesizing `if` operands inside binary expressions (`1 + (if a { 2 } else { 3 })`);
//! - `P1-7`: unbounded `fdoc_render` / `fdoc_fits` handling `> 262,144` doc steps cleanly.

#![forbid(unsafe_code)]

use std::error::Error;
use std::fs;
use std::path::PathBuf;

use zed_codegen::{AtomTable, JitConfig, JitModule, OptLevel};
use zed_driver::{CompileConfig, DiagFormat, compile_source_with_mode};
use zed_rt::{DEFAULT_STACK_LIMIT, ObjTag, OwnedWord, RtContext, Word};
use zed_syntax::SyntaxMode;

type TestRes = Result<(), Box<dyn Error>>;

fn load_zed(rel: &str) -> Result<String, Box<dyn Error>> {
    let p = PathBuf::from(env!("CARGO_MANIFEST_DIR"))
        .join("../..")
        .join(rel);
    Ok(fs::read_to_string(p)?)
}

fn strip_main(src: &str) -> String {
    match src.rfind("\nmain(") {
        Some(idx) => src[..idx].to_owned(),
        None => src.to_owned(),
    }
}

struct JitLib {
    jit: JitModule,
    interner: zed_intern::Interner,
}

impl JitLib {
    fn compile(tag: &str, src: &str) -> Result<Self, Box<dyn Error>> {
        let mut unit =
            compile_source_with_mode(tag, src, CompileConfig::default(), SyntaxMode::DotAssign)?;
        assert!(
            !unit.has_errors(),
            "{tag} compile errors:\n{}",
            unit.render_diagnostics(DiagFormat::Plain)
        );
        let elab = unit.elaborated().ok_or("missing elaborated")?;
        let module = elab.module.clone();
        let rc_plan = elab.rc_plan.clone();
        let atoms = AtomTable::from_interner(&mut unit.interner);
        let jit = JitModule::compile(
            &module,
            &rc_plan,
            JitConfig {
                atoms,
                opt_level: OptLevel::Speed,
                enable_proof_opts: true,
            },
        )?;
        Ok(Self {
            jit,
            interner: unit.interner,
        })
    }

    fn call_ints(
        &self,
        ctx: &mut RtContext,
        name: &str,
        args: &[&OwnedWord],
    ) -> Result<Vec<i64>, Box<dyn Error>> {
        let sym = self
            .interner
            .get(name)
            .ok_or_else(|| format!("missing `{name}`"))?;
        let out = self.jit.call_by_name_owned(sym, ctx, args)?;
        let items = match ctx.heap.inspect_obj_tag(out.as_ref(&ctx.heap)?)? {
            ObjTag::Array => ctx.heap.inspect_array_items(out.as_ref(&ctx.heap)?)?,
            ObjTag::PVecRoot | ObjTag::FlatI64 | ObjTag::FlatF64 => {
                ctx.heap.inspect_pvec_items(out.as_ref(&ctx.heap)?)?
            }
            ObjTag::PamSeq => ctx.heap.inspect_pam_seq_items(out.as_ref(&ctx.heap)?)?,
            other => return Err(format!("expected list, got {other:?}").into()),
        };
        let vals: Result<Vec<i64>, Box<dyn Error>> = items
            .into_iter()
            .map(|w| w.as_int().ok_or_else(|| "non-int".into()))
            .collect();
        ctx.heap.release(out)?;
        vals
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

#[test]
fn p0_1_comment_loss_and_p1_16_if_paren_and_p0_2_unbounded_decls() -> TestRes {
    let driver = format!(
        "{}\n{}\n",
        strip_main(&load_zed("zed/bootstrap_full/compiler/format.zed")?),
        r#"
run_fmt_status(src: Vec(int)) -> Vec(int) = {
    r = fmt_format_canonical(src);
    [r.status, r.changed, r.out.len]
};
run_fmt_out(src: Vec(int)) -> Vec(int) = {
    r = fmt_format_canonical(src);
    r.out
};
run_parse_decls(src: Vec(int)) -> Vec(int) = {
    a = fmt_parse_module(src);
    [a.err, a.decls.len]
};
main() -> int = 0;
"#
    );
    let lib = JitLib::compile("r9_port_fmt_regress.zed", &driver)?;
    let mut ctx = RtContext::new(DEFAULT_STACK_LIMIT);

    // P0-1: interior comment inside a decl MUST fail closed with fmt_err_comment_loss() == 4!
    let with_cmt = alloc_bytes(&mut ctx, b"f(x: int) -> int = x /* keep */ + 1;\n")?;
    let st_cmt = lib.call_ints(&mut ctx, "run_fmt_status", &[&with_cmt])?;
    ctx.heap.release(with_cmt)?;
    assert_eq!(
        st_cmt[0], 4,
        "interior comment must fail closed with status 4"
    );

    // P0-1 control: leading comment before decl is preserved cleanly (status 0).
    let lead_cmt = alloc_bytes(&mut ctx, b"// top\nf(x: int) -> int = x + 1;\n")?;
    let st_lead = lib.call_ints(&mut ctx, "run_fmt_status", &[&lead_cmt])?;
    ctx.heap.release(lead_cmt)?;
    assert_eq!(st_lead[0], 0, "leading comment must preserve cleanly");

    // P1-16: `if` expression as binary operand must be parenthesized so AST re-parses identically!
    let if_src = alloc_bytes(
        &mut ctx,
        b"f(a: bool) -> int = 1 + (if a { 2 } else { 3 });\n",
    )?;
    let st_if = lib.call_ints(&mut ctx, "run_fmt_status", &[&if_src])?;
    let out_if_i = lib.call_ints(&mut ctx, "run_fmt_out", &[&if_src])?;
    ctx.heap.release(if_src)?;
    let out_if: Vec<u8> = out_if_i.into_iter().map(|v| v as u8).collect();
    let out_if_str = String::from_utf8(out_if)?;
    assert_eq!(st_if[0], 0, "P1-16 if-in-binary must format cleanly");
    assert!(
        out_if_str.contains("(if "),
        "P1-16 formatted output must parenthesize `if` operand: {out_if_str}"
    );

    // P0-2: 4,200 declarations (> old 4096 cap!) must parse & format completely without truncation!
    let mut big = Vec::with_capacity(4_200 * 14);
    for _ in 0..4_200 {
        big.extend_from_slice(b"f() -> int = 1;\n");
    }
    let big_w = alloc_bytes(&mut ctx, &big)?;
    let parsed_big = lib.call_ints(&mut ctx, "run_parse_decls", &[&big_w])?;
    let st_big = lib.call_ints(&mut ctx, "run_fmt_status", &[&big_w])?;
    ctx.heap.release(big_w)?;
    assert_eq!(parsed_big, vec![0, 4_200], "must parse all 4,200 decls");
    assert_eq!(st_big[0], 0, "must format all 4,200 decls");

    // P0-2 negative: trailing unparsed junk must fail closed with parse error!
    let junk = alloc_bytes(&mut ctx, b"f() -> int = 1;\n)\n")?;
    let parsed_junk = lib.call_ints(&mut ctx, "run_parse_decls", &[&junk])?;
    ctx.heap.release(junk)?;
    assert_ne!(parsed_junk[0], 0, "trailing token must fail parse");
    assert_eq!(ctx.heap.live_objects(), 0);
    Ok(())
}

#[test]
fn p1_7_unbounded_fdoc_render_beyond_262144_steps() -> TestRes {
    let driver = format!(
        "{}\n{}\n",
        strip_main(&load_zed("zed/bootstrap_full/compiler/format/doc.zed")?),
        r#"
run_large_doc(n: int) -> Vec(int) = {
    a0 = fdoc_new_arena();
    tx = fdoc_text_bytes(a0, [97, 98]);
    built = loop i {
        initial .items: Vec(int) = [];
        while i < n;
        items' = items.push(tx.id).push(fdoc_hardline_id());
    };
    cat = fdoc_concat(tx.arena, built.items);
    out = fdoc_render(cat.arena, cat.id, 80);
    [out.len, out[out.len - 1] else #outOfBounds -> -1]
};
main() -> int = 0;
"#
    );
    let lib = JitLib::compile("r9_port_fdoc_regress.zed", &driver)?;
    let mut ctx = RtContext::new(DEFAULT_STACK_LIMIT);
    // 140,000 items * 2 docs = 280,000 render steps (> old 262,144 silent truncation cap!).
    let n_w = OwnedWord::from_scalar(Word::int(140_000))?;
    let res = lib.call_ints(&mut ctx, "run_large_doc", &[&n_w])?;
    assert_eq!(
        res,
        vec![140_000 * 3, 10],
        "fdoc_render must not silently truncate beyond 262,144 steps"
    );
    assert_eq!(ctx.heap.live_objects(), 0);
    Ok(())
}
