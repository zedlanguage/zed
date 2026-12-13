//! PB23 W4 `#1077` regressions for `pickle_safe.zed` (`P0-3`) and `json5.zed` (`NEW-P0-1`, `NEW-P1-1`).

#![forbid(unsafe_code)]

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
        assert!(staged.parsed.errors.is_empty());
        assert!(staged.resolved.errors.is_empty());
        assert!(!staged.typed.has_errors());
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

    fn surface(
        &self,
        ctx: &mut RtContext,
        name: &str,
        args: &[&OwnedWord],
    ) -> Result<String, Box<dyn Error>> {
        let w = self.call(ctx, name, args)?;
        let s = format_word_surface(ctx, w.as_ref(&ctx.heap)?, &self.interner);
        ctx.heap.release(w)?;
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

fn take_bytes(ctx: &mut RtContext, w: OwnedWord) -> Result<Vec<u8>, Box<dyn Error>> {
    let items = match ctx.heap.inspect_obj_tag(w.as_ref(&ctx.heap)?)? {
        ObjTag::Array => ctx.heap.inspect_array_items(w.as_ref(&ctx.heap)?)?,
        ObjTag::PVecRoot | ObjTag::FlatI64 | ObjTag::FlatF64 => {
            ctx.heap.inspect_pvec_items(w.as_ref(&ctx.heap)?)?
        }
        ObjTag::PamSeq => ctx.heap.inspect_pam_seq_items(w.as_ref(&ctx.heap)?)?,
        other => return Err(format!("expected list, got {other:?}").into()),
    };
    let mut out = Vec::with_capacity(items.len());
    for it in items {
        let v = it.as_int().ok_or("non-int")?;
        out.push(u8::try_from(v)?);
    }
    ctx.heap.release(w)?;
    Ok(out)
}

#[test]
fn p0_3_pickle_memo_digit_cap_and_dense_table() -> TestRes {
    let pkl = Lib::compile("formats/pickle_safe.zed")?;
    let mut ctx = RtContext::new(DEFAULT_STACK_LIMIT);
    let (l64, l256, l16) = (OwnedWord::int(64), OwnedWord::int(256), OwnedWord::int(16));

    // 11-digit memo key (`9` x 11) -> `#pickleBadMemo` immediately!
    let mut bad_long = vec![0x80u8, 0x02, 0x4E, b'p'];
    bad_long.extend_from_slice(&[b'9'; 11]);
    bad_long.extend_from_slice(&[0x0A, 0x2E]);
    let w_long = alloc_bytes(&mut ctx, &bad_long)?;
    assert_eq!(
        pkl.surface(
            &mut ctx,
            "pkl_decode_safe",
            &[&w_long, &l64, &l64, &l256, &l16]
        )?,
        "#pickleBadMemo"
    );
    ctx.heap.release(w_long)?;

    // `p63\ng63\n.` -> valid None (root_kind == 0)!
    let ok_p63 = alloc_bytes(&mut ctx, b"\x80\x02Np63\ng63\n.")?;
    let s63 = pkl.surface(
        &mut ctx,
        "pkl_decode_safe",
        &[&ok_p63, &l64, &l64, &l256, &l16],
    )?;
    ctx.heap.release(ok_p63)?;
    assert!(s63.contains("root_kind: 0"), "expected None, got {s63}");

    // `p64\n.` with max_memo=64 -> `#pickleBadMemo`!
    let bad_p64 = alloc_bytes(&mut ctx, b"\x80\x02Np64\n.")?;
    assert_eq!(
        pkl.surface(
            &mut ctx,
            "pkl_decode_safe",
            &[&bad_p64, &l64, &l64, &l256, &l16]
        )?,
        "#pickleBadMemo"
    );
    ctx.heap.release(bad_p64)?;
    assert_eq!(ctx.heap.live_objects(), 0);
    Ok(())
}

#[test]
fn new_p0_1_json5_hex_cap_and_new_p1_1_utf8_validation() -> TestRes {
    let j5 = Lib::compile("formats/json5.zed")?;
    let mut ctx = RtContext::new(DEFAULT_STACK_LIMIT);
    let (d64, f_bool) = (
        OwnedWord::int(64),
        OwnedWord::from_scalar(Word::bool(false))?,
    );

    // 0x + 16 'f' -> 18446744073709551615
    let w16 = alloc_bytes(&mut ctx, b"0xffffffffffffffff")?;
    let out16 = j5.call(
        &mut ctx,
        "json5_transcode_to_rfc8259",
        &[&w16, &d64, &f_bool],
    )?;
    ctx.heap.release(w16)?;
    assert_eq!(take_bytes(&mut ctx, out16)?, b"18446744073709551615");

    // 0x + 17 'f' -> #json5SyntaxError; bare 0x -> #json5SyntaxError
    for bad in [&b"0xfffffffffffffffff"[..], b"0x"] {
        let w = alloc_bytes(&mut ctx, bad)?;
        assert_eq!(
            j5.surface(&mut ctx, "json5_transcode_to_rfc8259", &[&w, &d64, &f_bool])?,
            "#json5SyntaxError"
        );
        ctx.heap.release(w)?;
    }

    // NEW-P1-1 RFC 3629 §4 UTF-8 validation on BOTH transcoder and strict validator!
    for bad_utf8 in [
        &b"\"\xFF\""[..],
        b"\"\xC0\x80\"",
        b"\"\xED\xA0\x80\"",
        b"\"\xF4\x90\x80\x80\"",
    ] {
        let w = alloc_bytes(&mut ctx, bad_utf8)?;
        assert_eq!(
            j5.surface(&mut ctx, "json5_validate_rfc8259_strict", &[&w, &d64])?,
            "#jsonStrictError"
        );
        assert_eq!(
            j5.surface(&mut ctx, "json5_transcode_to_rfc8259", &[&w, &d64, &f_bool])?,
            "#json5SyntaxError"
        );
        ctx.heap.release(w)?;
    }
    for ok_utf8 in [&b"\"\xE2\x82\xAC\""[..], b"\"\xF4\x8F\xBF\xBF\""] {
        let w = alloc_bytes(&mut ctx, ok_utf8)?;
        assert_eq!(
            j5.surface(&mut ctx, "json5_validate_rfc8259_strict", &[&w, &d64])?,
            "1"
        );
        let tr = j5.call(&mut ctx, "json5_transcode_to_rfc8259", &[&w, &d64, &f_bool])?;
        assert_eq!(take_bytes(&mut ctx, tr)?, ok_utf8);
        ctx.heap.release(w)?;
    }
    assert_eq!(ctx.heap.live_objects(), 0);
    Ok(())
}
