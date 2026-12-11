//! Unit tests for `c_spec_types` direct self-embedding cycle rejection vs pointer self-reference.

#![forbid(unsafe_code)]

use zed_codegen::c_abi::CTypeArena;
use zed_hash::FxHashMap;
use zed_intern::Interner;
use zed_span::FileId;
use zed_syntax::{SyntaxMode, parse_module_with_mode};

use super::{LowerSpecCtx, lower_all_structs_topo};

#[test]
fn direct_self_embedding_struct_reports_cycle_while_pointer_self_ref_succeeds() {
    let mut interner = Interner::new();
    let self_cycle_src = "struct SelfNode { next: SelfNode }\nmain() -> int = 0;\n";
    let parsed = parse_module_with_mode(
        FileId(0),
        self_cycle_src,
        &mut interner,
        SyntaxMode::DotAssign,
    );
    assert!(parsed.errors.is_empty());
    let mut arena = CTypeArena::new();
    let mut ctx = LowerSpecCtx {
        arena: &mut arena,
        ast: &parsed.arena,
        interner: &interner,
        prefix: "zed",
        structs: FxHashMap::default(),
        str_struct_tid: None,
    };
    let err = lower_all_structs_topo(&mut ctx, &parsed.top_decls)
        .expect_err("direct self-embedding struct must fail with cycle error");
    assert!(
        err.to_string()
            .contains("cyclic value-embedded struct layout cannot be lowered to C ABI"),
        "unexpected error message: {err}"
    );

    // Positive control: `Ptr(PtrNode)` is an opaque pointer indirection, not value-embedded,
    // and must NOT trigger a value cycle error.
    let mut ptr_int = Interner::new();
    let ptr_src = "struct PtrNode { next: Ptr(PtrNode), val: i32 }\nmain() -> int = 0;\n";
    let ptr_parsed =
        parse_module_with_mode(FileId(0), ptr_src, &mut ptr_int, SyntaxMode::DotAssign);
    assert!(ptr_parsed.errors.is_empty());
    let mut ptr_arena = CTypeArena::new();
    let mut ptr_ctx = LowerSpecCtx {
        arena: &mut ptr_arena,
        ast: &ptr_parsed.arena,
        interner: &ptr_int,
        prefix: "zed",
        structs: FxHashMap::default(),
        str_struct_tid: None,
    };
    let res = lower_all_structs_topo(&mut ptr_ctx, &ptr_parsed.top_decls);
    if let Err(e) = &res {
        assert!(
            !e.to_string().contains("cyclic value-embedded"),
            "pointer self-reference must not be flagged as value cycle: {e}"
        );
    }
}
