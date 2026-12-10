//! Comprehensive differential test corpora covering spec parsing, all 20 verifier rejection
//! classes, text/LR/packrat/recovery/print round-trips, and binary wire codecs.

/// Grammar specs exercising valid parsing + all parse-error variants (`#lex`, `#unexpectedToken`,
/// `#invalidString`, `#invalidFacet`, `#emptySpec`).
pub(super) const PARSE_SPEC_CASES: &[(&str, &str)] = &[
    ("empty", ""),
    ("comment_only", "// nothing here\n"),
    ("bad_lex", "struct S grammar { \"unterminated"),
    ("unexpected_top", "fn f() -> int = 1;"),
    ("unexpected_body", "struct S grammar { @ }"),
    ("bad_escape", "struct S grammar { \"\\q\" }"),
    (
        "bad_facet_name",
        "struct S grammar { x: u16 with bogus(#big) }",
    ),
    (
        "bad_endian_arg",
        "struct S grammar { x: u16 with endian(#middle) }",
    ),
    (
        "bad_bitorder_arg",
        "struct S grammar { x: u8 with bits(4) with bitorder(#center) }",
    ),
    (
        "bad_bits_zero",
        "struct S grammar { x: u8 with bits(0) with bitorder(#msb) }",
    ),
    (
        "bad_bits_65",
        "struct S grammar { x: u64 with bits(65) with endian(#big) }",
    ),
    ("bad_bytes_lit", "struct S grammar { bytes(256) }"),
    (
        "bad_terminated",
        "struct S grammar { p: u8* with terminated(300) }",
    ),
    ("bad_at_neg", "struct S grammar { x: u8 with at(-1) }"),
    (
        "valid_text_scalars",
        "struct Rec grammar { a: int \",\" b: bool \",\" c: f64 \",\" d: f32 }",
    ),
    (
        "valid_binary_full",
        "struct Pkt grammar {\n\
           magic: bytes(0x7a, 0x65) with at(0)\n\
           flags_hi: u8 with bits(3) with bitorder(#msb)\n\
           flags_lo: i8 with bits(5) with bitorder(#msb)\n\
           tag: u16 with endian(#big)\n\
           body: (u8 | u16 with endian(#little)) with tagged(tag, 1, 2)\n\
           n: u8\n\
           xs: u16* with endian(#big) with length(n)\n\
           tail: u8* with terminated(0)\n\
         }",
    ),
];

/// Valid and invalid grammar specs covering ALL 20 `GrammarVerifyError` rejection classes plus
/// valid text, Squirrel-LR, Packrat, and binary schemas.
pub(super) const VERIFY_CASES: &[(&str, &str)] = &[
    (
        "ok_lr_expr",
        "type Num = Utf8String matching grammar { digit+ };\n\
         struct Add grammar { lhs: Expr \"+\" rhs: Atom }\n\
         struct Sub grammar { lhs: Expr \"-\" rhs: Atom }\n\
         struct Atom grammar { n: Num }\n\
         type Expr = Add | Sub | Atom;",
    ),
    (
        "ok_ws_phrase_boundary",
        "type Word = Utf8String matching grammar { alpha+ };\n\
         struct Pair grammar { a: Word b: Word }",
    ),
    (
        "ok_binary_nested",
        "struct Elem grammar { v: u32 with endian(#little) }\n\
         struct Frame grammar {\n\
           bytes(0xCA, 0xFE) with at(0)\n\
           count: u16 with endian(#big)\n\
           items: Elem* with length(count)\n\
         }",
    ),
    (
        "err_duplicate_rule",
        "struct A grammar { \"a\" }\nstruct A grammar { \"b\" }",
    ),
    ("err_undefined_rule", "struct A grammar { x: Missing }"),
    (
        "err_duplicate_capture",
        "struct A grammar { x: int \",\" x: int }",
    ),
    (
        "err_invalid_sep_opt",
        "struct A grammar { x: int? sep \",\" }",
    ),
    (
        "err_nullable_rep",
        "struct E grammar { \"\" }\nstruct A grammar { xs: E* }",
    ),
    (
        "err_nullable_sep_list",
        "struct A grammar { xs: (\"a\"?)* sep \"\" }",
    ),
    ("err_unguarded_lr", "struct Loop grammar { x: Loop \"!\" }"),
    (
        "err_mixed_text_and_binary",
        "struct Mix grammar { \"hi\" x: u16 with endian(#big) }",
    ),
    ("err_missing_endianness", "struct Bin grammar { x: u16 }"),
    (
        "err_missing_bitorder",
        "struct Bin grammar { a: u8 with bits(4) b: u8 with bits(4) }",
    ),
    (
        "err_unaligned_bit_width",
        "struct Bin grammar { a: u8 with bits(3) with bitorder(#msb) }",
    ),
    (
        "err_unknown_length_field",
        "struct Bin grammar { xs: u8* with length(missing) }",
    ),
    (
        "err_non_integer_length_field",
        "struct Bin grammar { flag: bool xs: u8* with length(flag) }",
    ),
    (
        "err_variable_width_length_elem",
        "struct Dyn grammar { n: u8 xs: u8* with length(n) }\n\
         struct Outer grammar { k: u8 ds: Dyn* with length(k) }",
    ),
    (
        "err_unknown_tag_field",
        "struct Bin grammar { body: (u8 | u16 with endian(#big)) with tagged(missing, 1, 2) }",
    ),
    (
        "err_duplicate_union_tag",
        "struct Bin grammar { t: u8 body: (u8 | u16 with endian(#big)) with tagged(t, 7, 7) }",
    ),
    (
        "err_tag_count_mismatch",
        "struct Bin grammar { t: u8 body: (u8 | u16 with endian(#big)) with tagged(t, 1) }",
    ),
    ("err_uncaptured_variable_item", "struct A grammar { int }"),
    (
        "err_overlapping_choice",
        "type T = Utf8String matching grammar { \"ab\" | \"ab\" };",
    ),
    (
        "err_invalid_facet_text_endian",
        "struct A grammar { x: int with endian(#big) }",
    ),
];

/// Text grammar round-trip, Squirrel-LR, Packrat backtracking, whitespace boundary, optional,
/// scalar, and error cases.
pub(super) const TEXT_ROUNDTRIP_CASES: &[(&str, &str, &str, &str)] = &[
    (
        "lr_expr_chain",
        "type Num = Utf8String matching grammar { digit+ };\n\
         struct Add grammar { lhs: Expr \"+\" rhs: Atom }\n\
         struct Sub grammar { lhs: Expr \"-\" rhs: Atom }\n\
         struct Atom grammar { n: Num }\n\
         type Expr = Add | Sub | Atom;",
        "Expr",
        "1+2-3+4-5+6",
    ),
    (
        "lr_expr_err_utf8",
        "type Num = Utf8String matching grammar { digit+ };\n\
         struct Add grammar { lhs: Expr \"+\" rhs: Atom }\n\
         struct Atom grammar { n: Num }\n\
         type Expr = Add | Atom;",
        "Expr",
        "1+α",
    ),
    (
        "packrat_repeat_backtrack",
        "struct A grammar { \"(\" e: Exp \"+\" }\n\
         struct B grammar { \"(\" e: Exp \"-\" }\n\
         struct Wrap grammar { xs: A* b: B }\n\
         struct Zero grammar { \"0\" }\n\
         type Exp = Wrap | Zero;",
        "Exp",
        "((((((0------",
    ),
    (
        "phrase_ws_minimal_insertion",
        "type Word = Utf8String matching grammar { alpha+ };\n\
         struct Pair grammar { a: Word b: Word opt: (\":\" v: Word)? }",
        "Pair",
        "hello    world",
    ),
    (
        "phrase_ws_with_opt",
        "type Word = Utf8String matching grammar { alpha+ };\n\
         struct OptVal grammar { \":\" v: Word }\n\
         struct Pair grammar { a: Word b: Word opt: OptVal? }",
        "Pair",
        "hello world : tail",
    ),
    (
        "text_scalars_normal",
        "struct Rec grammar { i: int \",\" b: bool \",\" d: f64 \",\" f: f32 }",
        "Rec",
        "-12345,true,1.25,-0.5",
    ),
    (
        "text_scalars_special_floats",
        "struct Rec grammar { a: f64 \",\" b: f64 \",\" c: f64 \",\" d: f64 \",\" e: f64 }",
        "Rec",
        "-0.0,0.0,inf,-inf,nan",
    ),
    (
        "text_scalars_thresholds",
        "struct Rec grammar { a: f64 \",\" b: f64 \",\" c: f64 \",\" d: f64 }",
        "Rec",
        "1e-6,1e-7,1e20,1e21",
    ),
    (
        "text_unknown_rule",
        "struct S grammar { \"ok\" }",
        "Nope",
        "ok",
    ),
    ("text_mode_mismatch", "struct B grammar { x: u8 }", "B", "a"),
    (
        "text_trailing_garbage",
        "struct S grammar { \"ok\" }",
        "S",
        "ok!!!",
    ),
    (
        "text_utf8_syntax_error_offset",
        "struct S grammar { \"αβ\" \"!\" }",
        "S",
        "αβ?",
    ),
];

/// Binary wire codec test cases (valid round-trips + bitorder/endian/tagged/length/terminated/
/// NaN canonicalization + error cases).
pub(super) const BINARY_CASES: &[(&str, &str, &str, &[u8])] = &[
    (
        "endian_and_floats",
        "struct EndianRec grammar {\n\
           u16b: u16 with endian(#big)\n\
           u16l: u16 with endian(#little)\n\
           i32b: i32 with endian(#big)\n\
           f32l: f32 with endian(#little)\n\
           f64b: f64 with endian(#big)\n\
           flag: bool\n\
         }",
        "EndianRec",
        &[
            0x12, 0x34, // u16b = 0x1234
            0x78, 0x56, // u16l = 0x5678
            0xFF, 0xFF, 0xFF, 0xFE, // i32b = -2
            0x00, 0x00, 0xC0, 0xBF, // f32l = -1.5
            0x7F, 0xF8, 0x00, 0x00, 0x00, 0x00, 0x00,
            0x01, // payload NaN -> canonical quiet NaN
            0x01, // flag = true
        ],
    ),
    (
        "subbyte_msb_signed_unsigned",
        "struct BitsMsb grammar {\n\
           a: u8 with bits(3) with bitorder(#msb)\n\
           b: i8 with bits(3) with bitorder(#msb)\n\
           c: u8 with bits(2) with bitorder(#msb)\n\
         }",
        "BitsMsb",
        &[0b1011_1011], // a=5, b=-2, c=3
    ),
    (
        "subbyte_lsb_signed_unsigned",
        "struct BitsLsb grammar {\n\
           a: u8 with bits(3) with bitorder(#lsb)\n\
           b: i8 with bits(4) with bitorder(#lsb)\n\
           c: bool with bits(1) with bitorder(#lsb)\n\
         }",
        "BitsLsb",
        &[0b1101_1101], // a=5, b=-5, c=true
    ),
    (
        "magic_at_length_tagged_terminated_arm0",
        "struct Elem grammar { v: u16 with endian(#little) }\n\
         struct Pkt grammar {\n\
           bytes(0x5A, 0x45) with at(0)\n\
           tag: u8\n\
           body: (u8 | u16 with endian(#big)) with tagged(tag, 10, 20)\n\
           n: u8\n\
           elems: Elem* with length(n)\n\
           note: u8* with terminated(0)\n\
         }",
        "Pkt",
        &[
            0x5A, 0x45, // magic
            10,   // tag -> arm 0 (u8)
            0xAB, // body
            2,    // n = 2
            0x01, 0x00, 0x02, 0x00, // elems = [1, 2]
            b'h', b'i', 0x00, // note = "hi"
        ],
    ),
    (
        "magic_at_length_tagged_terminated_arm1",
        "struct Elem grammar { v: u16 with endian(#little) }\n\
         struct Pkt grammar {\n\
           bytes(0x5A, 0x45) with at(0)\n\
           tag: u8\n\
           body: (u8 | u16 with endian(#big)) with tagged(tag, 10, 20)\n\
           n: u8\n\
           elems: Elem* with length(n)\n\
           note: u8* with terminated(0)\n\
         }",
        "Pkt",
        &[
            0x5A, 0x45, // magic
            20,   // tag -> arm 1 (u16 big)
            0xBE, 0xEF, // body
            0,    // n = 0
            0x00, // empty terminated note
        ],
    ),
    (
        "flat_pure_length_fast_path",
        "struct Elem grammar { v: u32 with endian(#little) }\n\
         struct Frame grammar { count: u32 with endian(#big) items: Elem* with length(count) }",
        "Frame",
        &[0, 0, 0, 2, 1, 0, 0, 0, 2, 0, 0, 0],
    ),
    (
        "err_bad_magic",
        "struct P grammar { bytes(0xAA, 0xBB) x: u8 }",
        "P",
        &[0xAA, 0xCC, 0x01],
    ),
    (
        "err_unknown_tag",
        "struct P grammar { t: u8 b: (u8 | u16 with endian(#big)) with tagged(t, 1, 2) }",
        "P",
        &[99, 0x00],
    ),
    (
        "err_length_underflow",
        "struct Elem grammar { v: u16 with endian(#big) }\n\
         struct F grammar { n: u8 xs: Elem* with length(n) }",
        "F",
        &[5, 0, 1],
    ),
    (
        "err_missing_sentinel",
        "struct S grammar { p: u8* with terminated(0) }",
        "S",
        &[1, 2, 3],
    ),
    (
        "err_trailing_bytes",
        "struct S grammar { x: u8 }",
        "S",
        &[1, 2],
    ),
    (
        "err_binary_mode_mismatch",
        "struct T grammar { \"hi\" }",
        "T",
        b"hi",
    ),
    (
        "err_binary_unknown_rule",
        "struct B grammar { x: u8 }",
        "NoSuchRule",
        &[1],
    ),
];
