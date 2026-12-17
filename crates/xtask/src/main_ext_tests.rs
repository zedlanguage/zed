//! Extended interior-mutability, Rc/Arc hygiene, and CLI dispatch tests for `xtask`.

use clap::Parser;

use crate::{Cli, check_workspace_dag};

#[test]
fn check_interior_mutability_catches_hidden_state_and_respects_exemptions() {
    use crate::hygiene::find_forbidden_interior_mutability;

    // Synthetic negative controls for every banned token.
    assert_eq!(
        find_forbidden_interior_mutability("fn f() {}\nstd::thread_local! { static X: u8 = 0; }\n"),
        Some((2, "thread_local!"))
    );
    assert_eq!(
        find_forbidden_interior_mutability("use std::cell::RefCell;\n"),
        Some((1, "RefCell"))
    );
    assert_eq!(
        find_forbidden_interior_mutability("struct S(std::sync::Mutex<u32>);\n"),
        Some((1, "Mutex"))
    );
    assert_eq!(
        find_forbidden_interior_mutability(
            "static C: std::sync::OnceLock<u8> = OnceLock::new();\n"
        ),
        Some((1, "OnceLock"))
    );

    // Comments, strings, raw strings, char literals, lifetimes, and #[cfg(test)] tails are ignored.
    let benign = r##"
// thread_local! RefCell Mutex OnceLock
/* nested /* RefCell */ Mutex
   OnceLock */
fn ok<'a>(_x: &'a str) -> (&'static str, char, char) {
    let s = "thread_local! \"RefCell\"\nMutex";
    let raw = r#"OnceLock "RefCell"
Mutex"#;
    let _ = (s, raw);
    ("clean", 'a', '\'')
}
#[cfg(test)]
mod tests {
    thread_local! { static TEST_ONLY: std::cell::RefCell<u32> = const { std::cell::RefCell::new(0) }; }
}
"##;
    assert_eq!(find_forbidden_interior_mutability(benign), None);
    // Spaced macro bang, multiline quoted literal, and unterminated string/raw-string edge cases.
    assert_eq!(
        find_forbidden_interior_mutability("thread_local ! { static X: u8 = 0; }\n"),
        Some((1, "thread_local!"))
    );
    assert_eq!(
        find_forbidden_interior_mutability("let s = \"line1\nline2\";\nlet u = \"unterminated"),
        None
    );
    assert_eq!(
        find_forbidden_interior_mutability("let r = r#\"unterminated raw"),
        None
    );

    // Mid-file `#[cfg(test)]` imports, chained attributes, consts, and test helpers MUST NOT blind
    // scanning of subsequent production code (`use`, `const`, `fn`, `mod` items).
    let mid_file_use_then_prod = r##"
#[cfg(test)]
use std::cell::{self, RefCell};
#[cfg(test)]
#[allow(dead_code)]
// comment before test helper
pub(crate) const TEST_OBJ: S = S { a: [1; 2] };
#[cfg(test)]
pub(crate) fn test_only_helper() {
    let _ = std::sync::Mutex::new(0);
}
#[inline]
pub fn prod_code() {
    thread_local! { static LEAK: u32 = const { 0 }; }
}
"##;
    assert_eq!(
        find_forbidden_interior_mutability(mid_file_use_then_prod),
        Some((14, "thread_local!"))
    );

    // Mid-file `#[cfg(test)]` fn with nested braces followed by clean prod code passes;
    // prod `Mutex` after `#[cfg(test)]` const fn is caught on the exact line.
    let mid_file_const_fn = r##"
#[cfg(test)]
const fn test_const_fn() -> usize { 1 }
pub fn prod_mutex() { let _ = Mutex::new(1); }
"##;
    assert_eq!(
        find_forbidden_interior_mutability(mid_file_const_fn),
        Some((4, "Mutex"))
    );

    // Raw byte (`br"\"`) and raw C (`cr"\"`) strings ending with backslash must not desync scanner!
    let raw_byte_and_c = r##"
pub fn bytes_ok() -> (&'static [u8], &'static std::ffi::CStr) {
    let a = br"\";
    let b = cr#"\""#;
    (a, b)
}
pub fn after_raw_bytes() {
    let _ = RefCell::new(0);
}
"##;
    assert_eq!(
        find_forbidden_interior_mutability(raw_byte_and_c),
        Some((8, "RefCell"))
    );
    assert_eq!(
        find_forbidden_interior_mutability(
            "#![forbid(unsafe_code)]\n#[cfg(unix)]\n#[cfg(not(test))]\nfn ok() {}\n"
        ),
        None
    );

    // End-to-end workspace check rejects synthetic `thread_local!` in a compiler crate,
    // while allowing runtime-exempt `zed-rt`, crates without `src/`, and `*_tests.rs` modules.
    let base = std::env::temp_dir().join(format!("xtask_hygiene_{}", std::process::id()));
    let _ = std::fs::remove_dir_all(&base);
    let write = |rel: &str, body: &str| {
        let path = base.join(rel);
        std::fs::create_dir_all(path.parent().unwrap()).unwrap();
        std::fs::write(path, body).unwrap();
    };
    write(
        "Cargo.toml",
        "[workspace]\nmembers = [\"syn\", \"rt\", \"empty\"]\n",
    );
    write("clippy.toml", "allow-unwrap-in-tests = true\n");
    write("syn/Cargo.toml", "[package]\nname = \"zed-syntax\"\n");
    write("rt/Cargo.toml", "[package]\nname = \"zed-rt\"\n");
    write("empty/Cargo.toml", "[package]\nname = \"zed-span\"\n");
    write("rt/src/lib.rs", "use std::sync::Mutex;\npub fn ok() {}\n");
    write("syn/src/sub/foo_tests.rs", "use std::cell::RefCell;\n");
    write("syn/src/sub/notes.txt", "RefCell\n");
    write("syn/src/lib.rs", "pub fn clean() {}\n");
    assert_eq!(check_workspace_dag(&base).unwrap(), 3);

    // Inject synthetic `thread_local!` into compiler crate production source -> MUST FAIL.
    write(
        "syn/src/sub/bad.rs",
        "std::thread_local! { static BAD: u32 = const { 0 }; }\n",
    );
    let err = check_workspace_dag(&base)
        .expect_err("synthetic thread_local! in compiler crate must fail check-dag");
    assert!(
        err.to_string().contains("thread_local!"),
        "unexpected error: {err}"
    );

    let _ = std::fs::remove_dir_all(&base);
}

#[test]
fn check_interior_mutability_unicode_comments_banned_types_and_line_numbers() {
    use crate::hygiene::find_forbidden_interior_mutability;

    // Unicode identifier continuations, non-ASCII char literals, and `'static mut` lifetimes
    // must NOT trigger false positives.
    let unicode_benign = concat!(
        "struct Mutexé(u32);\n",
        "struct éMutex(u32);\n",
        "fn ok(x: &'static mut u32) -> (Mutexé, éMutex, char) { (Mutexé(*x), éMutex(0), 'é') }\n",
    );
    assert_eq!(find_forbidden_interior_mutability(unicode_benign), None);

    // Comment- and newline-separated `thread_local!` and `static mut`.
    assert_eq!(
        find_forbidden_interior_mutability("thread_local\n! { static X: u8 = 0; }\n"),
        Some((1, "thread_local!"))
    );
    assert_eq!(
        find_forbidden_interior_mutability("thread_local /* gap */ ! { static X: u8 = 0; }\n"),
        Some((1, "thread_local!"))
    );
    assert_eq!(
        find_forbidden_interior_mutability("thread_local // gap\n! { static X: u8 = 0; }\n"),
        Some((1, "thread_local!"))
    );
    assert_eq!(
        find_forbidden_interior_mutability("static mut COUNTER: u32 = 0;\n"),
        Some((1, "static mut"))
    );
    assert_eq!(
        find_forbidden_interior_mutability("static /* note */\nmut COUNTER: u32 = 0;\n"),
        Some((1, "static mut"))
    );

    // Expanded forbidden interior-mutability primitives.
    for (src, expected) in [
        ("use std::cell::Cell;\n", "Cell"),
        ("use std::cell::UnsafeCell;\n", "UnsafeCell"),
        ("use std::cell::OnceCell;\n", "OnceCell"),
        ("use std::cell::LazyCell;\n", "LazyCell"),
        ("use std::sync::LazyLock;\n", "LazyLock"),
        ("use std::sync::RwLock;\n", "RwLock"),
    ] {
        assert_eq!(
            find_forbidden_interior_mutability(src),
            Some((1, expected)),
            "failed to reject `{expected}` in `{src}`"
        );
    }

    // `#[cfg(test)]` static mut is skipped, while subsequent production code is scanned.
    let cfg_static_mut = concat!(
        "#[cfg(test)]\n",
        "static mut TEST_ONLY: u32 = 0;\n",
        "pub fn prod() { let _ = Cell::new(0); }\n",
    );
    assert_eq!(
        find_forbidden_interior_mutability(cfg_static_mut),
        Some((3, "Cell"))
    );

    // Escaped newlines (`\\\n` and `\\\r\n`) inside quoted strings keep exact line numbers.
    let escaped_lf = "let s = \"line1\\\nline2\";\nlet _ = Mutex::new(0);\n";
    assert_eq!(
        find_forbidden_interior_mutability(escaped_lf),
        Some((3, "Mutex"))
    );
    let escaped_crlf = "let s = \"line1\\\r\nline2\";\nlet _ = RwLock::new(0);\n";
    assert_eq!(
        find_forbidden_interior_mutability(escaped_crlf),
        Some((3, "RwLock"))
    );

    // Additional `#[cfg(test)]` edge cases (EOF after attr, `pub(crate) type`, block comment,
    // malformed cfg attrs, and non-UTF-8 source file error in `check_workspace_dag`).
    assert_eq!(find_forbidden_interior_mutability("#[cfg(test)]   "), None);
    assert_eq!(
        find_forbidden_interior_mutability(
            "#[cfg(test)] /* doc */ pub(crate) type T = RefCell<u8>;\nlet _ = Mutex::new(0);\n"
        ),
        Some((2, "Mutex"))
    );
    assert_eq!(
        find_forbidden_interior_mutability(
            "#[cfg] #[cfg(test] #[cfg(test)] fn f() { let _ = (1, [2]); }\n#[cfg(test) fn g() {}\n"
        ),
        None
    );

    let bad_base = std::env::temp_dir().join(format!("xtask_hygiene_io_{}", std::process::id()));
    let _ = std::fs::remove_dir_all(&bad_base);
    std::fs::create_dir_all(bad_base.join("syn/src")).unwrap();
    std::fs::write(
        bad_base.join("Cargo.toml"),
        "[workspace]\nmembers = [\"syn\"]\n",
    )
    .unwrap();
    std::fs::write(
        bad_base.join("clippy.toml"),
        "allow-unwrap-in-tests = true\n",
    )
    .unwrap();
    std::fs::write(
        bad_base.join("syn/Cargo.toml"),
        "[package]\nname = \"zed-syntax\"\n",
    )
    .unwrap();
    std::fs::write(bad_base.join("syn/src/lib.rs"), [0xffu8, 0xfeu8]).unwrap();
    assert!(check_workspace_dag(&bad_base).is_err());
    let _ = std::fs::remove_dir_all(&bad_base);
}

#[test]
fn check_workspace_rc_arc_hygiene_ban_rejects_refs_and_allows_enum_variants_and_literals() {
    use crate::hygiene::find_forbidden_interior_mutability;

    // Forbidden `Rc`/`Arc` type, associated-call, and import forms MUST fail with exact lines.
    for (src, expected_line, expected_tok) in [
        ("struct S(Rc<u32>);\n", 1, "Rc"),
        ("fn f() { let _ = Rc::new(1); }\n", 1, "Rc"),
        ("fn f() { let _ = Rc :: <u8>::new(1); }\n", 1, "Rc"),
        ("struct S(Arc<str>);\n", 1, "Arc"),
        ("fn f() { let _ = Arc::new(1); }\n", 1, "Arc"),
        ("fn f(x: u8) { let _ = Arc::clone(&x); }\n", 1, "Arc"),
        ("use std::rc::Rc;\n", 1, "std::rc::Rc"),
        ("use alloc::rc::Rc;\n", 1, "std::rc::Rc"),
        ("use std::rc::{self, Rc};\n", 1, "std::rc::Rc"),
        ("use std::rc::{Weak, Rc as Shared};\n", 1, "std::rc::Rc"),
        ("use std::sync::Arc;\n", 1, "std::sync::Arc"),
        ("use alloc::sync::Arc;\n", 1, "std::sync::Arc"),
        ("use std::sync::{self, Arc};\n", 1, "std::sync::Arc"),
        (
            "use std::sync::{atomic::Ordering, /* ok */ Arc};\n",
            1,
            "std::sync::Arc",
        ),
        ("fn ok() {}\nlet _ = Arc::new(0);\n", 2, "Arc"),
    ] {
        assert_eq!(
            find_forbidden_interior_mutability(src),
            Some((expected_line, expected_tok)),
            "expected hygiene ban for `{src}`"
        );
    }

    // Benign `Rc(RcPlanError)` enum variant, `Self::Rc(e)`, comments, strings, non-Rc/Arc
    // `std::sync` imports, and `#[cfg(test)]` items MUST pass with zero false positives.
    let benign = r##"
// Rc<u32> Arc<u32> std::rc::Rc std::sync::Arc
/* Arc::new(1) Rc::clone(&x) */
use std::sync::atomic::{AtomicU64, Ordering};
use std::sync::{self, atomic::{AtomicBool, AtomicU8}};
use std::sync::{MyArc, ArcHelper};
pub enum VerifyErr {
    Rc(RcPlanError),
}
impl VerifyErr {
    pub fn wrap(e: RcPlanError) -> Self {
        let s1 = "Arc<T>";
        let s2 = r#"Rc::new(0) std::sync::Arc"#;
        let _ = (s1, s2, AtomicU64::new(0), AtomicBool::new(false), Ordering::Relaxed);
        match Self::Rc(e) {
            Self::Rc(inner) => Self::Rc(inner),
        }
    }
}
#[cfg(test)]
mod tests {
    use std::rc::Rc;
    use std::sync::Arc;
    fn ok() { let _ = (Rc::new(1), Arc::new(2)); }
}
"##;
    assert_eq!(find_forbidden_interior_mutability(benign), None);
    assert_eq!(
        find_forbidden_interior_mutability("use std::sync::{foo"),
        None
    );

    // End-to-end `check_workspace_dag` allows `Arc` in `zed-rt` and rejects `Rc<T>`/`Arc::new`
    // in non-runtime compiler crates.
    let base = std::env::temp_dir().join(format!("xtask_rc_arc_{}", std::process::id()));
    let _ = std::fs::remove_dir_all(&base);
    let write = |rel: &str, body: &str| {
        let path = base.join(rel);
        std::fs::create_dir_all(path.parent().unwrap()).unwrap();
        std::fs::write(path, body).unwrap();
    };
    write("Cargo.toml", "[workspace]\nmembers = [\"res\", \"rt\"]\n");
    write("clippy.toml", "allow-unwrap-in-tests = true\n");
    write("res/Cargo.toml", "[package]\nname = \"zed-resolve\"\n");
    write("rt/Cargo.toml", "[package]\nname = \"zed-rt\"\n");
    write(
        "rt/src/lib.rs",
        "use std::sync::Arc;\npub fn ok() { let _ = Arc::new(1); }\n",
    );
    write(
        "res/src/lib.rs",
        "pub enum E { Rc(u32) }\npub fn ok() -> E { E::Rc(1) }\n",
    );
    assert_eq!(check_workspace_dag(&base).unwrap(), 2);

    write(
        "res/src/bad.rs",
        "pub fn leak() { let _ = std::sync::Arc::new(1); }\n",
    );
    let err = check_workspace_dag(&base).expect_err("Arc in zed-resolve must fail check-dag");
    assert!(err.to_string().contains("Arc"), "unexpected error: {err}");

    let _ = std::fs::remove_dir_all(&base);
}

#[test]
fn check_interior_mutability_unicode_xid_continue_and_pattern_whitespace() {
    use crate::hygiene::find_forbidden_interior_mutability;

    // Non-alphanumeric Unicode XID_Continue characters (combining mark U+0301,
    // connector punctuation U+203F, middle dot U+00B7) extend identifiers rather than
    // splitting `Mutex\u{0301}` into a false-positive `Mutex`.
    let xid_benign = concat!(
        "struct Mutex\u{0301}(u32);\n",
        "struct RefCell\u{203F}(u32);\n",
        "struct OnceCell\u{00B7}(u32);\n",
        "fn ok(a: Mutex\u{0301}, b: RefCell\u{203F}, c: OnceCell\u{00B7}) -> u32 { a.0 + b.0 + c.0 }\n",
    );
    assert_eq!(find_forbidden_interior_mutability(xid_benign), None);

    // Rust Pattern_White_Space separators (`\u{000B}`, `\u{000C}`, `\u{0085}`, `\u{200E}`,
    // `\u{200F}`, `\u{2028}`, `\u{2029}`) MUST be skipped like ASCII whitespace so hidden-state
    // and Rc/Arc constructs separated by Pattern_White_Space are always caught.
    for (src, expected_tok) in [
        (
            "thread_local\u{000C}! { static X: u8 = 0; }\n",
            "thread_local!",
        ),
        (
            "thread_local\u{000B}! { static X: u8 = 0; }\n",
            "thread_local!",
        ),
        ("static\u{200E}mut COUNTER: u32 = 0;\n", "static mut"),
        ("static\u{200F}mut COUNTER: u32 = 0;\n", "static mut"),
        ("fn f() { let _ = Rc\u{000C}::new(1); }\n", "Rc"),
        ("struct S(Arc\u{200E}<u8>);\n", "Arc"),
        ("use std::rc\u{0085}::\u{200F}Rc;\n", "std::rc::Rc"),
        ("use std::sync\u{2028}::\u{2029}Arc;\n", "std::sync::Arc"),
    ] {
        assert_eq!(
            find_forbidden_interior_mutability(src),
            Some((1, expected_tok)),
            "Pattern_White_Space must not bypass hygiene ban in `{src:?}`"
        );
    }

    // Pattern_White_Space inside `#[cfg(test)]` attributes is also recognized cleanly.
    let cfg_pws = "#[cfg\u{000B}(\u{200E}test\u{000C})]\nuse std::sync::Mutex;\npub fn ok() {}\n";
    assert_eq!(find_forbidden_interior_mutability(cfg_pws), None);

    // Katakana middle dots (`U+30FB`, `U+FF65`, `Other_ID_Continue`) are valid Rust
    // `XID_Continue` characters (no false positive on `Mutex\u{30FB}` / `Mutex\u{FF65}`),
    // while `U+00B2` (`²`, `No`, NOT `XID_Continue`) MUST NOT extend `Mutex`.
    let xid_middle_dots = concat!(
        "pub struct Mutex\u{30FB};\n",
        "pub struct Mutex\u{FF65};\n",
        "pub fn ok() -> (Mutex\u{30FB}, Mutex\u{FF65}) { (Mutex\u{30FB}, Mutex\u{FF65}) }\n",
    );
    assert_eq!(find_forbidden_interior_mutability(xid_middle_dots), None);
    assert_eq!(
        find_forbidden_interior_mutability("fn bad() { let _ = Mutex\u{00B2}; }\n"),
        Some((1, "Mutex"))
    );

    // Raw-identifier imports (`r#Rc`, `r#Arc`) in direct and grouped `use` paths MUST be caught,
    // while benign raw-identifier imports (`r#Weak`, `r#MyArc`) MUST NOT trigger false positives.
    for (src, expected_tok) in [
        ("use std::rc::r#Rc as MyPtr;\n", "std::rc::Rc"),
        ("use std::sync::r#Arc as MyArc;\n", "std::sync::Arc"),
        ("use std::rc::{Weak, r#Rc as MyPtr};\n", "std::rc::Rc"),
        ("use std::sync::{r#self, r#Arc};\n", "std::sync::Arc"),
    ] {
        assert_eq!(
            find_forbidden_interior_mutability(src),
            Some((1, expected_tok)),
            "raw-ident import must be caught in `{src}`"
        );
    }
    assert_eq!(
        find_forbidden_interior_mutability(
            "use std::rc::{r#Weak, r#};\nuse std::sync::{r#MyArc};\n"
        ),
        None
    );
}

#[test]
fn run_cli_dispatches_lean_baseline_check_and_update() {
    let tmp = std::env::temp_dir().join("zed_xtask_cli_lean_baseline_cov");
    let _ = std::fs::remove_dir_all(&tmp);
    std::fs::create_dir_all(tmp.join("verify/lean")).unwrap();
    std::fs::write(
        tmp.join("verify/lean/ZedVerify.lean"),
        "def inc (n : Nat) : Nat := n + 1\ntheorem inc_eq (n : Nat) : inc n = n + 1 := rfl\n#print axioms inc_eq\n",
    )
    .unwrap();
    let upd = Cli::try_parse_from(["xtask", "update-lean-baseline"]).unwrap();
    assert!(crate::run_cli(&tmp, upd).is_ok());
    let chk = Cli::try_parse_from(["xtask", "check-lean-gate"]).unwrap();
    assert!(crate::run_cli(&tmp, chk).is_ok());
    let _ = std::fs::remove_dir_all(&tmp);
    // Error paths for check-lean-gate, update-lean-baseline, and check-mathjax.
    let missing = tmp.join("does_not_exist");
    assert!(
        crate::run_cli(
            &missing,
            Cli::try_parse_from(["xtask", "check-lean-gate"]).unwrap()
        )
        .is_err()
    );
    assert!(
        crate::run_cli(
            &missing,
            Cli::try_parse_from(["xtask", "update-lean-baseline"]).unwrap()
        )
        .is_err()
    );
    assert!(
        crate::run_cli(
            &missing,
            Cli::try_parse_from(["xtask", "check-mathjax"]).unwrap()
        )
        .is_err()
    );
}
