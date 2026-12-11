//! Unit tests for `lsp_session::watch` covering empty probes, cache hits,
//! `SyntaxMode::Legacy` & `SyntaxMode::DotAssign` pure evaluation, surface
//! formatting for all value kinds, impure `#capDenied` rejection, runtime &
//! compile errors, and multi-line `strip_main_for_watch`.

#![forbid(unsafe_code)]

use std::collections::BTreeMap;

use zed_hash::Digest;
use zed_syntax::SyntaxMode;

use super::{WatchProbeStatus, eval_pure_watch_probes};

#[test]
fn watch_probes_empty_and_legacy_all_value_kinds_cache_and_errors() {
    let mut cache = BTreeMap::new();
    let hash = Digest::from_bytes([7u8; 32]);

    // 1. No watch probes (and whitespace-only `//>`) -> empty result.
    let empty_src = "f(x: int) -> int = x;\n//>    \nmain() -> int = 0;\n";
    assert!(eval_pure_watch_probes(empty_src, hash, &mut cache, SyntaxMode::Legacy).is_empty());

    // 2. Legacy mode: Int, Bool, Str, Unit, Tuple (wildcard surface), compile error,
    //    impure port call (#capDenied), and runtime division-by-zero / eval error,
    //    plus multi-line `main() = { ... };` stripping.
    let src = r#"
add1(x: int) -> int = x + 1;
//> add1(41)
//> true
//> "hello"
//> ()
//> (1, 2)
//> 1 + "bad"
//> readFile("secret.txt")
//> 1 div 0
main() -> int = {
    local a = add1(1);
    a
};
"#;
    let first = eval_pure_watch_probes(src, hash, &mut cache, SyntaxMode::Legacy);
    assert_eq!(first.len(), 8);
    assert!(!first[0].cache_hit);
    assert!(matches!(
        &first[0].status,
        WatchProbeStatus::Ok { surface, .. } if surface == "42"
    ));
    assert!(matches!(
        &first[1].status,
        WatchProbeStatus::Ok { surface, .. } if surface == "true"
    ));
    assert!(matches!(
        &first[2].status,
        WatchProbeStatus::Ok { surface, .. } if surface == "\"hello\""
    ));
    assert!(matches!(
        &first[3].status,
        WatchProbeStatus::Ok { surface, .. } if surface == "()"
    ));
    assert!(matches!(&first[4].status, WatchProbeStatus::Ok { .. }));
    assert!(matches!(
        &first[5].status,
        WatchProbeStatus::EvalError { .. }
    ));
    assert!(matches!(
        &first[6].status,
        WatchProbeStatus::RejectedImpure { .. }
    ));
    // Division by zero evaluates cleanly to failure atom or EvalError; either way no panic.
    assert!(matches!(
        &first[7].status,
        WatchProbeStatus::Ok { .. } | WatchProbeStatus::EvalError { .. }
    ));

    // Re-running with same alpha hash hits cache for all 8 probes.
    let second = eval_pure_watch_probes(src, hash, &mut cache, SyntaxMode::Legacy);
    assert_eq!(second.len(), 8);
    assert!(second.iter().all(|r| r.cache_hit));

    // Exponential string growth exceeds StageLimits memory budget inside interpret_zir (line 114).
    let oom_src = r#"
grow(s: Utf8String, n: int) -> Utf8String = if n <= 0 then s else grow(s ++ s, n - 1);
//> grow("abcdefgh", 28)
main() -> int = 0;
"#;
    let oom_res = eval_pure_watch_probes(oom_src, hash, &mut cache, SyntaxMode::DotAssign);
    assert_eq!(oom_res.len(), 1);
    assert!(matches!(
        &oom_res[0].status,
        WatchProbeStatus::EvalError { .. }
    ));
}

#[test]
fn watch_probes_dot_assign_pure_impure_and_compile_error() {
    let mut cache = BTreeMap::new();
    let hash = Digest::from_bytes([9u8; 32]);
    let src = r#"
double(x: int) -> int = x * 2;
//> double(21)
//> 1 + "bad"
//> now()
main() -> int = 0;
"#;
    let results = eval_pure_watch_probes(src, hash, &mut cache, SyntaxMode::DotAssign);
    assert_eq!(results.len(), 3);
    assert!(matches!(
        &results[0].status,
        WatchProbeStatus::Ok { surface, .. } if surface == "42"
    ));
    assert!(matches!(
        &results[1].status,
        WatchProbeStatus::EvalError { .. }
    ));
    assert!(matches!(
        &results[2].status,
        WatchProbeStatus::RejectedImpure { .. }
    ));
}
