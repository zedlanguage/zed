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

#[test]
fn legacy_and_dot_assign_watch_probes_bound_infinite_loops_and_reject_foreign_calls() {
    let mut cache = BTreeMap::new();
    let hash_loop = Digest::from_bytes([13u8; 32]);
    let loop_src = r#"
loop_forever(n: int) -> int = loop_forever(n + 1);

//> loop_forever(0)
main() -> int = 0;
"#;
    let hash_ffi = Digest::from_bytes([14u8; 32]);
    let ffi_src = r#"
@foreign("c", "labs")
c_labs: (i64) -> i64;

call_foreign(x: i64) -> i64 = c_labs(x);
pure_ok(n: int) -> int = n + 7;

//> c_labs(-5)
//> call_foreign(-9)
//> pure_ok(35)
main() -> int = 0;
"#;
    for mode in [SyntaxMode::Legacy, SyntaxMode::DotAssign] {
        let loop_res = eval_pure_watch_probes(loop_src, hash_loop, &mut cache, mode);
        assert_eq!(loop_res.len(), 1);
        assert!(
            matches!(&loop_res[0].status, WatchProbeStatus::EvalError { .. }),
            "infinite loop in {mode:?} must terminate with EvalError, got {:?}",
            loop_res[0].status
        );

        let res = eval_pure_watch_probes(ffi_src, hash_ffi, &mut cache, mode);
        assert_eq!(res.len(), 3);
        assert!(
            matches!(&res[0].status, WatchProbeStatus::RejectedImpure { .. }),
            "direct @foreign call in {mode:?} must fail closed, got {:?}",
            res[0].status
        );
        assert!(
            matches!(&res[1].status, WatchProbeStatus::RejectedImpure { .. }),
            "transitive @foreign call in {mode:?} must fail closed, got {:?}",
            res[1].status
        );
        assert!(
            matches!(&res[2].status, WatchProbeStatus::Ok { surface, .. } if surface == "42"),
            "pure probe in unreached @foreign unit must succeed in {mode:?}, got {:?}",
            res[2].status
        );
    }
}

#[test]
fn strip_main_preserves_decls_after_block_bodied_main_with_strings_and_comments() {
    let mut cache = BTreeMap::new();
    let hash = Digest::from_bytes([11u8; 32]);
    let src = r#"
main(a: int = 1) {
    s = "escaped \" } brace {";
    /* nested /* } */ comment */
    // trailing }
    _ = (a, s);
}
after_main(x: int) -> int = x + 1;
//> after_main(41)
"#;
    let results = eval_pure_watch_probes(src, hash, &mut cache, SyntaxMode::DotAssign);
    assert_eq!(results.len(), 1);
    assert!(
        matches!(&results[0].status, WatchProbeStatus::Ok { surface, .. } if surface == "42"),
        "expected after_main(41) == 42, got {:?}",
        results[0].status
    );
}

#[test]
fn comment_only_edit_preserves_unit_image_hot_patch_epochs() {
    use crate::lsp_session::{LspSessionConfig, LspWorkspaceSession};

    let mut sess = LspWorkspaceSession::new(LspSessionConfig::default());
    let uri = "file:///preserve.zed";
    let v1 = "f(x: int) -> int = x + 1;\ng(x: int) -> int = x * 2;\nmain(n: int) -> int = f(n) + g(n);\n";
    let _ = sess.open_unit(uri, v1, &[]).expect("open");

    // 1. Single-function body edit increments hot_patch_count to 1 and f.epoch to 2.
    let v2 = "f(x: int) -> int = x * 3 + 2;\ng(x: int) -> int = x * 2;\nmain(n: int) -> int = f(n) + g(n);\n";
    let r2 = sess.apply_unit_edit(uri, v2).expect("edit 1");
    assert!(r2.unit_patch.is_some());
    let img_after_patch = sess.units[0].unit_image.as_ref().expect("img");
    assert_eq!(img_after_patch.hot_patch_count, 1);
    let f_epoch_before = img_after_patch
        .atoms
        .iter()
        .find(|a| a.name == "f")
        .expect("atom f")
        .epoch;
    assert_eq!(f_epoch_before, 2);

    // 2. Comment/whitespace-only edit shifts line numbers without changing atom hashes:
    //    must preserve `hot_patch_count == 1` and `f.epoch == 2` while refreshing `line`.
    let v3 = concat!(
        "// leading comment\n\n",
        "f(x: int) -> int = x * 3 + 2;\n",
        "g(x: int) -> int = x * 2;\n",
        "main(n: int) -> int = f(n) + g(n);\n",
    );
    let r3 = sess.apply_unit_edit(uri, v3).expect("comment edit");
    assert!(r3.unit_patch.is_none());
    let img_after_comment = sess.units[0].unit_image.as_ref().expect("img");
    assert_eq!(img_after_comment.hot_patch_count, 1);
    let f_atom = img_after_comment
        .atoms
        .iter()
        .find(|a| a.name == "f")
        .expect("atom f");
    assert_eq!(f_atom.epoch, 2);
    assert_eq!(f_atom.line, 3);

    // 3. Negative controls: renamed atom, added atom, and multi-function edit replace image cleanly.
    let v3_rename = concat!(
        "// leading comment\n\n",
        "f(x: int) -> int = x * 3 + 2;\n",
        "h(x: int) -> int = x * 2;\n",
        "main(n: int) -> int = f(n) + h(n);\n",
    );
    assert!(
        sess.apply_unit_edit(uri, v3_rename)
            .expect("rename")
            .unit_patch
            .is_none()
    );
    let v3_add = concat!(
        "// leading comment\n\n",
        "f(x: int) -> int = x * 3 + 2;\n",
        "g(x: int) -> int = x * 2;\n",
        "k(x: int) -> int = x;\n",
        "main(n: int) -> int = f(n) + g(n) + k(n);\n",
    );
    assert!(
        sess.apply_unit_edit(uri, v3_add)
            .expect("add")
            .unit_patch
            .is_none()
    );
    let v4 = concat!(
        "// leading comment\n\n",
        "f(x: int) -> int = x * 3 + x + 2;\n",
        "g(x: int) -> int = x * 2 + x + 1;\n",
        "k(x: int) -> int = x;\n",
        "main(n: int) -> int = f(n) + g(n) + k(n);\n",
    );
    let r4 = sess.apply_unit_edit(uri, v4).expect("multi edit");
    assert!(r4.unit_patch.is_none());
    assert_eq!(
        sess.units[0]
            .unit_image
            .as_ref()
            .expect("img")
            .hot_patch_count,
        0
    );

    // 4. Syntax-broken edit drops unit_image cleanly (`ReplaceImage` on empty unit),
    //    and `try_hot_patch_slot_image` falls back to `ReplaceImage` if `hot_patch_atom` fails.
    let mut bad_next = sess.units[0].unit_image.clone().expect("img before broken");
    bad_next.atoms[0].size = 0;
    assert!(matches!(
        sess.try_hot_patch_slot_image(0, &Some(bad_next)),
        crate::lsp_session::live_ops::SlotImageUpdate::ReplaceImage
    ));
    let r5 = sess
        .apply_unit_edit(uri, "f(x: int) -> = ;")
        .expect("broken edit");
    assert!(r5.unit_patch.is_none());
    assert!(sess.units[0].unit_image.is_none());

    // Live-patch error propagation (`apply_zed_source_edit` on broken unit + `live_invoke` arity err).
    let live_cfg = LspSessionConfig {
        live_patch_cap: Some(crate::live_patch::LivePatchCap::new(
            zed_rt::PortCaps::deny_all(),
            true,
        )),
        live_eval_cap: Some(crate::live_eval::LivePatchCap::new(1, "watch_test")),
        ..Default::default()
    };
    let mut live_sess = LspWorkspaceSession::new(live_cfg);
    let _ = live_sess
        .open_unit("file:///live_err.zed", "f(x: int) -> int = x + 1;\n", &[])
        .expect("open live");
    live_sess
        .live_patch_function("file:///live_err.zed", "f")
        .expect("initial patch");
    assert!(live_sess.invoke_live_function("f", &[]).is_err());
    let _ = live_sess
        .apply_unit_edit("file:///live_err.zed", "f(x: int) -> = ;")
        .expect("break live");
    assert!(
        live_sess
            .live_patch_function("file:///live_err.zed", "f")
            .is_err()
    );

    // 5. Transitive diamond dirty-cone propagation (`a -> b`, `a -> c`, `b -> c`, plus closed `d`)
    //    exercises closed-dependent skipping and duplicate/diamond `visited.insert` paths.
    let mut chain = LspWorkspaceSession::new(LspSessionConfig::default());
    let _ = chain
        .open_unit("file:///a.zed", "fa(x: int) -> int = x + 1;\n", &[])
        .expect("open a");
    let _ = chain
        .open_unit(
            "file:///b.zed",
            "fb(x: int) -> int = x + 2;\n",
            &["file:///a.zed"],
        )
        .expect("open b");
    let _ = chain
        .open_unit(
            "file:///c.zed",
            "fc(x: int) -> int = x + 3;\n",
            &["file:///b.zed", "file:///a.zed"],
        )
        .expect("open c");
    let _ = chain
        .open_unit(
            "file:///d.zed",
            "fd(x: int) -> int = x + 4;\n",
            &["file:///a.zed"],
        )
        .expect("open d");
    // Mark `d.zed` closed in place (keeping rev_dep entry) and add a self-edge `0` on `a`
    // to exercise both `visited.insert == false` and `if self.units[uidx].closed { continue; }`.
    chain.units[3].closed = true;
    chain.units[0].rev_deps.insert(0);
    // Mutate `b.zed`'s stored interface fingerprint so recompiling `b` sees `new_iface != old_iface`
    // and checks `c.zed` (already visited via `a -> c`) as well as newly queued `e.zed`.
    let _ = chain
        .open_unit(
            "file:///e.zed",
            "fe(x: int) -> int = x + 5;\n",
            &["file:///b.zed"],
        )
        .expect("open e");
    chain.units[1].interface_fingerprint = "stale-fingerprint".to_owned();
    let r_chain = chain
        .apply_unit_edit("file:///a.zed", "fa(x: int, y: int) -> int = x + y;\n")
        .expect("edit a");
    assert!(
        r_chain
            .downstream_recompiled
            .iter()
            .any(|u| u == "file:///b.zed")
    );
    assert!(
        r_chain
            .downstream_recompiled
            .iter()
            .any(|u| u == "file:///c.zed")
    );
    assert!(
        r_chain
            .downstream_recompiled
            .iter()
            .any(|u| u == "file:///e.zed")
    );
    assert!(
        !r_chain
            .downstream_recompiled
            .iter()
            .any(|u| u == "file:///d.zed")
    );
}
