//! Regression: `zedc size` on `.zed` source must attribute emitted `zed_fn_K` /
//! `zed_entry_K` symbols against the executable-shaken module that
//! `emit_aot_object` actually lowers, never against the pre-shake residual
//! module (whose `FuncId`s still count unused exported functions).

use zed_driver::{SizeReport, size_source};

type TestRes = Result<(), Box<dyn std::error::Error>>;

const SRC: &str = "\
unused_a(x: int) -> int = x * 3 + 1;

unused_b(x: int) -> int = x * 5 + 2;

helper_used(x: int) -> int = loop i {
  initial acc = 0;
  while i < x;
  acc' = acc + i * i;
  acc'
};

unused_c(x: int) -> int = x * 7 + 3;

main(m: MainArgs) -> int {
  n = m.args.len;
  helper_used(n + 10)
}
";

fn fn_items(rep: &SizeReport) -> Vec<(String, String, String)> {
    rep.items
        .iter()
        .filter(|i| i.symbol.starts_with("zed_fn_") || i.symbol.starts_with("zed_entry_"))
        .map(|i| {
            (
                i.symbol.clone(),
                i.display_name.clone(),
                i.retention_reason.clone(),
            )
        })
        .collect()
}

#[test]
fn size_attributes_emitted_symbols_against_shaken_module() -> TestRes {
    let rep = size_source("size_probe.zed", SRC)?;
    let items = fn_items(&rep);
    assert!(!items.is_empty(), "no compiled function symbols: {rep:?}");
    for (sym, display, reason) in &items {
        assert!(
            !display.contains("unused_") && !reason.contains("unused_"),
            "`{sym}` attributed to a function the executable shake removed: \
             display=`{display}` reason=`{reason}`"
        );
    }
    assert!(
        items
            .iter()
            .any(|(s, d, r)| s.starts_with("zed_fn_") && d == "main" && r == "entry `main`"),
        "entry `main` must be attributed to its own `zed_fn_K`: {items:?}"
    );
    assert!(
        items.iter().any(|(s, d, r)| s.starts_with("zed_fn_")
            && d == "helper_used"
            && r == "entry `main` -> helper_used"),
        "`helper_used` must be retained via `main`: {items:?}"
    );
    Ok(())
}

/// Negative control: when nothing is shaken (every function reachable from
/// `main`), attribution is unchanged and names every function exactly once.
#[test]
fn size_attribution_unchanged_when_nothing_is_shaken() -> TestRes {
    let src = "\
helper_used(x: int) -> int = loop i {
  initial acc = 0;
  while i < x;
  acc' = acc + i * i;
  acc'
};

main(m: MainArgs) -> int {
  n = m.args.len;
  helper_used(n + 10)
}
";
    let rep = size_source("size_all_live.zed", src)?;
    let items = fn_items(&rep);
    let names: Vec<&str> = items
        .iter()
        .filter(|(s, _, _)| s.starts_with("zed_fn_"))
        .map(|(_, d, _)| d.as_str())
        .collect();
    assert_eq!(
        names.iter().filter(|d| **d == "main").count(),
        1,
        "{items:?}"
    );
    assert_eq!(
        names.iter().filter(|d| **d == "helper_used").count(),
        1,
        "{items:?}"
    );
    Ok(())
}
