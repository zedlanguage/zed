//! Compare the complete unit diagnostics to the independent source audits.

#![forbid(unsafe_code)]

use zed_check::erased::check_unit_erased;
use zed_check::obligations::{CheckBuildPolicy, check_unit_obligations};
use zed_check::{CheckConfig, check_module_source_with_config};
use zed_intern::Interner;
use zed_span::FileId;

pub fn assert_type_valid(label: &str, src: &str) {
    let mut i = Interner::new();
    let (parsed, resolved, typed) =
        check_module_source_with_config(FileId(0), src, &mut i, CheckConfig::UNIFORM_BLOCKS);
    assert!(parsed.errors.is_empty(), "{label}: {:?}", parsed.errors);
    assert!(resolved.errors.is_empty(), "{label}: {:?}", resolved.errors);
    let mut expected = check_unit_obligations(
        &parsed.arena,
        &parsed.top_decls,
        &i,
        Some(src),
        CheckBuildPolicy::DEFAULT,
    )
    .diagnostics;
    expected.extend(check_unit_erased(&parsed.arena, &parsed.top_decls, &i).diagnostics());
    expected.sort();
    let mut actual = typed.diags.as_slice().to_vec();
    actual.sort();
    assert_eq!(actual, expected, "{label}");
}
