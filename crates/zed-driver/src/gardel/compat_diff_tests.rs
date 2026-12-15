use zed_syntax::SyntaxMode;

use super::diff_compat_paths;

#[test]
fn diff_compat_rejects_leading_dash_git_option_injection() {
    let probe = std::env::temp_dir().join(format!("zed_compat_inject_{}", std::process::id()));
    let _ = std::fs::remove_file(&probe);
    let injected = format!("--output={}:HEAD", probe.display());
    assert!(diff_compat_paths(&injected, &injected, SyntaxMode::DotAssign).is_err());
    assert!(diff_compat_paths("-n:HEAD", "HEAD:Cargo.toml", SyntaxMode::DotAssign).is_err());
    assert!(!probe.exists());
}
