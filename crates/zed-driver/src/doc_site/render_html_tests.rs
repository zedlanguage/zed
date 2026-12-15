use super::sanitize_link_url;

#[test]
fn sanitize_link_url_blocks_backslash_open_redirects_and_allows_safe_hrefs() {
    for bad in [
        "/\\evil.com",
        "\\/evil.com",
        "\\\\evil.com",
        "//evil.com",
        " /\\\t evil.com/path ",
        "javascript:alert(1)",
        "java\\script:alert(1)",
    ] {
        assert_eq!(
            sanitize_link_url(bad),
            "#",
            "expected `{bad}` to be blocked"
        );
    }
    for good in [
        "/docs/index.html",
        "./local.html",
        "../up/mod.html",
        "#item-add",
        "https://example.org/spec",
        "mailto:team@example.org",
    ] {
        assert_eq!(sanitize_link_url(good), good);
    }
}
