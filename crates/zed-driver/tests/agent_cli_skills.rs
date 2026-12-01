//! Embedded skill doc-fence verification and `zedc skills` contract tests.

use std::error::Error;

use zed_driver::{
    CompileConfig, DiagFormat, DocFenceMode, EMBEDDED_SKILLS, RunConfig, compile_source,
    extract_doc_fences, get_skill_topic, render_skill_slice, render_skills_list, run_jit,
};

type TestRes = Result<(), Box<dyn Error>>;

#[test]
fn embedded_skills_doc_fences_parse_typecheck_and_run() -> TestRes {
    let mut total_fences = 0usize;
    let mut positive_fences = 0usize;
    let mut fail_fences = 0usize;

    for topic in EMBEDDED_SKILLS {
        let fences = extract_doc_fences(topic.id, topic.content);
        assert!(
            !fences.is_empty(),
            "skill topic `{}` must include executable zed doc fences",
            topic.id
        );
        for fence in fences {
            total_fences += 1;
            let name = format!("skill_{}_fence_{}.zed", fence.topic, fence.index);
            match fence.mode {
                DocFenceMode::Check | DocFenceMode::NoRun => {
                    positive_fences += 1;
                    let unit = compile_source(&name, &fence.source, CompileConfig::default())?;
                    assert!(
                        !unit.has_errors(),
                        "doc fence {}:{} ({}) failed to type-check:\n{}\nsource:\n{}",
                        fence.topic,
                        fence.line,
                        name,
                        unit.render_diagnostics(DiagFormat::Plain),
                        fence.source
                    );
                    if fence.mode == DocFenceMode::Check
                        && unit
                            .residual()
                            .and_then(|r| r.residual_module.entry)
                            .is_some()
                    {
                        let run = run_jit(&unit, &RunConfig::default(), None)?;
                        assert_eq!(run.live_objects, 0, "RC leak in doc fence {name}");
                    }
                }
                DocFenceMode::ExpectFail => {
                    fail_fences += 1;
                    let unit = compile_source(&name, &fence.source, CompileConfig::default())?;
                    assert!(
                        unit.has_errors(),
                        "negative doc fence {}:{} unexpectedly compiled cleanly",
                        fence.topic,
                        fence.line
                    );
                }
                DocFenceMode::Pseudo => {}
            }
        }
    }
    assert!(
        total_fences >= 10,
        "expected >= 10 skill doc fences, got {total_fences}"
    );
    assert!(positive_fences >= 9);
    assert!(fail_fences >= 1);

    let list_plain = render_skills_list(false);
    let list_json = render_skills_list(true);
    assert!(list_plain.contains("ring=R3") && list_plain.contains("collections"));
    assert!(list_json.contains("\"schema\":\"zedc.skills.list.v1\""));

    let full = get_skill_topic("types", None)?;
    assert!(render_skill_slice(&full, false).contains("Set-Theoretic Unions"));
    assert!(render_skill_slice(&full, true).contains("\"schema\":\"zedc.skills.get.v1\""));

    let sec = get_skill_topic("types", Some("Structs"))?;
    assert!(sec.content.contains("shift_x") && !sec.content.contains("LookupResult"));

    assert!(get_skill_topic("no-such-topic", None).is_err());
    assert!(get_skill_topic("core", Some("nonexistent-heading")).is_err());
    Ok(())
}
