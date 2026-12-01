# Zed Agent CLI Workflow (`R3`)

## Plain-Text-First and `--json` Everywhere

Canonical `.zed` files are the sole source of truth. Every `zedc` inspection
command defaults to concise, ANSI-free plain text and accepts `--json` for
schema-versioned automation.

## Recommended Agent Loop

1. `zedc skills list` / `zedc skills get <topic> [--section <prefix>]` — read version-locked reference docs from the installed compiler.
2. `zedc dev <file> [--json]` — single-shot stateless snapshot returning `unit_hash`, diagnostics, declaration outline, resolved symbols, and interface fingerprints.
3. `zedc view <file> --outline --handles` / `--decl <name|#handle>` / `--around <line> --radius <n>` — scoped token-budgeted source reads.
4. `zedc query <file> --refs <name>` / `--calls <name>` / `--handle <id>` — resolved reference and call-graph queries.
5. `zedc edit <file> --expect-hash <blake3> (--replace-decl | --rename | --add-param) [--dry-run]` — hash-guarded atomic semantic edits validated by `zed-check` and formatted canonically before writing.
6. `zedc check <file> --fix-plan [--max-safety <tier>] [--json]` and `zedc explain <rule-id> [--json]` — inspect non-applying repair plans and offline rule contracts.
7. `zedc mem <file> [--json]`, `zedc size <file-or-bin> [--json]`, and `zedc targets [--json]` — audit Perceus RC plans, `< 1 MB` binary retention chains, and target capability readiness.

## Minimal Verified Entry Unit

```zed
helper(x: int) -> int = x + 1;

main() -> int = helper(41);
```
