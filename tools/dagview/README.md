# Live DAG Viewer (`zed-dev-dag`)

The live interactive viewer for [`docs/plan_dag.md`](../../docs/plan_dag.md)
now lives in the standalone repository and agent skill
[`zed-dev-dag`](https://github.com/zedlanguage/zed-dev-dag).

## Quick Start

```bash
git clone https://github.com/zedlanguage/zed-dev-dag.git
cd zed-dev-dag && npm install

# Serve Zed's live plan DAG on http://127.0.0.1:4317
node src/server.ts \
  --repo /path/to/zed-impl \
  --plan /path/to/zed-impl/docs/plan_dag.md \
  --port 4317
```

See the [`zed-dev-dag` README](https://github.com/zedlanguage/zed-dev-dag) for
all CLI flags, environment variables, and the Russian-doll / two-level DAG
skill documentation.
