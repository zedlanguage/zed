// Serves the live plan view on http://127.0.0.1:4317 (PORT overrides the port).
// Run with `node tools/dagview/server.ts`. Node strips TypeScript types natively.
//
// Reads docs/plan_dag.md as the authoritative plan, plus git refs and
// /proc/loadavg. Optional external log/ledger paths are read only when
// explicitly configured via DAGVIEW_WT / DAGVIEW_QUESTIONS environment vars.
// Lays out the plan graph when the page posts to /api/layout (see layout.ts)
// and pushes SSE notifications on /api/events when docs/plan_dag.md changes.

import { execFile } from "node:child_process";
import { watch } from "node:fs";
import { mkdir, open, readFile, stat, writeFile } from "node:fs/promises";
import { createServer } from "node:http";
import type { IncomingMessage, ServerResponse } from "node:http";
import { stripTypeScriptTypes } from "node:module";
import { basename, dirname, join, resolve } from "node:path";
import { promisify } from "node:util";
import {
  buildGraph,
  CommitList,
  lastLanding,
  shapeProblems,
  parseLedger,
  parseLog,
  parsePlan,
  parseQuestions,
  parseSubPlan,
  parseWaveHint,
  resolveId,
  summarizeGraph,
} from "./state.ts";
import { Layouts, layoutInWorker } from "./layout.ts";
import type { Graph } from "./layout.ts";

const here = import.meta.dirname;
const repo = process.env.DAGVIEW_REPO ?? resolve(here, "../..");
const work = process.env.DAGVIEW_WT ?? "";
const spec = process.env.DAGVIEW_SPEC ?? "";
const questions = process.env.DAGVIEW_QUESTIONS ?? "";
const port = Number(process.env.PORT ?? 4317);
const run = promisify(execFile);

async function text(path: string): Promise<string> {
  if (path === "") return "";
  try {
    return await readFile(path, "utf8");
  } catch {
    return "";
  }
}

async function tailText(path: string, bytes: number): Promise<string> {
  if (path === "") return "";
  let f;
  try {
    f = await open(path, "r");
    const { size } = await f.stat();
    const start = Math.max(0, size - bytes);
    const buf = Buffer.alloc(size - start);
    const { bytesRead } = await f.read(buf, 0, buf.length, start);
    return buf.subarray(0, bytesRead).toString("utf8");
  } catch {
    return "";
  } finally {
    await f?.close();
  }
}

async function git(...args: string[]): Promise<string | null> {
  return gitIn(repo, ...args);
}

async function gitIn(dir: string, ...args: string[]): Promise<string | null> {
  try {
    return (await run("git", ["-C", dir, ...args])).stdout.trim();
  } catch {
    return null;
  }
}

const watchedRepos = spec !== "" ? [repo, spec] : [repo];
const onOrigin = new Map(watchedRepos.map((dir) => [dir, new CommitList()]));
let originUpdate: Promise<void> = Promise.resolve();

function updateOrigin(): Promise<void> {
  originUpdate = originUpdate.then(() =>
    Promise.all(
      [...onOrigin].map(async ([dir, list]) => {
        const tip = await gitIn(dir, "rev-parse", "origin/main");
        if (tip === null || tip === list.tip) return;
        const forward =
          list.tip !== "" &&
          (await gitIn(dir, "merge-base", "--is-ancestor", list.tip, tip)) !== null;
        try {
          const { stdout } = await run(
            "git",
            ["-C", dir, "rev-list", forward ? `${list.tip}..${tip}` : tip],
            { maxBuffer: 1 << 28 },
          );
          const hashes = stdout.split("\n");
          if (forward) list.add(hashes, tip);
          else list.reset(hashes, tip);
        } catch (err) {
          console.error(`listing origin/main in ${dir} failed:`, err);
        }
      }),
    ).then(() => {}),
  );
  return originUpdate;
}

async function state() {
  const [plan, logText, ledgerText, questionsText, landings, loadavg, origin, main, ahead] =
    await Promise.all([
      text(join(repo, "docs/plan_dag.md")),
      work !== "" ? text(join(work, "running-log.md")) : Promise.resolve(""),
      work !== "" ? text(join(work, "ledger.jsonl")) : Promise.resolve(""),
      text(questions),
      work !== "" ? tailText(join(work, "landings.log"), 4096) : Promise.resolve(""),
      text("/proc/loadavg"),
      git("rev-parse", "--short", "origin/main"),
      git("rev-parse", "--short", "main"),
      git("rev-list", "--count", "origin/main..main"),
    ]);
  const log = parseLog(logText);
  const ledger = parseLedger(ledgerText);
  await updateOrigin();
  const now = Date.now();
  const { nodes, problems, dropped, outside } = buildGraph({
    plan: parsePlan(plan),
    subplan: parseSubPlan(plan),
    log,
    ledger,
    onOrigin: (c) => [...onOrigin.values()].some((l) => l.has(c)),
    now,
    held: parseQuestions(questionsText),
  });
  const summary = summarizeGraph(nodes, parseWaveHint(plan));
  return {
    now,
    summary,
    nodes,
    log: log.slice(-60).reverse(),
    problems: [...problems, ...shapeProblems(nodes)],
    dropped,
    outside,
    machine: {
      load: loadavg.split(" ").slice(0, 3).join(" "),
      landing: lastLanding(landings),
      origin,
      main,
      ahead: Number(ahead ?? 0),
    },
  };
}

const page = `<!doctype html>
<html lang="en"><head><meta charset="utf-8"><title>Zed plan</title>
<meta name="viewport" content="width=device-width, initial-scale=1">
<link rel="stylesheet" href="/style.css"></head>
<body><script type="module" src="/client.js"></script></body></html>`;

const listeners = new Set<ServerResponse>();
let changeTimer: ReturnType<typeof setTimeout> | null = null;
function changed(): void {
  if (changeTimer) clearTimeout(changeTimer);
  changeTimer = setTimeout(() => {
    changeTimer = null;
    for (const res of listeners) res.write("data: change\n\n");
  }, 250);
}

function watchNames(dir: string, names: string[]): void {
  if (dir === "") return;
  try {
    watch(dir, (_, name) => {
      if (name !== null && names.includes(String(name))) changed();
    });
  } catch (err) {
    console.error(`not watching ${dir}:`, err);
  }
}
watchNames(join(repo, "docs"), ["plan_dag.md"]);
// Lightweight mtime safety fallback in case an atomic rename coalesces fs.watch events.
const planPath = join(repo, "docs/plan_dag.md");
let lastPlanSig = "";
setInterval(async () => {
  try {
    const s = await stat(planPath);
    const sig = `${s.mtimeMs}:${s.size}`;
    if (lastPlanSig !== "" && sig !== lastPlanSig) changed();
    lastPlanSig = sig;
  } catch {
    // Ignore transient atomic-replace window.
  }
}, 2000).unref();

// Periodic SSE keepalive so browser tabs stay connected across idle periods.
setInterval(() => {
  for (const res of listeners) res.write(": ping\n\n");
}, 25_000).unref();
if (work !== "") {
  watchNames(work, ["running-log.md", "ledger.jsonl", "landings.log"]);
}
if (questions !== "") {
  watchNames(dirname(questions), [basename(questions)]);
}
for (const dir of watchedRepos) {
  watchNames(join(dir, ".git"), ["packed-refs"]);
  watchNames(join(dir, ".git/refs/heads"), ["main"]);
  watchNames(join(dir, ".git/refs/remotes/origin"), ["main"]);
}

const savedLayouts = process.env.DAGVIEW_LAYOUTS ?? join(repo, "build/dagview-layouts.json");
const layouts = new Layouts(
  async (g, prev) => {
    const t0 = Date.now();
    console.log(
      `${new Date(t0).toISOString()} layout started: ${g.nodes.length} nodes, ${g.edges.length} edges`,
    );
    const l = await layoutInWorker(g, prev);
    console.log(`${new Date().toISOString()} layout finished in ${Date.now() - t0} ms: ${l.key}`);
    return l;
  },
  JSON.parse(await readFile(savedLayouts, "utf8").catch(() => "{}")),
  (done) => {
    changed();
    void mkdir(dirname(savedLayouts), { recursive: true })
      .then(() => writeFile(savedLayouts, JSON.stringify(done)))
      .catch((err) => console.error(`saving layouts failed:`, err));
  },
);

async function body(req: IncomingMessage): Promise<string> {
  const parts: Buffer[] = [];
  for await (const part of req) parts.push(part as Buffer);
  return Buffer.concat(parts).toString("utf8");
}

const server = createServer(async (req, res) => {
  const url = new URL(req.url ?? "/", "http://localhost");
  const send = (type: string, body: string, status = 200) => {
    res.writeHead(status, { "content-type": type, "cache-control": "no-store" });
    res.end(body);
  };
  try {
    switch (url.pathname) {
      case "/":
        return send("text/html; charset=utf-8", page);
      case "/style.css":
        return send("text/css; charset=utf-8", await readFile(join(here, "style.css"), "utf8"));
      case "/client.js":
        return send(
          "text/javascript; charset=utf-8",
          stripTypeScriptTypes(await readFile(join(here, "client.ts"), "utf8")),
        );
      case "/api/events":
        res.writeHead(200, { "content-type": "text/event-stream", "cache-control": "no-store" });
        res.write("retry: 2000\n\n");
        listeners.add(res);
        req.on("close", () => listeners.delete(res));
        return;
      case "/api/state":
        return send("application/json", JSON.stringify(await state()));
      case "/api/layout": {
        if (req.method === "GET") {
          return send(
            "application/json",
            JSON.stringify(layouts.status(url.searchParams.get("mode") ?? "all")),
          );
        }
        const { mode, graph } = JSON.parse(await body(req)) as { mode: string; graph: Graph };
        return send("application/json", JSON.stringify(layouts.request(mode, graph)));
      }
      case "/api/log": {
        const id = url.searchParams.get("id") ?? "";
        const known = new Map(
          parsePlan(await text(join(repo, "docs/plan_dag.md"))).map((r) => [
            r.id.toLowerCase(),
            r.id,
          ]),
        );
        const logText = work !== "" ? await text(join(work, "running-log.md")) : "";
        const lines = parseLog(logText).filter((e) => resolveId(e.id, known)?.id === id);
        return send("application/json", JSON.stringify(lines));
      }
      default:
        return send("text/plain", "not found", 404);
    }
  } catch (err) {
    return send("text/plain", String(err), 500);
  }
});

server.listen(port, "127.0.0.1", () => console.log(`http://127.0.0.1:${port}/`));
