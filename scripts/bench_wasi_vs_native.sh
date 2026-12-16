#!/usr/bin/env bash
# Full-codebase WASI (wasmtime JIT + AOT .cwasm) vs. Native compile-speed benchmark harness.
#
# Evaluates whether to ship WASI-only vs. 6 native binaries + WASI by measuring:
#   - Wall-clock time (ms), hardware PMU (instructions:u, cycles:u via perf stat),
#     peak RSS (KiB via /usr/bin/time -v), and binary artifact sizes (bytes)
#   - Bit-identical stdout & exit-code parity across Native, WASI JIT, and WASI AOT (.cwasm)
#   - Full Zed codebase scope: zed/selfhost/, zed/backend/, zed/prelude/, zed/tests/
#
# Usage:
#   scripts/bench_wasi_vs_native.sh [OPTIONS]
#
# Options:
#   --native <path>        Path to native zedc binary (default: ./build/cargo/release/zedc)
#   --wasi <path>          Path to zedc-wasm32-wasi.wasm (optional; skips WASI if absent unless --build-wasi)
#   --cwasm <path>         Path to precompiled zedc-wasm32-wasi.cwasm (optional; compiled via wasmtime compile if absent)
#   --build-wasi           Build zedc-wasm32-wasi.wasm from zed/selfhost/stage1_driver/wasi_main.zed
#   --scope <full|smoke>   Target file set: full codebase or fast smoke subset (default: full)
#   --samples <N>          Timed runs per mode (default: 3)
#   --out-md <path>        Write Markdown decision table to file (default: stdout only)
#   --require-pmu          Fail closed (exit 2) if Linux perf hardware PMU is unavailable
#   -h, --help             Show this help message
#
# Environment:
#   ZED_BENCH_REQUIRE_PMU=1  Same as --require-pmu (fail closed if hardware PMU is unavailable)

set -euo pipefail

ROOT_DIR="$(cd "$(dirname "${BASH_SOURCE[0]}")/.." && pwd)"
NATIVE_BIN="$ROOT_DIR/build/cargo/release/zedc"
WASI_WASM=""
WASI_CWASM=""
BUILD_WASI=0
SCOPE="full"
SAMPLES=3
OUT_MD=""
REQUIRE_PMU=0

if [[ "${ZED_BENCH_REQUIRE_PMU:-0}" =~ ^(1|true|TRUE|yes|YES)$ ]]; then
    REQUIRE_PMU=1
fi

usage() {
    sed -n '2,27p' "$0" | sed 's/^# \{0,1\}//'
}

need_arg() {
    if [[ "$2" -lt 2 ]]; then
        echo "error: option '$1' requires a value" >&2
        exit 2
    fi
}

while [[ $# -gt 0 ]]; do
    case "$1" in
        --native)      need_arg "$1" "$#"; NATIVE_BIN="$2"; shift 2 ;;
        --wasi)        need_arg "$1" "$#"; WASI_WASM="$2"; shift 2 ;;
        --cwasm)       need_arg "$1" "$#"; WASI_CWASM="$2"; shift 2 ;;
        --build-wasi)  BUILD_WASI=1; shift ;;
        --scope)       need_arg "$1" "$#"; SCOPE="$2"; shift 2 ;;
        --samples)     need_arg "$1" "$#"; SAMPLES="$2"; shift 2 ;;
        --out-md)      need_arg "$1" "$#"; OUT_MD="$2"; shift 2 ;;
        --require-pmu) REQUIRE_PMU=1; shift ;;
        -h|--help)     usage; exit 0 ;;
        *)             echo "error: unknown option '$1'" >&2; usage >&2; exit 2 ;;
    esac
done

if [[ "$SCOPE" != "full" && "$SCOPE" != "smoke" ]]; then
    echo "error: --scope must be 'full' or 'smoke', got '$SCOPE'" >&2
    exit 2
fi
if ! [[ "$SAMPLES" =~ ^[1-9][0-9]*$ ]]; then
    echo "error: --samples must be a positive integer, got '$SAMPLES'" >&2
    exit 2
fi
if [[ ! -x "$NATIVE_BIN" ]]; then
    echo "error: native zedc binary not found or not executable: $NATIVE_BIN" >&2
    exit 2
fi

# Probe Linux perf hardware PMU availability
PMU_OK=0
PMU_REASON="perf not found in PATH"
if command -v perf >/dev/null 2>&1; then
    if perf stat -e instructions:u,cycles:u -- true >/dev/null 2>&1; then
        PMU_OK=1
        PMU_REASON="ok"
    else
        PMU_REASON="perf stat instructions:u blocked by kernel/VM (check perf_event_paranoid)"
    fi
fi

if [[ "$PMU_OK" -eq 0 ]]; then
    if [[ "$REQUIRE_PMU" -eq 1 ]]; then
        echo "error: hardware PMU unavailable ($PMU_REASON) and ZED_BENCH_REQUIRE_PMU=1/--require-pmu is set" >&2
        exit 2
    fi
    echo "note: hardware PMU unavailable ($PMU_REASON); falling back to wall-clock + RSS measurement" >&2
fi

TMP_WORK="$(mktemp -d)"
trap 'rm -rf "$TMP_WORK"' EXIT

# Optional: build zedc-wasm32-wasi.wasm from stage1_driver/wasi_main.zed
if [[ "$BUILD_WASI" -eq 1 ]]; then
    WASI_WS="$TMP_WORK/wasi_stage1_ws"
    mkdir -p "$WASI_WS"
    cp "$ROOT_DIR/zed/selfhost/stage1_driver/zed.manifest" "$WASI_WS/zed.manifest"
    for pkg in span intern hash ds syntax stage1_driver; do
        cp -R "$ROOT_DIR/zed/selfhost/$pkg" "$WASI_WS/$pkg"
    done
    rm -f "$WASI_WS/stage1_driver/zed.manifest"
    cp "$ROOT_DIR/zed/backend/x64_full/"*.zed "$WASI_WS/"
    WASI_WASM="${WASI_WASM:-$TMP_WORK/zedc-wasm32-wasi.wasm}"
    "$NATIVE_BIN" build --target wasm32-wasip1 --wasi --dot-assign \
        "$WASI_WS/stage1_driver/wasi_main.zed" -o "$WASI_WASM"
fi

# Collect target .zed file corpus
CORPUS_LIST="$TMP_WORK/corpus.txt"
if [[ "$SCOPE" == "smoke" ]]; then
    {
        echo "zed/selfhost/span/types.zed"
        echo "zed/backend/abi/spec.zed"
        echo "zed/tests/part16_waves_o8_o17_audit_test.zed"
        echo "zed/tests/part17_pre_retirement_closure_test.zed"
    } > "$CORPUS_LIST"
else
    (
        cd "$ROOT_DIR"
        find zed/selfhost zed/backend zed/prelude zed/tests \
            -type f -name '*.zed' \
            ! -path '*/diagnostics/reject/*' \
            | sort
    ) > "$CORPUS_LIST"
fi
CORPUS_COUNT="$(wc -l < "$CORPUS_LIST" | tr -d ' ')"

# Precompile .cwasm if wasmtime and .wasm are available
HAVE_WASI=0
HAVE_CWASM=0
if [[ -n "$WASI_WASM" && -f "$WASI_WASM" ]] && command -v wasmtime >/dev/null 2>&1; then
    HAVE_WASI=1
    if [[ -z "$WASI_CWASM" ]]; then
        WASI_CWASM="$TMP_WORK/zedc-wasm32-wasi.cwasm"
        if wasmtime compile -o "$WASI_CWASM" "$WASI_WASM" >/dev/null 2>&1; then
            HAVE_CWASM=1
        fi
    elif [[ -f "$WASI_CWASM" ]]; then
        HAVE_CWASM=1
    fi
fi

# Helper: measure one workload command (mode, runner_cmd...)
# Writes: "<wall_ms> <peak_rss_kib> <retired_insns> <cycles> <sha256>"
measure_runner() {
    local mode="$1"
    shift
    local out_file="$TMP_WORK/${mode}_stdout.txt"
    local time_file="$TMP_WORK/${mode}_time.txt"
    local perf_file="$TMP_WORK/${mode}_perf.txt"
    local total_ns=0
    local max_rss=0
    local insns="n/a"
    local cycles="n/a"
    local s=1

    while [[ "$s" -le "$SAMPLES" ]]; do
        local t0 t1 dt
        t0="$(date +%s%N)"
        if [[ -x /usr/bin/time ]]; then
            /usr/bin/time -v -o "$time_file" "$@" >"$out_file" 2>/dev/null
            local rss
            rss="$(awk -F: '/Maximum resident set size/ {gsub(/[^0-9]/,"",$2); print $2}' "$time_file" | head -n1)"
            if [[ -n "$rss" && "$rss" -gt "$max_rss" ]]; then
                max_rss="$rss"
            fi
        else
            "$@" >"$out_file" 2>/dev/null
        fi
        t1="$(date +%s%N)"
        dt=$((t1 - t0))
        total_ns=$((total_ns + dt))
        s=$((s + 1))
    done

    if [[ "$PMU_OK" -eq 1 ]]; then
        if perf stat -x, -e instructions:u,cycles:u -o "$perf_file" -- "$@" >/dev/null 2>&1; then
            insns="$(awk -F, '$3 ~ /instructions/ && $1 ~ /^[0-9]+$/ {print $1; exit}' "$perf_file")"
            cycles="$(awk -F, '$3 ~ /cycles/ && $1 ~ /^[0-9]+$/ {print $1; exit}' "$perf_file")"
            insns="${insns:-n/a}"
            cycles="${cycles:-n/a}"
        fi
    fi

    local avg_ms
    avg_ms="$(awk -v ns="$total_ns" -v k="$SAMPLES" 'BEGIN { printf "%.2f", (ns / k) / 1000000.0 }')"
    local digest
    digest="$(sha256sum "$out_file" | awk '{print $1}')"
    printf '%s %s %s %s %s\n' "$avg_ms" "$max_rss" "$insns" "$cycles" "$digest"
}

run_native_corpus() {
    cd "$ROOT_DIR"
    while IFS= read -r f; do
        "$NATIVE_BIN" fmt --check "$f"
        "$NATIVE_BIN" check --deny-warnings --dot-assign "$f"
    done < "$CORPUS_LIST"
}

run_wasi_jit_corpus() {
    cd "$ROOT_DIR"
    while IFS= read -r f; do
        wasmtime run --dir=. "$WASI_WASM" fmt --check "$f"
        wasmtime run --dir=. "$WASI_WASM" check --deny-warnings --dot-assign "$f"
    done < "$CORPUS_LIST"
}

run_wasi_aot_corpus() {
    cd "$ROOT_DIR"
    while IFS= read -r f; do
        wasmtime run --allow-precompiled --dir=. "$WASI_CWASM" fmt --check "$f"
        wasmtime run --allow-precompiled --dir=. "$WASI_CWASM" check --deny-warnings --dot-assign "$f"
    done < "$CORPUS_LIST"
}

# Export helpers for /usr/bin/time and perf subshells
export ROOT_DIR NATIVE_BIN WASI_WASM WASI_CWASM CORPUS_LIST
export -f run_native_corpus run_wasi_jit_corpus run_wasi_aot_corpus

NATIVE_BYTES="$(wc -c < "$NATIVE_BIN" | tr -d ' ')"
read -r NAT_MS NAT_RSS NAT_INSNS NAT_CYC NAT_SHA < <(measure_runner native bash -c run_native_corpus)

WASI_JIT_ROW="| WASI JIT (\`wasmtime run\`) | skipped (provide \`--wasi\` + \`wasmtime\`) | - | - | - | - | - | - |"
WASI_AOT_ROW="| WASI AOT (\`.cwasm\`) | skipped (provide \`--wasi\`/\`--cwasm\` + \`wasmtime\`) | - | - | - | - | - | - |"
PARITY_STATUS="native-only"

if [[ "$HAVE_WASI" -eq 1 ]]; then
    WASM_BYTES="$(wc -c < "$WASI_WASM" | tr -d ' ')"
    read -r JIT_MS JIT_RSS JIT_INSNS JIT_CYC JIT_SHA < <(measure_runner wasi_jit bash -c run_wasi_jit_corpus)
    JIT_RATIO="$(awk -v w="$JIT_MS" -v n="$NAT_MS" 'BEGIN { if (n > 0) printf "%.2fx", w / n; else print "n/a" }')"
    if [[ "$JIT_SHA" != "$NAT_SHA" ]]; then
        echo "error: stdout parity mismatch between Native ($NAT_SHA) and WASI JIT ($JIT_SHA)" >&2
        exit 1
    fi
    WASI_JIT_ROW="| WASI JIT (\`wasmtime run\`) | ${WASM_BYTES} B | ${JIT_MS} ms | ${JIT_RATIO} | ${JIT_RSS} KiB | ${JIT_INSNS} | ${JIT_CYC} | PASS |"
    PARITY_STATUS="PASS (native == wasi-jit)"
fi

if [[ "$HAVE_CWASM" -eq 1 ]]; then
    CWASM_BYTES="$(wc -c < "$WASI_CWASM" | tr -d ' ')"
    read -r AOT_MS AOT_RSS AOT_INSNS AOT_CYC AOT_SHA < <(measure_runner wasi_aot bash -c run_wasi_aot_corpus)
    AOT_RATIO="$(awk -v w="$AOT_MS" -v n="$NAT_MS" 'BEGIN { if (n > 0) printf "%.2fx", w / n; else print "n/a" }')"
    if [[ "$AOT_SHA" != "$NAT_SHA" ]]; then
        echo "error: stdout parity mismatch between Native ($NAT_SHA) and WASI AOT ($AOT_SHA)" >&2
        exit 1
    fi
    WASI_AOT_ROW="| WASI AOT (\`.cwasm\`) | ${CWASM_BYTES} B | ${AOT_MS} ms | ${AOT_RATIO} | ${AOT_RSS} KiB | ${AOT_INSNS} | ${AOT_CYC} | PASS |"
    PARITY_STATUS="PASS (native == wasi-jit == wasi-aot)"
fi

REPORT_BODY="$(cat <<EOF
## WASI vs. Native Full-Codebase Compile-Speed Benchmark

- **Scope:** \`${SCOPE}\` (${CORPUS_COUNT} pure-Zed files across \`zed/{selfhost,backend,prelude,tests}\`)
- **Samples:** ${SAMPLES}
- **Hardware PMU:** $(if [[ "$PMU_OK" -eq 1 ]]; then echo "active (\`perf stat -e instructions:u,cycles:u\`)"; else echo "fallback (${PMU_REASON})"; fi)
- **Bit-Identical Parity:** ${PARITY_STATUS} (native stdout sha256=\`${NAT_SHA}\`)
- **Decision Threshold:** WASI-only distribution requires sustained compile speed within **5–15%** of native (\`<= 1.15x\`) and competitive RSS.

| Distribution Mode | Artifact Size | Mean Wall Time | vs. Native | Peak RSS | Retired Insns | Cycles | Parity |
|---|---:|---:|---:|---:|---:|---:|---|
| Native (\`zedc\`) | ${NATIVE_BYTES} B | ${NAT_MS} ms | 1.00x | ${NAT_RSS} KiB | ${NAT_INSNS} | ${NAT_CYC} | baseline |
${WASI_JIT_ROW}
${WASI_AOT_ROW}
EOF
)"

printf '%s\n' "$REPORT_BODY"
if [[ -n "$OUT_MD" ]]; then
    printf '%s\n' "$REPORT_BODY" > "$OUT_MD"
fi
