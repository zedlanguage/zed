#!/usr/bin/env bash
# Shared-VM low-RAM build environment powered by Mr. Boxington (`mbx` v2.2.0).
#
# Source this script from any checkout on a shared Linux x86_64 VM:
#   source scripts/sandbox_mbx_env.sh
#
# What it gives sibling checkouts sharing `ZED_SHARED_ROOT` (default `/working_dir`):
#   1. Content-addressed hardlink cache (`MBX_CACHE_DIR`) + `MBX_SHARE_WORKSPACE_ROOT=true`:
#      external crates and unchanged workspace crates compile ONCE per VM and restore via
#      0-byte hard links into each checkout's own isolated `build/cargo` (zero fingerprint
#      thrashing even when sibling checkouts have overlapping edits).
#   2. Machine-wide cross-process CPU + memory + Linux PSI pressure scheduler (`mbx`):
#      cache hits restore immediately without blocking; real `rustc` cache misses and test
#      runs stay within `MBX_SCHEDULER_MEMORY` (default 4.5GiB) and `MBX_SCHEDULER_CPUS=2`.
#   3. Automatic self-pruning disk budget (`8GiB` max total, `>= 3GiB` free floor) and
#      canonical low-RAM Cargo/Rustc flags so all sibling checkouts share identical cache keys.
#   4. Automatic fallback to `flock` + shared `CARGO_TARGET_DIR` if `mbx` cannot be installed.

_zed_shared_root="${ZED_SHARED_ROOT:-/working_dir}"
_zed_mbx_ver="v2.2.0"
case "$(uname -m)" in
  aarch64|arm64)
    _zed_mbx_arc="mbx-aarch64-unknown-linux-musl.tar.gz"
    _zed_mbx_sha256="e333266aef198510fd0547ad9237b6bd3895337c7d1208e0b5aa16817e057464"
    ;;
  *)
    _zed_mbx_arc="mbx-x86_64-unknown-linux-musl.tar.gz"
    _zed_mbx_sha256="da6408db1e6f546a7193efc2f9400912d801790c9e9a36ec269bdc39a053e1cc"
    ;;
esac
_zed_mbx_root="${_zed_shared_root}/.mbx"
_zed_mbx_bin="${_zed_mbx_root}/bin/mbx"
_zed_mbx_shim_dir="${_zed_mbx_root}/data/mbx/bin"

mkdir -p "${_zed_mbx_root}/bin" "${_zed_mbx_root}/cache" "${_zed_mbx_root}/data" \
  "${_zed_mbx_root}/cfg" "${_zed_mbx_root}/zed-aot-rt" "${_zed_shared_root}/.zed_shared_bin" 2>/dev/null || true

# Canonical low-RAM flags kept identical across every sibling checkout so mbx action keys match.
export CARGO_INCREMENTAL=0
export CARGO_PROFILE_DEV_DEBUG=0
export CARGO_PROFILE_TEST_DEBUG=0
export CARGO_PROFILE_BENCH_TEST_DEBUG=0
export CARGO_PROFILE_DEV_CODEGEN_UNITS=64
export CARGO_PROFILE_TEST_CODEGEN_UNITS=64
export CARGO_PROFILE_BENCH_TEST_CODEGEN_UNITS=16
export RUSTFLAGS='-C link-arg=-fuse-ld=lld -C link-arg=-Wl,--threads=1'
export ZED_AOT_RT_LOW_MEM=1
export ZED_AOT_RT_CACHE_DIR="${_zed_mbx_root}/zed-aot-rt"

if [ ! -x "${_zed_mbx_bin}" ] || [ ! -x "${_zed_mbx_shim_dir}/cargo" ]; then
  if command -v flock >/dev/null 2>&1 && command -v curl >/dev/null 2>&1; then
    flock "${_zed_mbx_root}/install.lock" bash -c '
      set -euo pipefail
      mbx_root="$1"; ver="$2"; arc="$3"; want_sha="$4"
      mbx_bin="${mbx_root}/bin/mbx"
      shim_cargo="${mbx_root}/data/mbx/bin/cargo"
      if [ ! -x "${mbx_bin}" ]; then
        tmp="$(mktemp -d "${mbx_root}/dl.XXXXXX")"
        trap "rm -rf -- \"${tmp}\"" EXIT
        url="https://github.com/jdx/mr-boxington/releases/download/${ver}/${arc}"
        curl -fsSL --connect-timeout 15 --max-time 90 "${url}" -o "${tmp}/${arc}"
        printf "%s  %s\n" "${want_sha}" "${tmp}/${arc}" | sha256sum --check --strict - >/dev/null
        tar -xzf "${tmp}/${arc}" -C "${tmp}"
        chmod +x "${tmp}/mbx"
        mv "${tmp}/mbx" "${mbx_bin}.tmp.$$"
        mv -f "${mbx_bin}.tmp.$$" "${mbx_bin}"
      fi
      if [ ! -x "${shim_cargo}" ]; then
        XDG_DATA_HOME="${mbx_root}/data" \
        XDG_CONFIG_HOME="${mbx_root}/cfg" \
        XDG_CACHE_HOME="${mbx_root}/cache" \
        "${mbx_bin}" setup --yes >/dev/null 2>&1 || true
      fi
    ' _ "${_zed_mbx_root}" "${_zed_mbx_ver}" "${_zed_mbx_arc}" "${_zed_mbx_sha256}" || true
  fi
fi

if [ -x "${_zed_mbx_bin}" ] && [ -x "${_zed_mbx_shim_dir}/cargo" ]; then
  export MBX_CACHE_DIR="${_zed_mbx_root}/cache"
  export MBX_SHIMS_DIR="${PWD}/build/mbx_shims"
  mkdir -p "${MBX_SHIMS_DIR}" 2>/dev/null || true
  export MBX_SHARE_WORKSPACE_ROOT=true
  export MBX_SHARE_OUT_DIR=true
  export MBX_RESTORE_HARDLINK=true
  export MBX_STORE_HARDLINK=true
  export MBX_INCREMENTAL=false
  export MBX_LEARNED_INCREMENTAL=false
  export MBX_SHARED_INCREMENTAL=false
  export MBX_CACHE_LINKS=true
  export MBX_CC=true
  export MBX_SCHEDULER=true
  export MBX_SCHEDULER_CPUS="${ZED_MBX_CPUS:-2}"
  export MBX_SCHEDULER_MEMORY="${ZED_MBX_MEMORY:-4.5GiB}"
  export MBX_SCHEDULER_PRESSURE=true
  export MBX_SCHEDULER_TESTS=true
  export MBX_GC_AUTO=true
  export MBX_GC_MAX_TOTAL_SIZE="${ZED_MBX_MAX_SIZE:-8GiB}"
  export MBX_GC_MIN_FREE_SIZE="${ZED_MBX_MIN_FREE:-3GiB}"
  export MBX_GC_INTERVAL=3m
  export MBX_TARGET_SEED=true
  export MBX_TARGET_VIEWS=true
  export MBX_TARGET_LANES=true
  export MBX_TARGET_MAX_EXECUTABLE_BUILDS=1
  export MBX_TARGET_PRUNE_OUTDATED_DEPENDENCIES=true
  export MBX_DISPLAY=plain
  export CARGO_BUILD_JOBS="${ZED_MBX_CPUS:-2}"
  unset CARGO_TARGET_DIR
  case ":${PATH}:" in
    *":${_zed_mbx_shim_dir}:"*) ;;
    *) export PATH="${_zed_mbx_shim_dir}:${_zed_mbx_root}/bin:${PATH}" ;;
  esac
  zed_cargo() { cargo "$@"; }
  zed_reserve_run() {
    local mem="$1"; shift
    "${_zed_mbx_bin}" reserve --memory "${mem}" --cpus 1 -- "$@"
  }
  echo "zed sandbox build env: mbx active ($( "${_zed_mbx_bin}" --version ), cache=${MBX_CACHE_DIR}, mem=${MBX_SCHEDULER_MEMORY}, cpus=${MBX_SCHEDULER_CPUS}, gc=${MBX_GC_MAX_TOTAL_SIZE})"
else
  # Fail-safe fallback if GitHub Releases is unreachable in this sandbox.
  export CARGO_BUILD_JOBS=1
  export CARGO_TARGET_DIR="${_zed_shared_root}/.zed_shared_target"
  zed_cargo() { flock "${_zed_shared_root}/.zed_cargo.lock" cargo "$@"; }
  zed_reserve_run() {
    shift
    flock "${_zed_shared_root}/.zed_cargo.lock" "$@"
  }
  echo "zed sandbox build env: mbx unavailable, fell back to flock + CARGO_TARGET_DIR=${CARGO_TARGET_DIR}"
fi
