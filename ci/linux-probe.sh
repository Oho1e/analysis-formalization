#!/usr/bin/env bash
set -euo pipefail

module=$1
shift
mkdir -p diagnostics

{
  printf 'Revision: '
  git rev-parse HEAD
  lean --version
  lake --version
  sha256sum lean-toolchain lake-manifest.json
  uname -srm
} | tee diagnostics/environment.log

lake exe cache get "$@" 2>&1 | tee diagnostics/cache.log

snapshot_memory() {
  free -m
  for name in memory.current memory.peak memory.events memory.max; do
    path="/sys/fs/cgroup/$name"
    if [[ -r "$path" ]]; then
      printf '\n%s\n' "$path"
      cat "$path"
    fi
  done
}

snapshot_memory > diagnostics/memory-before.log
trap 'snapshot_memory > diagnostics/memory-after.log' EXIT
if [[ "$module" == --imports-only ]]; then
  printf 'import %s\n' "$@" > diagnostics/MathlibImports.lean
  command=(lake env lean diagnostics/MathlibImports.lean)
else
  command=(lake build "+$module")
fi

if [[ -x /usr/bin/time ]]; then
  /usr/bin/time -v -o diagnostics/build-time.log \
    "${command[@]}" 2>&1 | tee diagnostics/build.log
else
  { time "${command[@]}"; } 2>&1 | tee diagnostics/build.log
fi
