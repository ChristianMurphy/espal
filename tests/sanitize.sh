#!/usr/bin/env bash
# Builds the libpq binding and `c/pq_stress.c` with the sanitizers, and runs the stress program
# against the server named by ESPAL_TEST_DATABASE. Lean links with its own toolchain, which has
# no sanitizer runtimes, so this builds with the system compiler against Lean's shared runtime.
set -euo pipefail
cd "$(dirname "$0")"

prefix="$(lean --print-prefix)"
out="$(mktemp -d)"
trap 'rm -rf "$out"' EXIT

# ThreadSanitizer can't see Lean's allocator reuse freed memory, so `c/tsan.supp` drops the
# reports that follow from it.
export TSAN_OPTIONS="suppressions=$PWD/c/tsan.supp"

build() {
  local sanitizer="$1" name="$2"
  shift 2
  cc -g -O1 -fsanitize="$sanitizer" -fno-omit-frame-pointer -Wall -Werror \
    -I "$prefix/include" -I "$(pg_config --includedir)" "$@" \
    -L "$prefix/lib/lean" -Wl,-rpath,"$prefix/lib/lean" -lleanshared \
    "$(pg_config --libdir)/libpq.so" -lpthread \
    -o "$out/$name"
}

for sanitizer in address,undefined thread; do
  build "$sanitizer" pq_stress ../packages/espal-postgres/c/pq.c c/pq_stress.c
  echo "pq_stress with -fsanitize=$sanitizer"
  "$out/pq_stress"
done

# The suppressions must cover the reuse that `c/lean_reuse.c` provokes on every run.
build thread lean_reuse c/lean_reuse.c
echo "lean_reuse with -fsanitize=thread"
"$out/lean_reuse"
