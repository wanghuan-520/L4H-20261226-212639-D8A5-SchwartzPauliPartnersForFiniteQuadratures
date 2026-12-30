#!/bin/sh
# SPDX-License-Identifier: CC-BY-4.0
set -eu
cd "$(dirname "$0")"

if [ "${1:-}" != "--in-lake-environment" ]; then
  exec lake env sh ./check.sh --in-lake-environment
fi

build_dir=$(mktemp -d "${TMPDIR:-/tmp}/d8a5-replay.XXXXXXXX")
trap 'rm -rf "$build_dir"' EXIT
trap 'exit 1' HUP INT TERM
export LEAN_PATH="$build_dir${LEAN_PATH:+:$LEAN_PATH}"

cd Lean
for module in Target GaussianKernel BoundaryKernel ReciprocalIntegral FrozenAmplitude \
    FourierTransport FourierMix FrozenMix ConjugateTransport; do
  lean --trust=0 -j 1 -DwarningAsError=true -o "$build_dir/$module.olean" "$module.lean"
  leanchecker "$module"
  printf 'Verified %s\n' "$module"
done
