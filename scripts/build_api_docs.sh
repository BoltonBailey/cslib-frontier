#!/usr/bin/env bash
# Generate the API documentation in docbuild/.lake/build/doc.
#
# doc-gen4's own `docs` target makes the data of every module, Mathlib's included, depend on the
# bibliography, so one new citation redoes all of it. Only the final HTML step reads the
# bibliography. So Lake builds the data without one, which is why `docbuild/docs/references.bib` must
# not exist, and this script then runs the two commands of that target that remain.
set -euo pipefail
cd "$(dirname "$0")/.."
root=${DOCS_ROOT_MODULE:-CslibFrontierDoc}
build=$PWD/docbuild/.lake/build
export DISABLE_EQUATIONS=1
if [ "$root" = CslibFrontierDoc ]; then
  python3 -B scripts/barrel_gen.py --module CslibFrontier --out docbuild/.lake/generated/CslibFrontierDoc.lean
fi
lake -d docbuild build "$root:docInfo"
# doc-gen4 reads one bibliography file, so join `references.bib` and the `bib/*.bib` shards.
bibliography=docbuild/.lake/generated/references.bib
mkdir -p "${bibliography%/*}"
shopt -s nullglob
awk 1 references.bib bib/*.bib > "$bibliography"
lake -d docbuild exe doc-gen4 bibPrepass --build "$build" "$bibliography"
lake -d docbuild exe doc-gen4 fromDb --build "$build" --manifest "$build/doc-manifest.json" \
  "$build/api-docs.db" "$root" Init Std Lake Lean
