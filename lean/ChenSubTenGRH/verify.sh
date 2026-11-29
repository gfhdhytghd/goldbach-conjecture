#!/usr/bin/env bash
set -euo pipefail
cd -- "$(dirname -- "$0")"
export PATH="$HOME/.elan/bin:$PATH"
lean --version
lake --version
if grep -nE '\b(sorry|admit|sorryAx|native_decide|unsafe)\b|^([[:space:]]*(private|protected|public))*[[:space:]]*axiom[[:space:]]' \
    ChenSubTenGRH.lean ChenSubTenGRH/*.lean; then
    echo 'Unexpected proof escape or axiom declaration' >&2
    exit 1
fi
lake build
lake env lean ChenSubTenGRH/VerifyAxioms.lean
modules=(ChenSubTenGRH/*.lean)
for file in "${modules[@]}"; do
    name=${file##*/}
    lake env leanchecker --verbose "ChenSubTenGRH.${name%.lean}"
done
LEAN_NUM_THREADS=1 lake env leanchecker --fresh --verbose ChenSubTenGRH
printf 'Verified %d submodules and the root in a fresh environment.\n' "${#modules[@]}"
