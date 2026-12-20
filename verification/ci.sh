#!/usr/bin/env bash
# Run only on ephemeral, GitHub-hosted Ubuntu runners.
set -euo pipefail
[[ "$RUNNER_ENVIRONMENT" == github-hosted && "$RUNNER_OS" == Linux ]]
cd "$GITHUB_WORKSPACE"
sha256sum --quiet -c SHA256SUMS
# The Android SDK is unused. Leave room for Mathlib, Lean and the proof objects.
if [[ -d /usr/local/lib/android/sdk ]]; then
  sudo rm -rf -- /usr/local/lib/android/sdk
fi
df -h .
cd lean
python3 build.py
curl --retry 4 -fsSL https://github.com/leanprover/elan/releases/download/v4.5.0/elan-x86_64-unknown-linux-gnu.tar.gz -o "$RUNNER_TEMP/elan.tar.gz"
(
  cd "$RUNNER_TEMP"
  echo '797beeb1244d07a6887942f85b32b5c03339c5a69adbb24ffa6ca747eb6bd5e4  elan.tar.gz' | sha256sum -c -
  7z x -so -mmt=24 elan.tar.gz > elan.tar
  7z x -mmt=24 elan.tar
  ./elan-init -y --default-toolchain none
)
export PATH="$HOME/.elan/bin:$PATH"
# Retry network-dependent setup only. Never retry proof failures here.
retry_setup() {
  local delay
  for delay in 10 30; do
    "$@" && return 0
    echo "Setup failed, retrying in ${delay}s" >&2
    sleep "$delay"
  done
  "$@"
}
retry_setup lake --version
retry_setup lake exe cache get
git diff --exit-code -- lake-manifest.json lean-toolchain
mkdir -p .lake/build/lib/lean
for archive in "$RUNNER_TEMP"/parts/*.7z; do
  [[ -e "$archive" ]] || continue
  7z x -mmt=24 -y -o.lake/build/lib/lean "$archive" >/dev/null
  rm -- "$archive"
done
df -h .
# Large proofs can spike memory during elaboration and kernel replay.
if [[ "$GITHUB_JOB" == replay || "${SECTION:-}" == Dirichlet || "${SECTION:-}" == Paper || "${SECTION:-}" == Independent ]]; then
  free -h
  if (( $(awk '/^MemTotal:|^SwapTotal:/ {total += $2} END {print total}' /proc/meminfo) < 50331648 )); then
    swapfile=$(mktemp "$RUNNER_TEMP/g5-swap.XXXXXX")
    chmod 600 "$swapfile"
    sudo fallocate -l 48G "$swapfile"
    sudo mkswap "$swapfile"
    sudo swapon "$swapfile"
    free -h
  fi
fi
if [[ "$GITHUB_JOB" == replay ]]; then
  test "$(find .lake/build/lib/lean -name '*.olean' | wc -l)" -eq 5515
  lake env lean --trust=0 --tstack=400000 -j2 --run VerifyTheorems.lean
  lake env lean --trust=0 --tstack=400000 -j2 --run VerifyStatements.lean ../verification/statements.tsv |
    tee "$RUNNER_TEMP/statements.log"
  grep -Fxq 'theorems found=22143 missing=0 changed=0 matching paper roots=2' "$RUNNER_TEMP/statements.log"
  exit 0
fi
list_files() {
  (cd .lake/build/lib/lean && find . -type f -printf '%P\n' | LC_ALL=C sort)
}
list_files > "$RUNNER_TEMP/before"
lake env python3 build.py --compile --section "$SECTION" --start "$FIRST" --end "$LIMIT" -j "$WORKERS"
list_files > "$RUNNER_TEMP/after"
LC_ALL=C comm -13 "$RUNNER_TEMP/before" "$RUNNER_TEMP/after" > "$RUNNER_TEMP/added"
cd .lake/build/lib/lean
7z a -mmt=24 -mx=1 "$RUNNER_TEMP/$GITHUB_JOB.7z" @"$RUNNER_TEMP/added"
