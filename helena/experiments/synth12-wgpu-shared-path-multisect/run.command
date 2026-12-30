#!/bin/zsh
set -euo pipefail

repo="${HELENA_ROOT:-$(pwd)}"
experiment="$repo/experiments/synth12-wgpu-shared-path-multisect"
run_root="${HELENA_RUN_ROOT:-${HELENA_RUNS:-./helena-runs}}"
run="$run_root/synth12-wgpu-shared-path-multisect"
target_dir="$run/target"
bin="$run/bin/helena"
out="$run/results"
phase=reserve

write_state() {
  local state=$1
  local exit_status=${2:-}
  local temporary="$run/.STATE.$$"
  {
    print "schema_version=1"
    print "state=$state"
    print "phase=$phase"
    if [[ -n "$exit_status" ]]; then
      print "exit_status=$exit_status"
    fi
  } > "$temporary"
  mv "$temporary" "$run/STATE"
}

mark_failed() {
  local exit_status=$?

  trap - EXIT
  write_state failed "$exit_status"
  exit "$exit_status"
}

require_revision() {
  if [[ "$(git rev-parse HEAD)" != "$git_head" || -n "$(git status --porcelain)" ]]; then
    print -u2 "repository revision changed during the run"
    return 1
  fi
}

mkdir -p "$run_root"
cd "$repo"
if [[ -n "$(git status --porcelain)" ]]; then
  print -u2 "refusing to run from a dirty working tree"
  exit 2
fi
git_head=$(git rev-parse HEAD)
if ! mkdir "$run" 2>/dev/null; then
  print -u2 "refusing to overwrite existing run: $run"
  exit 2
fi
trap mark_failed EXIT
write_state running

phase=build
write_state running
cargo build --release --locked --target-dir "$target_dir" -p helena-cli
phase=verify_build_revision
write_state running
require_revision
phase=pin_binary
write_state running
mkdir "$run/bin"
cp "$target_dir/release/helena" "$bin"
chmod 0555 "$bin"
binary_sha256=$(shasum -a 256 "$bin" | awk '{print $1}')
plan_sha256="sha256:$(shasum -a 256 "$experiment/multisect.toml" | awk '{print $1}')"
{
  print "schema_version=1"
  print "git_head=$git_head"
  print "binary_sha256=$binary_sha256"
  print "plan_sha256=$plan_sha256"
  print "plan=$experiment/multisect.toml"
} > "$run/provenance.txt"

phase=verify_corpus_and_multisect
write_state running
require_revision
"$bin" multisect \
  --plan "$experiment/multisect.toml" \
  --out "$out"
phase=verify_evidence
write_state running
require_revision
reported_plan_sha256=$(jq -er '.plan_hash | select(type == "string")' "$out/summary.json")
if [[ "$reported_plan_sha256" != "$plan_sha256" ]]; then
  print -u2 "multisect summary plan hash does not match provenance"
  exit 1
fi

phase=complete
write_state complete
trap - EXIT
