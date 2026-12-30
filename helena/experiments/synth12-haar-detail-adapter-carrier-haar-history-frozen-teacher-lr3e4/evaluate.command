#!/bin/zsh
set -euo pipefail

repo="${HELENA_ROOT:-$(pwd)}"
name=synth12-haar-detail-adapter-carrier-haar-history-frozen-teacher-lr3e4
base="$repo/experiments/synth12-haar-detail-adapter-frozen-teacher-lr3e4"

export HELENA_ADAPTER_EXPERIMENT_NAME="$name"
export HELENA_ADAPTER_INPUT=carrier-haar-history
export HELENA_ADAPTER_SPLIT="$base/frame-split.json"
exec "$base/evaluate.command"
