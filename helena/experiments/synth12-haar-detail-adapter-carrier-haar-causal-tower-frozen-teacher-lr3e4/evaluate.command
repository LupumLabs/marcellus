#!/bin/zsh
set -euo pipefail

repo="${HELENA_ROOT:-$(pwd)}"
name=synth12-haar-detail-adapter-carrier-haar-causal-tower-frozen-teacher-lr3e4
base="$repo/experiments/synth12-haar-detail-adapter-frozen-teacher-lr3e4"

export HELENA_ADAPTER_EXPERIMENT_NAME="$name"
export HELENA_ADAPTER_INPUT=carrier-haar-causal-tower
export HELENA_ADAPTER_SPLIT="$base/frame-split.json"
exec "$base/evaluate.command"
