#!/bin/zsh
set -euo pipefail

experiment="${HELENA_ROOT:-$(pwd)}"/experiments/synth12-haar-detail-adapter-carrier-haar-causal-tower-frozen-teacher-lr3e4
export HELENA_ADAPTER_EVALUATION_NAME=training-code-evaluation
export HELENA_ADAPTER_EVALUATION_KIND=training-codes
exec "$experiment/evaluate.command"
