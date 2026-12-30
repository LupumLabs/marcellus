#!/bin/zsh
set -euo pipefail

experiment="${HELENA_ROOT:-$(pwd)}"/experiments/synth12-haar-detail-adapter-frozen-teacher-lr3e4
export HELENA_ADAPTER_EVALUATION_NAME=training-code-evaluation
export HELENA_ADAPTER_EVALUATION_KIND=training-codes
export HELENA_ADAPTER_TRAINING_REVISION=f50a46f4a5928b260cbaf28d9907017814eeadfd
exec "$experiment/evaluate.command"
