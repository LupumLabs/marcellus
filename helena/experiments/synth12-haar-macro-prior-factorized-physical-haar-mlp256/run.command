#!/bin/zsh
set -euo pipefail

export HELENA_MACRO_PRIOR_LOCATION_VARIANT=factorized_physical_haar_mlp256

exec "${HELENA_ROOT:-$(pwd)}"/experiments/synth12-haar-macro-prior-location/run.command
