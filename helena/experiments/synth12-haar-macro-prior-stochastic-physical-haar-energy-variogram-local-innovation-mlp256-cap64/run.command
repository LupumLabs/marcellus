#!/bin/zsh
set -euo pipefail

export HELENA_MACRO_PRIOR_LOCATION_VARIANT=stochastic_physical_haar_energy_variogram_local_innovation_mlp256_cap64

exec "${HELENA_ROOT:-$(pwd)}"/experiments/synth12-haar-macro-prior-location/run.command
