#!/bin/zsh
set -euo pipefail
umask 077

repo="${HELENA_ROOT:-$(pwd)}"
definition="$repo/experiments/synth12-haar-macro-prior-stochastic-physical-haar-energy-variogram-local-innovation-mlp256-cap64"
run_root="${HELENA_RUN_ROOT:-${HELENA_RUNS:-./helena-runs}}"
evidence="$run_root/synth12-haar-macro-prior-stochastic-physical-haar-energy-variogram-local-innovation-mlp256-cap64"
dense_evidence="$run_root/synth12-haar-macro-prior-stochastic-physical-haar-energy-variogram-mlp256-cap64"
key="$run_root/synth12-haar-macro-prior-stochastic-physical-haar-energy-variogram-local-innovation-mlp256-cap64-listening-key-v2"
scorer="$definition/listening_review.py"
protocol="$definition/LISTENING_REVIEW.adoc"
contract="$definition/listening-review-contract.json"
quality_contract="$definition/listening-quality-contract.json"
ensemble_contract="$definition/listening-ensemble-contract.json"
mode=${1:-prepare}

usage="usage: listening-review.command [prepare | commit-quality RESPONSE.json | publish-ensembles | commit-ensemble RESPONSE.json | score]"
case "$mode" in
  prepare | publish-ensembles | score) expected=1 ;;
  commit-quality | commit-ensemble) expected=2 ;;
  *) print -u2 "$usage"; exit 2 ;;
esac
(( $# == expected )) || { print -u2 "$usage"; exit 2; }

if [[ -z ${HELENA_PARTICIPANT_ROOT:-} ]]; then
  print -u2 "HELENA_PARTICIPANT_ROOT must name a separate custody volume"
  exit 2
fi
custody=${HELENA_PARTICIPANT_ROOT:A}
quality_package="$custody/synth12-local-innovation-architecture-listening-quality-v2"
ensemble_package="$custody/synth12-local-innovation-architecture-listening-ensemble-v2"
python=(/usr/bin/env -i PATH=/usr/bin:/bin /usr/bin/python3 -I -S -B "$scorer")
common=(--package "$quality_package" --key "$key/unblinding-key.json" --contract "$contract" --protocol "$protocol")

case "$mode" in
  prepare)
    exec "${python[@]}" prepare \
      --local-report "$evidence/evaluation-report.json" \
      --dense-report "$dense_evidence/evaluation-report.json" \
      --protocol "$protocol" \
      --custody-root "$custody" \
      --output "$quality_package" \
      --key-output "$key"
    ;;
  commit-quality)
    exec "${python[@]}" commit-quality \
      "${common[@]}" \
      --response "$2"
    ;;
  publish-ensembles)
    exec "${python[@]}" publish-ensembles \
      "${common[@]}" \
      --quality-contract "$quality_contract" \
      --output "$ensemble_package"
    ;;
  commit-ensemble)
    exec "${python[@]}" commit-ensemble \
      "${common[@]}" \
      --ensemble-package "$ensemble_package" \
      --quality-contract "$quality_contract" \
      --response "$2"
    ;;
  score)
    exec "${python[@]}" score \
      "${common[@]}" \
      --ensemble-package "$ensemble_package" \
      --quality-contract "$quality_contract" \
      --ensemble-contract "$ensemble_contract"
    ;;
esac
