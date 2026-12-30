#!/bin/zsh
set -euo pipefail
umask 077

repo="${HELENA_ROOT:-$(pwd)}"
definition="$repo/experiments/synth12-haar-macro-prior-stochastic-physical-haar-energy-mlp256-cap64"
run_root="${HELENA_RUN_ROOT:-${HELENA_RUNS:-./helena-runs}}"
evidence="$run_root/synth12-haar-macro-prior-stochastic-physical-haar-energy-mlp256-cap64"
key="$run_root/synth12-haar-macro-prior-stochastic-physical-haar-energy-mlp256-cap64-listening-key-v1"
contract_source="$definition/listening-review-contract.json"
quality_contract_source="$definition/listening-quality-contract.json"
ensemble_contract_source="$definition/listening-ensemble-contract.json"
scorer_source="$definition/listening_review.py"
protocol_source="$definition/LISTENING_REVIEW.adoc"
mode=${1:-prepare}

case "$mode" in
  prepare | publish-ensembles | score)
    (( $# == 1 )) || {
      print -u2 "usage: listening-review.command $mode"
      exit 2
    }
    ;;
  commit-quality | commit-ensemble)
    (( $# == 2 )) || {
      print -u2 "usage: listening-review.command $mode RESPONSE.json"
      exit 2
    }
    ;;
  *)
    print -u2 "usage: listening-review.command [prepare | commit-quality RESPONSE.json | publish-ensembles | commit-ensemble RESPONSE.json | score]"
    exit 2
    ;;
esac

if [[ -z ${HELENA_PARTICIPANT_ROOT:-} ]]; then
  print -u2 "HELENA_PARTICIPANT_ROOT must name a separate custody volume"
  exit 2
fi
custody=$HELENA_PARTICIPANT_ROOT
quality_package="$custody/synth12-cap64-stochastic-listening-quality-v1"
ensemble_package="$custody/synth12-cap64-stochastic-listening-ensemble-v1"
snapshot=

cleanup() {
  if [[ -n "$snapshot" && -d "$snapshot" ]]; then
    /bin/chmod -R u+w "$snapshot" 2>/dev/null || true
    /bin/rm -rf -- "$snapshot"
  fi
}
trap cleanup EXIT

if [[ "$mode" != score ]]; then
  operation_lock="$run_root/.synth12-cap64-stochastic-listening.lock"
  if [[ -L "$operation_lock" ]] ||
    ! exec 9>>"$operation_lock" ||
    [[ -L "$operation_lock" ]] ||
    [[ $(/usr/bin/stat -f '%i' "$operation_lock") !=
      $(/usr/bin/stat -f '%i' /dev/fd/9) ]] ||
    ! /usr/bin/lockf -s -t 0 9; then
    print -u2 "another listening operation owns $operation_lock"
    exit 2
  fi
fi

case "$mode" in
  prepare)
    if [[ -e "$quality_package" || -L "$quality_package" ||
      -e "$ensemble_package" || -L "$ensemble_package" ||
      -e "$key" || -L "$key" ]]; then
      print -u2 "refusing to replace an existing listening package or key"
      exit 2
    fi
    ;;
  commit-quality)
    if [[ -e "$key/quality-commitment" || -L "$key/quality-commitment" ||
      -e "$ensemble_package" || -L "$ensemble_package" ]]; then
      print -u2 "quality is already committed or ensembles are already published"
      exit 2
    fi
    ;;
  publish-ensembles)
    if [[ -e "$ensemble_package" || -L "$ensemble_package" ]]; then
      print -u2 "refusing to replace an existing ensemble package"
      exit 2
    fi
    ;;
  commit-ensemble)
    if [[ -e "$key/ensemble-commitment" || -L "$key/ensemble-commitment" ]]; then
      print -u2 "ensemble response is already committed"
      exit 2
    fi
    ;;
esac

digest_file() {
  /usr/bin/shasum -a 256 "$1" | /usr/bin/awk '{print "sha256:" $1}'
}

git_discover=(/usr/bin/env -i PATH=/usr/bin:/bin /usr/bin/git)
if ! git_top=$("${git_discover[@]}" -C "$repo" rev-parse --show-toplevel) ||
  [[ "$git_top" != "$repo" ]] ||
  ! git_dir=$("${git_discover[@]}" -C "$repo" rev-parse --absolute-git-dir); then
  print -u2 "could not bind the listening repository"
  exit 2
fi
git_bound=(
  /usr/bin/env -i
  PATH=/usr/bin:/bin
  /usr/bin/git
  --git-dir="$git_dir"
  --work-tree="$repo"
)

require_head_file() {
  local path=$1
  local relative=${path#"$repo/"}
  local kind=$2
  local head_digest
  if [[ "$relative" == "$path" || ! -f "$path" || -L "$path" ]] ||
    ! "${git_bound[@]}" cat-file -e "HEAD:$relative" ||
    [[ $("${git_bound[@]}" cat-file -t "HEAD:$relative") != blob ]] ||
    ! head_digest=$("${git_bound[@]}" show "HEAD:$relative" | digest_file /dev/stdin) ||
    [[ $(digest_file "$path") != "$head_digest" ]]; then
    print -u2 "$kind must match a regular file tracked at HEAD"
    exit 2
  fi
}

source_revision=$("${git_bound[@]}" rev-parse HEAD)
if ! worktree_status=$("${git_bound[@]}" status --porcelain=v1 --untracked-files=normal); then
  print -u2 "could not inspect the listening worktree"
  exit 2
fi
if [[ -n "$worktree_status" ]]; then
  print -u2 "refusing a listening operation from a dirty worktree"
  exit 2
fi
require_head_file "$scorer_source" "listening scorer"
require_head_file "$protocol_source" "listening protocol"
scorer_digest=$(digest_file "$scorer_source")
protocol_digest=$(digest_file "$protocol_source")
contract_digest=
quality_contract_digest=
if [[ "$mode" != prepare ]]; then
  [[ -f "$contract_source" ]] || {
    print -u2 "tracked listening contract is missing"
    exit 2
  }
  require_head_file "$contract_source" "listening contract"
  contract_digest=$(digest_file "$contract_source")
fi
if [[ "$mode" == publish-ensembles || "$mode" == commit-ensemble || "$mode" == score ]]; then
  [[ -f "$quality_contract_source" ]] || {
    print -u2 "tracked quality contract is missing"
    exit 2
  }
  require_head_file "$quality_contract_source" "quality contract"
  quality_contract_digest=$(digest_file "$quality_contract_source")
fi
ensemble_contract_digest=
if [[ "$mode" == score ]]; then
  [[ -f "$ensemble_contract_source" ]] || {
    print -u2 "tracked ensemble contract is missing"
    exit 2
  }
  require_head_file "$ensemble_contract_source" "ensemble contract"
  ensemble_contract_digest=$(digest_file "$ensemble_contract_source")
fi

require_source_identity() {
  local status_output
  [[ $("${git_bound[@]}" rev-parse HEAD) == "$source_revision" ]] || return 2
  status_output=$("${git_bound[@]}" status --porcelain=v1 --untracked-files=normal) ||
    return 2
  [[ -z "$status_output" ]] || return 2
  [[ $(digest_file "$scorer_source") == "$scorer_digest" ]] || return 2
  [[ $(digest_file "$protocol_source") == "$protocol_digest" ]] || return 2
  if [[ "$mode" != prepare ]]; then
    [[ $(digest_file "$contract_source") == "$contract_digest" ]] || return 2
  fi
  if [[ "$mode" == publish-ensembles || "$mode" == commit-ensemble || "$mode" == score ]]; then
    [[ $(digest_file "$quality_contract_source") == "$quality_contract_digest" ]] || return 2
  fi
  if [[ "$mode" == score ]]; then
    [[ $(digest_file "$ensemble_contract_source") == "$ensemble_contract_digest" ]] || return 2
  fi
}

invalidate_current_publication() {
  local reason="source identity changed after publication"
  case "$mode" in
    prepare)
      [[ -d "$quality_package" && ! -L "$quality_package" &&
        -d "$key" && ! -L "$key" ]] || return 2
      print -r -- "$reason" > "$quality_package/failed"
      print -r -- "$reason" > "$key/failed"
      ;;
    commit-quality)
      [[ -d "$key/quality-commitment" &&
        ! -L "$key/quality-commitment" ]] || return 2
      print -r -- "$reason" > "$key/quality-commitment/failed"
      ;;
    publish-ensembles)
      [[ -d "$ensemble_package" && ! -L "$ensemble_package" ]] || return 2
      print -r -- "$reason" > "$ensemble_package/failed"
      ;;
    commit-ensemble)
      [[ -d "$key/ensemble-commitment" &&
        ! -L "$key/ensemble-commitment" ]] || return 2
      print -r -- "$reason" > "$key/ensemble-commitment/failed"
      ;;
    *)
      return 2
      ;;
  esac
}

require_source_identity || {
  print -u2 "listening source identity changed before snapshot"
  exit 2
}

snapshot=$(/usr/bin/mktemp -d "$run_root/.cap64-listening-source.XXXXXX")
/bin/cp "$scorer_source" "$snapshot/listening_review.py"
/bin/cp "$protocol_source" "$snapshot/LISTENING_REVIEW.adoc"
if [[ "$mode" != prepare ]]; then
  /bin/cp "$contract_source" "$snapshot/listening-review-contract.json"
fi
if [[ "$mode" == publish-ensembles || "$mode" == commit-ensemble || "$mode" == score ]]; then
  /bin/cp "$quality_contract_source" "$snapshot/listening-quality-contract.json"
fi
if [[ "$mode" == score ]]; then
  /bin/cp "$ensemble_contract_source" "$snapshot/listening-ensemble-contract.json"
fi
[[ $(digest_file "$snapshot/listening_review.py") == "$scorer_digest" ]]
[[ $(digest_file "$snapshot/LISTENING_REVIEW.adoc") == "$protocol_digest" ]]
if [[ "$mode" != prepare ]]; then
  [[ $(digest_file "$snapshot/listening-review-contract.json") == "$contract_digest" ]]
fi
if [[ "$mode" == publish-ensembles || "$mode" == commit-ensemble || "$mode" == score ]]; then
  [[ $(digest_file "$snapshot/listening-quality-contract.json") == "$quality_contract_digest" ]]
fi
if [[ "$mode" == score ]]; then
  [[ $(digest_file "$snapshot/listening-ensemble-contract.json") == "$ensemble_contract_digest" ]]
fi
output_buffer="$snapshot/output.json"
: > "$output_buffer"
/bin/chmod 0600 "$output_buffer"
/bin/chmod 0400 "$snapshot/listening_review.py" "$snapshot/LISTENING_REVIEW.adoc"
if [[ "$mode" != prepare ]]; then
  /bin/chmod 0400 "$snapshot/listening-review-contract.json"
fi
if [[ "$mode" == publish-ensembles || "$mode" == commit-ensemble || "$mode" == score ]]; then
  /bin/chmod 0400 "$snapshot/listening-quality-contract.json"
fi
if [[ "$mode" == score ]]; then
  /bin/chmod 0400 "$snapshot/listening-ensemble-contract.json"
fi
/bin/chmod 0500 "$snapshot"
[[ $(/usr/bin/stat -f '%Lp' "$snapshot") == 500 ]]
[[ $(/usr/bin/stat -f '%Lp' "$output_buffer") == 600 ]]

common=(
  --protocol "$snapshot/LISTENING_REVIEW.adoc"
  --expected-scorer-sha256 "$scorer_digest"
  --expected-protocol-sha256 "$protocol_digest"
)
case "$mode" in
  prepare)
    /usr/bin/env -i PATH=/usr/bin:/bin /usr/bin/python3 -I -S -B \
      "$snapshot/listening_review.py" prepare \
      --report "$evidence/evaluation-report.json" \
      --custody-root "$custody" \
      --output "$quality_package" \
      --key-output "$key" \
      --source-revision "$source_revision" \
      "${common[@]}" > "$output_buffer"
    ;;
  commit-quality)
    /usr/bin/env -i PATH=/usr/bin:/bin /usr/bin/python3 -I -S -B \
      "$snapshot/listening_review.py" commit-quality \
      --package "$quality_package" \
      --key "$key/unblinding-key.json" \
      --contract "$snapshot/listening-review-contract.json" \
      --response "$2" \
      "${common[@]}" > "$output_buffer"
    ;;
  publish-ensembles)
    /usr/bin/env -i PATH=/usr/bin:/bin /usr/bin/python3 -I -S -B \
      "$snapshot/listening_review.py" publish-ensembles \
      --package "$quality_package" \
      --key "$key/unblinding-key.json" \
      --contract "$snapshot/listening-review-contract.json" \
      --quality-contract "$snapshot/listening-quality-contract.json" \
      --output "$ensemble_package" \
      "${common[@]}" > "$output_buffer"
    ;;
  commit-ensemble)
    /usr/bin/env -i PATH=/usr/bin:/bin /usr/bin/python3 -I -S -B \
      "$snapshot/listening_review.py" commit-ensemble \
      --package "$quality_package" \
      --ensemble-package "$ensemble_package" \
      --key "$key/unblinding-key.json" \
      --contract "$snapshot/listening-review-contract.json" \
      --quality-contract "$snapshot/listening-quality-contract.json" \
      --response "$2" \
      "${common[@]}" > "$output_buffer"
    ;;
  score)
    /usr/bin/env -i PATH=/usr/bin:/bin /usr/bin/python3 -I -S -B \
      "$snapshot/listening_review.py" score \
      --package "$quality_package" \
      --ensemble-package "$ensemble_package" \
      --key "$key/unblinding-key.json" \
      --contract "$snapshot/listening-review-contract.json" \
      --quality-contract "$snapshot/listening-quality-contract.json" \
      --ensemble-contract "$snapshot/listening-ensemble-contract.json" \
      "${common[@]}" > "$output_buffer"
    ;;
esac

require_source_identity || {
  print -u2 "listening source identity changed during execution"
  if [[ "$mode" != score ]] && ! invalidate_current_publication; then
    print -u2 "published artifact could not be invalidated"
  fi
  exit 2
}
/bin/cat "$output_buffer"
