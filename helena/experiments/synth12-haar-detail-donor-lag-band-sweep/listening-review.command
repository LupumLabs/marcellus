#!/bin/zsh
set -euo pipefail

repo="${HELENA_ROOT:-$(pwd)}"
definition="$repo/experiments/synth12-haar-detail-donor-lag-band-sweep"
run_root="${HELENA_RUN_ROOT:-${HELENA_RUNS:-./helena-runs}}"
evidence="$run_root/synth12-haar-detail-donor-lag-band-sweep-listening-v4"
key="$run_root/synth12-haar-detail-donor-lag-band-sweep-listening-review-key-v1"
contract="$definition/listening-review-contract.json"
scorer_source="$definition/listening_review.py"
protocol_source="$definition/LISTENING_REVIEW.adoc"
template_source="$definition/listening-review.html"
mode=${1:-prepare}

case "$mode" in
  prepare)
    if (( $# > 1 )); then
      print -u2 "usage: listening-review.command prepare"
      exit 2
    fi
    ;;
  score)
    if (( $# != 2 )); then
      print -u2 "usage: listening-review.command score RESPONSE.json"
      exit 2
    fi
    ;;
  *)
    print -u2 "usage: listening-review.command [prepare | score RESPONSE.json]"
    exit 2
    ;;
esac

if [[ -z ${HELENA_PARTICIPANT_ROOT:-} ]]; then
  print -u2 "HELENA_PARTICIPANT_ROOT must name a separate custody volume"
  exit 2
fi
participant_root=$HELENA_PARTICIPANT_ROOT
review="$participant_root/synth12-haar-detail-donor-lag-band-sweep-listening-review-v1"
snapshot=
prepare_lock=
prepare_lock_owned=0

cleanup_resources() {
  if [[ -n "$snapshot" && -d "$snapshot" ]]; then
    /bin/chmod -R u+w "$snapshot" 2>/dev/null || true
    /bin/rm -rf -- "$snapshot"
  fi
  if (( prepare_lock_owned )); then
    /bin/rmdir "$prepare_lock" 2>/dev/null || true
  fi
}
trap cleanup_resources EXIT

if [[ "$mode" == prepare ]]; then
  prepare_lock="$run_root/.synth12-haar-detail-donor-listening-prepare.lock"
  if ! /bin/mkdir -m 0700 "$prepare_lock" 2>/dev/null; then
    print -u2 "another listening review preparation owns the lock: $prepare_lock"
    exit 2
  fi
  prepare_lock_owned=1
  if [[ -e "$review" || -L "$review" || -e "$key" || -L "$key" ]]; then
    print -u2 "refusing to replace an existing listening review or key artifact"
    exit 2
  fi
fi

digest_file() {
  /usr/bin/shasum -a 256 "$1" | /usr/bin/awk '{print "sha256:" $1}'
}

source_revision=$(git -C "$repo" rev-parse HEAD)
if [[ -n $(git -C "$repo" status --porcelain=v1 --untracked-files=normal) ]]; then
  print -u2 "refusing a listening review operation from a dirty worktree"
  exit 2
fi
scorer_digest=$(digest_file "$scorer_source")
protocol_digest=$(digest_file "$protocol_source")
template_digest=$(digest_file "$template_source")
contract_digest=
if [[ "$mode" == score ]]; then
  if [[ ! -f "$contract" ]]; then
    print -u2 "tracked listening contract is missing: $contract"
    exit 2
  fi
  contract_digest=$(digest_file "$contract")
fi

require_source_identity() {
  [[ $(git -C "$repo" rev-parse HEAD) == "$source_revision" ]] || return 2
  [[ -z $(git -C "$repo" status --porcelain=v1 --untracked-files=normal) ]] || return 2
  [[ $(digest_file "$scorer_source") == "$scorer_digest" ]] || return 2
  [[ $(digest_file "$protocol_source") == "$protocol_digest" ]] || return 2
  [[ $(digest_file "$template_source") == "$template_digest" ]] || return 2
  if [[ "$mode" == score ]]; then
    [[ $(digest_file "$contract") == "$contract_digest" ]] || return 2
  fi
}

require_source_identity || {
  print -u2 "source identity changed before listening review snapshot"
  exit 2
}

snapshot=$(/usr/bin/mktemp -d "$run_root/.listening-review-source.XXXXXX")

/bin/cp "$scorer_source" "$snapshot/listening_review.py"
/bin/cp "$protocol_source" "$snapshot/LISTENING_REVIEW.adoc"
/bin/cp "$template_source" "$snapshot/listening-review.html"
if [[ "$mode" == score ]]; then
  /bin/cp "$contract" "$snapshot/listening-review-contract.json"
fi
[[ $(digest_file "$snapshot/listening_review.py") == "$scorer_digest" ]]
[[ $(digest_file "$snapshot/LISTENING_REVIEW.adoc") == "$protocol_digest" ]]
[[ $(digest_file "$snapshot/listening-review.html") == "$template_digest" ]]
if [[ "$mode" == score ]]; then
  [[ $(digest_file "$snapshot/listening-review-contract.json") == "$contract_digest" ]]
fi
score_buffer="$snapshot/output.json"
: > "$score_buffer"
/bin/chmod 0444 "$snapshot/listening_review.py" "$snapshot/LISTENING_REVIEW.adoc" \
  "$snapshot/listening-review.html"
if [[ "$mode" == score ]]; then
  /bin/chmod 0444 "$snapshot/listening-review-contract.json"
fi
/bin/chmod 0555 "$snapshot"

mark_current_prepare_failed() {
  local preparation_id
  preparation_id=$(/usr/bin/awk -F= '$1 == "preparation_id" { print $2 }' "$score_buffer")
  [[ "$preparation_id" == sha256:* ]] || return 2
  [[ -f "$review/completed" && "$(< "$review/completed")" == "$preparation_id" ]] || return 2
  [[ -f "$key/listening-review-contract.generated.json" ]] || return 2
  /usr/bin/grep -Fq "\"preparation_id\": \"$preparation_id\"" \
    "$key/listening-review-contract.generated.json" || return 2
  print -r -- "source identity changed after publication" > "$review/failed"
  print -r -- "source identity changed after publication" > "$key/failed"
}

case "$mode" in
  prepare)
    if ! PYTHONDONTWRITEBYTECODE=1 /usr/bin/python3 "$snapshot/listening_review.py" prepare \
      --report "$evidence/report.json" \
      --template "$snapshot/listening-review.html" \
      --protocol "$snapshot/LISTENING_REVIEW.adoc" \
      --expected-scorer-sha256 "$scorer_digest" \
      --expected-protocol-sha256 "$protocol_digest" \
      --custody-root "$participant_root" \
      --output "$review" \
      --key-output "$key" \
      --source-revision "$source_revision" \
      > "$score_buffer"; then
      exit 2
    fi
    if ! require_source_identity; then
      print -u2 "source identity changed during listening review preparation"
      if ! mark_current_prepare_failed; then
        print -u2 "published preparation ownership could not be attested"
      fi
      exit 2
    fi
    /bin/cat "$score_buffer"
    ;;
  score)
    if ! PYTHONDONTWRITEBYTECODE=1 /usr/bin/python3 "$snapshot/listening_review.py" score \
      --package "$review" \
      --key "$key/unblinding-key.json" \
      --contract "$snapshot/listening-review-contract.json" \
      --protocol "$snapshot/LISTENING_REVIEW.adoc" \
      --expected-scorer-sha256 "$scorer_digest" \
      --expected-protocol-sha256 "$protocol_digest" \
      --response "$2" \
      > "$score_buffer"; then
      exit 2
    fi
    if ! require_source_identity; then
      print -u2 "source identity changed during listening review scoring"
      exit 2
    fi
    /bin/cat "$score_buffer"
    ;;
esac
