# The ordinary capacity comes from the existing runner and disk settings. The
# trusted control file can temporarily request more workers on the same runner.
review_worker_target() {
  TARGET_SLOTS=$SLOTS; TRIAL_END=0
  local mode="" count="" expiry="" extra=""
  local control="$ROOT/base/.github/merger-workers"
  [[ -r "$control" ]] || return 0
  read -r mode count expiry extra < "$control" || return 0
  [[ "$mode" == use && -z "$extra" && "$count" =~ ^[1-9][0-9]$ && "$expiry" =~ ^[1-9][0-9]{9}$ ]] || return 0
  if (( $1 < expiry && count > SLOTS && count <= 48 )); then
    TRIAL_END=$expiry
    TARGET_SLOTS=$(( count < MAXS ? count : MAXS ))
  fi
}

# A lower cap stops new admissions immediately. Older workers in higher-numbered
# slots still hold their leases and finish their verdict, publication and credit.
running_reviews() {
  RUNNING_REVIEWS=0
  local pid
  for pid in "${SPID[@]}"; do
    if [[ -n "$pid" ]] && kill -0 "$pid" 2>/dev/null; then RUNNING_REVIEWS=$(( RUNNING_REVIEWS + 1 )); fi
  done
}

can_admit_review_slot() {
  local slot=$1 cap=$SLOTS grant=0 now
  [[ ! -e "$ROOT/budget_low" ]] && (( slot <= TARGET_SLOTS )) || return 1
  if [[ -s "$ROOT/slots_cap" ]]; then read -r cap < "$ROOT/slots_cap" || return 1; fi
  [[ "$cap" =~ ^[1-9][0-9]*$ ]] && (( RUNNING_REVIEWS < cap && RUNNING_REVIEWS < TARGET_SLOTS )) || return 1
  if (( slot <= SLOTS && RUNNING_REVIEWS < SLOTS )); then return 0; fi
  # Additional concurrency can change the first solver on competing files.
  # The same-path ordering trial must cover each additional admission.
  [[ ${OMA_ORDER_MODE:-off} = use ]] || return 1
  # A stopped poller cannot leave extra slots enabled on an old budget sample.
  [[ -s "$ROOT/extra_slots_until" ]] && read -r grant < "$ROOT/extra_slots_until" || return 1
  now=${EPOCHSECONDS:-$(date -u +%s)}
  [[ "$grant" =~ ^[1-9][0-9]{9}$ ]] && (( now < grant && now < TRIAL_END && now < ORDER_END ))
}

# Each slot reads historical proofs from Git and writes out the submitted blob
# before lint or credit. A sparse checkout keeps the index and all Git objects
# while omitting those unrelated proof files from the private working tree.
copy_review_checkout() {
  local slot=$1 source="$ROOT/base" dest="$ROOT/base_$1"
  local policy="$source/.github/merger-sparse-slots" mode="" limit="" expiry="" rest=""
  if ! command -v rsync >/dev/null; then rm -rf "$dest" && cp -a "$source" "$dest"; return; fi
  if [[ -r "$policy" && -d "$source/.git" ]] &&
      read -r mode limit expiry rest < "$policy" &&
      [[ $mode == use && -z $rest && $limit =~ ^[1-9][0-9]?$ && $expiry =~ ^[1-9][0-9]{9}$ ]] &&
      (( slot <= limit && ${EPOCHSECONDS:-$(date -u +%s)} < expiry )) &&
      [[ $(git -C "$source" config --bool core.sparseCheckout) != true ]]; then
    if rsync -a --delete --delete-excluded --exclude='/proofs/' "$source/" "$dest/" &&
        git -C "$dest" sparse-checkout set --no-cone '/*' '!/proofs/'; then
      echo "merger: prepared sparse checkout for slot $slot"
      return 0
    fi
    echo "merger: sparse checkout failed for slot $slot, refreshing the full copy" >&2
  fi
  rsync -a --delete "$source/" "$dest/"
}

# Allocate at most one new checkout per pass. A long series of full copies in
# the dispatcher would prevent workers that already have a checkout getting work.
can_prepare_review_slot() {
  (( $1 > SLOTS )) && [[ ! -d "$ROOT/base_$1" ]] || return 0
  [[ "$NEW_CHECKOUT" = 0 ]] || return 1
  local free
  free=$(df -Pm "$ROOT" | awk 'NR == 2 {print $4}') || return 1
  [[ "$free" =~ ^[0-9]+$ ]] && (( free >= SZ + 3072 )) || return 1
  NEW_CHECKOUT=1
}

# At most one idle checkout is being refreshed. The dispatcher keeps assigning
# the oldest eligible rows to workers whose trusted copy is already ready.
finish_slot_sync() {
  [[ -n ${SYNC_PID:-} ]] || return 0
  if [[ ${1:-} != wait ]] && kill -0 "$SYNC_PID" 2>/dev/null; then return 0; fi
  if wait "$SYNC_PID"; then
    SYNCED[$SYNC_SLOT]=$SYNC_REV
    SYNCED_AT[$SYNC_SLOT]=$(date +%s)
  else
    SYNC_RETRY[$SYNC_SLOT]=$(( $(date +%s) + 30 ))
    echo "merger: checkout refresh failed in slot $SYNC_SLOT, will retry" >&2
  fi
  SYNC_PID=""; SYNC_SLOT=""
}

ready_review_slot() {
  local slot=$1
  [[ ${SYNC_SLOT:-} != "$slot" ]] || return 1
  if [[ -d "$ROOT/base_$slot" && ${SYNCED[$slot]:-} == "$TOOLS_REV" ]] &&
      (( NOW - ${SYNCED_AT[$slot]:-0} < 900 )); then return 0; fi
  [[ -z ${SYNC_PID:-} ]] && (( NOW >= ${SYNC_RETRY[$slot]:-0} )) || return 1
  can_prepare_review_slot "$slot" || return 1
  SYNC_SLOT=$slot; SYNC_REV=$TOOLS_REV
  sync_slot "$slot" & SYNC_PID=$!
  return 1
}
