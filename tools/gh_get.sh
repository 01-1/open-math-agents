# gh_get PATH OUT: `gh api PATH > OUT` with a few in-place retries on transient failures.
# Sourced by tools/verdict_one.sh. On 30 Nov 16:46-16:52 UTC, 49 of 181 verdict runs ended before a decision, almost
# all at their first read (`pulls/$PR`) on GitHub 502/503 or a truncated JSON body. Each one cost the PR a new turn in
# the queue (2-4 minutes later in that window). A definite answer (401/403/404/410/422) is not retried.
# GH_GET_TRIES (default 3) and GH_GET_PAUSE (seconds, default 2; the pause grows with each try) tune it.
gh_get() {
  local path=$1 out=$2 try tries=${GH_GET_TRIES:-3} err=""
  for (( try = 1; try <= tries; try++ )); do
    if err=$(gh api "$path" 2>&1 >"$out.part"); then
      if jq -e . "$out.part" >/dev/null 2>&1; then
        mv "$out.part" "$out"
        return 0
      fi
      err="invalid or truncated JSON from gh api $path"
    fi
    case $err in
      *"HTTP 401"* | *"HTTP 403"* | *"HTTP 404"* | *"HTTP 410"* | *"HTTP 422"*) break ;;
    esac
    if (( try < tries )); then sleep $(( try * ${GH_GET_PAUSE:-2} )); fi
  done
  rm -f "$out.part"
  printf '%s\n' "$err" >&2
  return 1
}
