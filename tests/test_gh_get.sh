#!/usr/bin/env bash
# gh_get (tools/gh_get.sh) retries transient gh api failures in place and gives up at once on definite answers.
# A stub `gh` replays a scripted sequence of outcomes; no network is used.
set -uo pipefail
repo=$(cd "$(dirname "$0")/.." && pwd)
work=$(mktemp -d); trap 'rm -rf "$work"' EXIT
cd "$work" || exit 1
source "$repo/tools/gh_get.sh"
export GH_GET_PAUSE=0
fails=0
check() { if [[ $2 == "$3" ]]; then echo "ok: $1"; else echo "FAIL: $1 (expected $3, got $2)"; fails=$((fails + 1)); fi; }

# gh stub: each call consumes the next scripted outcome: 502 | 503 | 404 | trunc | ok
gh() {
  local next; next=$(head -n 1 script); sed -i '1d' script; echo x >> calls
  case $next in
    ok) printf '{"number": 7, "state": "open"}\n' ;;
    trunc) printf '{"number": 7, "sta' ;;
    502) echo "gh: Server Error (HTTP 502)" >&2; return 1 ;;
    503) echo "gh: HTTP 503" >&2; return 1 ;;
    404) echo "gh: Not Found (HTTP 404)" >&2; return 1 ;;
  esac
}
run() { printf '%s\n' "$@" > script; : > calls; rm -f out.json; gh_get "repos/o/r/pulls/7" out.json 2> err.txt; echo $?; }

rc=$(run 502 502 ok);      check "two 502s then success: exit"  "$rc" 0
check "two 502s then success: calls" "$(wc -l < calls)" 3
check "two 502s then success: body"  "$(jq -r .state out.json)" open
rc=$(run trunc ok);        check "truncated JSON then success"   "$rc" 0
check "truncated JSON then success: calls" "$(wc -l < calls)" 2
rc=$(run 503 ok);          check "503 then success"              "$rc" 0
rc=$(run 404 ok);          check "404 is not retried: exit"      "$rc" 1
check "404 is not retried: calls"    "$(wc -l < calls)" 1
check "404 leaves no output file"    "$([[ -e out.json ]] && echo yes || echo no)" no
rc=$(run 502 502 502 ok);  check "three 502s: gives up"          "$rc" 1
check "three 502s: calls"            "$(wc -l < calls)" 3
check "three 502s: error reported"   "$(grep -c 'HTTP 502' err.txt)" 1
check "no partial file left behind"  "$(ls out.json.part 2>/dev/null | wc -l)" 0

# verdict_one.sh must use it for the pull request read and the files fallback
check "verdict_one sources gh_get" "$(grep -c '^source .*gh_get.sh' "$repo/tools/verdict_one.sh")" 1
check "pulls/\$PR read goes through gh_get" "$(grep -cF 'gh_get "repos/$REPO/pulls/$PR" pr.json' "$repo/tools/verdict_one.sh")" 1
check "files fallback goes through gh_get" "$(grep -cF 'gh_get "repos/$REPO/pulls/$PR/files" files.json' "$repo/tools/verdict_one.sh")" 1

[[ $fails == 0 ]] && echo "gh_get: all checks passed" || { echo "gh_get: $fails check(s) failed"; exit 1; }
