#!/usr/bin/env python3
"""Close open pull requests whose file is already on main and which cannot be merged any more.

Each pull request still open is re-checked for mergeability by GitHub on every push to main, so the duplicates that
lost the race (another submission of the same target was merged first) slow every merge until the merger reaches them
in its queue. This sweeper closes them ahead of the queue, by the same rules as tools/backlog_pass.sh and
tools/verdict_one.sh:
  - exactly one changed file, proofs/<id>.lean, statements/<id>.lean or reductions/<id>.lean, added (not modified),
    and that path is on main; --ref must be main or an ancestor of it (checked against live main);
  - no commit of main that touched the file is this pull request's own (a merge GitHub has not registered yet,
    including a shorter replacement that modified the file), and its text is not the text on main;
  - the pull request is newer than (not the same as) the one that added the file (its "(#N)" on main): an older one lost no race, so it
    was skipped or held by the merger and is left for a person;
  - a proof is added, not modified (a modified proof may repair one broken by a corrected statement), has the same
    polarity as the file on main (OMA.solution or OMA.disproof: a disproof of a proved target may mean the statement
    is wrong), its statement is not flagged (content/open_review.json, content/community_review.json) and neither its
    statement nor its parent reduction changed on main after the proof there landed (a proof of the corrected
    statement from a stale fork shows as added), and tools/prooflen.py (from --ref) says `not_shorter` against the proof on main, read from the local checkout and
    again from live main: a proof that qualifies as a shorter replacement stays open for the merger;
  - a statement or reduction is closed when its path is on main (the merger rejects a second one; a modified one is
    rejected, not closed, and is left alone here);
  - pull requests on hold (tools/merger_hold.txt of --base and of live main, as merger_loop.sh and backlog_pass.sh
    read it; --apply stops if the live list cannot be read), drafts,
    "[infra] ..." titles, pull requests labelled needs-human-review (tools/backlog_pass.sh) and pull requests
    by owners, members or collaborators are skipped;
  - right before closing, the pull request is read again: still open, into main, same head commit as the one compared.
Any doubt (an unreadable file, an unexpected answer, an error that retries do not clear) leaves the pull request open.

Main's file list comes from a local checkout (--base, no API call); the title (a bare target id) preselects the pull
requests whose file list is read (--thorough reads every one).

Default is a dry run: a TSV report (pr, head, path, decision) on stdout and counts on stderr; the closed rows of an
--apply report double as an undo list (reopen pull request pr if its head is still head; a reopen starts a new
check-proof run, whose pull_request trigger includes reopened). --apply closes (PATCH
state=closed, then the comment once the close is confirmed), at most --limit per run, WRITE_GAP seconds between
writes (GitHub's secondary limit on content-creating requests is about 80 per minute and 500 per hour, shared with
everything else using the token). --no-comment closes without the comment (one write per pull request instead of two).

--thorough reads the file list of every open pull request (one call each): mind the API budget.

Not checked: comments and reviews on the pull request (reading them costs an API call per candidate); a person who
wants one kept can reopen it, and the report lists every closed pull request with its head.

Load on GitHub: every closed proof pull request starts a (skipped) run of verdict.yml (pull_request_target: closed),
so prefer small --limit runs, --no-comment with a pinned notice, and quiet hours. Run it with a token of its own
(GH_TOKEN) so the sweep does not spend the merger's API budget.

Finding the pull request that added a file walks main's history (seconds per candidate on a large history). Build
the changed-path index once in --base to make it fast: git commit-graph write --reachable --changed-paths

Exit status 1 when a run stopped early (listing failed, rate limited, hold list unreadable); 0 otherwise, including
a stop at --limit.

Usage: REPO=owner/name python3 -I tools/sweep_dead.py --base <checkout of main> [--ref HEAD] [--apply] [--limit 200]
       [--no-comment] [--max-pages N] [--newest-first] [--thorough]
"""
import argparse
import json
import os
import re
import subprocess
import sys
import tempfile
import time
import urllib.parse

REPO = os.environ.get("REPO", "lefttosolve2/open-math-agents")
WRITE_GAP = float(os.environ.get("WRITE_GAP", "1.0"))
RETRIES = 4
TOOLS = os.path.dirname(os.path.abspath(__file__))
PATH_RE = re.compile(r"(proofs|reductions|statements)/[A-Za-z0-9_.'\-]+\.lean")
ID_RE = re.compile(r"[A-Za-z0-9_.'\-]+")
HOLD_LABELS = {"needs-human-review"}
COMMENT = ("Closing: `{path}` is already on main (another {what} of the same target was merged first). "
           "Thank you; take the next problem. A shorter proof can still replace it: open a new pull request with it.")


class Doubt(Exception):
    """An answer that could not be trusted: the pull request stays open."""


class RateLimited(Exception):
    """A rate limit (429, or 403 "rate limit") on any call, or a write refused with 403: the run stops at once
    instead of carrying on without its comments or answering every later pull request with a doubt."""


STOP = {}


def _run(cmd, inp):
    # errors="replace": a submitted file with invalid UTF-8 must not stop the run (prooflen.py reads the same way)
    r = subprocess.run(cmd, input=inp, capture_output=True, text=True, encoding="utf-8", errors="replace")
    return r.returncode, r.stdout, r.stderr


def gh(path, method="GET", fields=None, raw=False, expect=None, retry=True):
    """One GitHub API call through the gh CLI. Server errors (5xx, 429), empty or truncated JSON and answers of the
    wrong shape are retried with backoff; a 4xx raises Doubt at once (status in .args[1])."""
    accept = "application/vnd.github.raw+json" if raw else "application/vnd.github+json"
    cmd = ["gh", "api", "-X", method, path, "-H", f"Accept: {accept}"]
    inp = None
    if fields is not None:
        cmd += ["--input", "-"]
        inp = json.dumps(fields)
    err, status = "", None
    for attempt in range(RETRIES if retry else 1):
        if attempt:
            time.sleep(2 ** attempt)
        rc, out, err = _run(cmd, inp)
        if rc != 0:
            m = re.search(r"HTTP (\d{3})", err)
            status = int(m.group(1)) if m else None
            if status == 403 and "rate limit" in err.lower():
                raise RateLimited(f"{method} {path}: {err.strip()[:200]}")
            if status is not None and status < 500 and status != 429:
                raise Doubt(f"{method} {path}: {err.strip()[:200]}", status)
            continue
        if raw:
            return out
        try:
            data = json.loads(out)
        except ValueError:
            err, status = "truncated or empty JSON", None
            continue
        if expect is not None and not isinstance(data, expect):
            err, status = f"unexpected answer {str(data)[:80]}", None
            continue
        return data
    if status == 429:
        raise RateLimited(f"{method} {path}: {err.strip()[:200]}")
    raise Doubt(f"{method} {path}: {err.strip()[:200]}", status)


def main_files(base, ref):
    out = subprocess.run(["git", "-C", base, "ls-tree", "-r", "--name-only", ref, "--", "proofs", "statements",
                          "reductions"], capture_output=True, text=True, encoding="utf-8", errors="replace", check=True).stdout
    return set(out.split("\n")) - {""}


def title_id(title):
    t = re.sub(r"^\s*(proof|statement|reduction)s?\s*:\s*", "", title or "", flags=re.I).strip()
    return t if ID_RE.fullmatch(t) else None


def prooflen(old_text, new_text):
    """'shorter|not_shorter NEW OLD' from tools/prooflen.py, run as the merger runs it."""
    with tempfile.TemporaryDirectory() as d:
        old, new = os.path.join(d, "incumbent.lean"), os.path.join(d, "submitted.lean")
        with open(old, "w", encoding="utf-8") as f:
            f.write(old_text)
        with open(new, "w", encoding="utf-8") as f:
            f.write(new_text)
        r = subprocess.run([sys.executable, "-I", PROOFLEN["path"], old, new],
                           capture_output=True, text=True, encoding="utf-8", errors="replace")
    if r.returncode != 0:
        raise Doubt("prooflen failed")
    return r.stdout.strip()


LANDED_RE = re.compile(r"\(#(\d+)\)\s*$")
POLARITY_RE = re.compile(r"\btheorem\s+OMA\.(solution|disproof)\b")
STAFF = {"OWNER", "MEMBER", "COLLABORATOR"}


def landed_by(base, ref, path):
    """Number of the pull request whose commit last added path on main ("... (#N)"), or None."""
    # --first-parent: main's own commits (a merge, a squash or a group commit), not the contributor's branch commits
    r = subprocess.run(["git", "-C", base, "log", "-1", "--first-parent", "--diff-filter=A", "--format=%s", ref, "--",
                        path],
                       capture_output=True, text=True, encoding="utf-8", errors="replace")
    m = LANDED_RE.search(r.stdout.strip()) if r.returncode == 0 else None
    return int(m.group(1)) if m else None


FLAGGED = set()
PROOFLEN = {"path": os.path.join(TOOLS, "prooflen.py")}


def git_out(base, *args):
    r = subprocess.run(["git", "-C", base, *args], capture_output=True, text=True, encoding="utf-8",
                       errors="replace")
    return r.stdout if r.returncode == 0 else None


def touched_by_self(base, ref, path, n):
    """Any first-parent commit of main that touched path is pull request n's own ("... (#n)")."""
    out = git_out(base, "log", "--first-parent", "--format=%s", ref, "--", path) or ""
    return any(LANDED_RE.search(line.strip()) and int(LANDED_RE.search(line.strip()).group(1)) == n
               for line in out.splitlines())


def changed_after(base, ref, path, parent):
    """True when parent (a statement or reduction) changed on main after the commit that added path; None if unknown."""
    added = (git_out(base, "log", "-1", "--first-parent", "--diff-filter=A", "--format=%ct", ref, "--", path) or "")
    last = (git_out(base, "log", "-1", "--first-parent", "--format=%ct", ref, "--", parent) or "")
    if not added.strip() or not last.strip():
        return None
    return int(last) > int(added)


def parents_of(pid, files_on_main):
    out = [f"statements/{pid}.lean"] if f"statements/{pid}.lean" in files_on_main else []
    m = re.fullmatch(r"(.+\.R\d+)\.H\d+", pid)
    if m and f"reductions/{m.group(1)}.lean" in files_on_main:
        out.append(f"reductions/{m.group(1)}.lean")
    return out


def flagged_ids(base, ref):
    ids = set()
    for src in ("content/open_review.json", "content/community_review.json"):
        try:
            f = json.loads(git_out(base, "show", f"{ref}:{src}") or "{}").get("flagged") or {}
        except ValueError:
            continue
        if isinstance(f, dict):
            ids |= set(f)
    return ids


HELD = set()


def held_prs(base, ref):
    """Numbers in tools/merger_hold.txt on main (one per line, # comments): the merger leaves them alone."""
    r = subprocess.run(["git", "-C", base, "show", f"{ref}:tools/merger_hold.txt"], capture_output=True, text=True, encoding="utf-8", errors="replace")
    return parse_hold(r.stdout) if r.returncode == 0 else set()


def parse_hold(text):
    return {int(x) for x in (re.sub(r"[^0-9]", "", line.split("#")[0]) for line in text.splitlines()) if x}


HOLD_REFRESH = 60.0
_holds = {"read": 0.0}


def refresh_holds():
    """Add the holds on live main (one call); again before a close once HOLD_REFRESH seconds have passed."""
    if time.monotonic() - _holds["read"] >= HOLD_REFRESH or not _holds["read"]:
        HELD.update(parse_hold(contents("tools/merger_hold.txt", "main")))
        _holds["read"] = time.monotonic()


_shallow = {}


def is_shallow(base):
    """A shallow clone treats its boundary commit as a root, so it seems to add every file: landed_by would be wrong."""
    if base not in _shallow:
        r = subprocess.run(["git", "-C", base, "rev-parse", "--is-shallow-repository"], capture_output=True, text=True, encoding="utf-8", errors="replace")
        _shallow[base] = r.returncode != 0 or r.stdout.strip() != "false"
    return _shallow[base]


def polarity(text):
    found = set(POLARITY_RE.findall(text))
    return found.pop() if len(found) == 1 else None


def contents(path, ref):
    return gh(f"repos/{REPO}/contents/{urllib.parse.quote(path)}?ref={ref}", raw=True)


def judge(pr, files_on_main, base, ref, thorough):
    """(decision, path, reason) for one listed pull request; decision is dead, keep, skip or none (not preselected)."""
    n, title = pr["number"], pr.get("title") or ""
    if n in HELD:
        return "skip", "", "on hold (tools/merger_hold.txt)"
    if pr.get("draft"):
        return "skip", "", "draft"
    if HOLD_LABELS & {lb.get("name") for lb in pr.get("labels") or []}:
        return "skip", "", "label needs-human-review"
    if re.match(r"^\s*\[infra\]", title, re.I):
        return "skip", "", "infrastructure proposal"
    if (pr.get("base") or {}).get("ref") != "main":
        return "skip", "", "not into main"
    if pr.get("author_association") in STAFF:
        return "skip", "", "maintainer's pull request"
    tid = title_id(title)
    if not thorough and not (tid and any(f"{d}/{tid}.lean" in files_on_main
                                         for d in ("proofs", "statements", "reductions"))):
        return "none", "", "title names no file on main"
    files = gh(f"repos/{REPO}/pulls/{n}/files?per_page=100", expect=list)
    if len(files) != 1 or not isinstance(files[0], dict):
        return "keep", "", f"{len(files)} changed files"
    path, status = files[0].get("filename", ""), files[0].get("status")
    if not PATH_RE.fullmatch(path):
        return "keep", path, "unexpected path"
    if path not in files_on_main:
        return "keep", path, "path not on main"
    sha = pr["head"]["sha"]
    if is_shallow(base):
        return "keep", path, "needs full history (--base is a shallow clone)"
    landed = landed_by(base, ref, path)
    if landed is None:
        return "keep", path, "no pull request number on the commit that added the file"
    if n == landed:
        # this pull request's own commit is on main: GitHub has not marked it merged yet (its events lag at times);
        # closing it now would record a merged proof as closed
        return "keep", path, "landed by this pull request itself (not yet marked merged)"
    if n < landed:
        return "keep", path, f"filed before #{landed}, which added the file: left for a person"
    if touched_by_self(base, ref, path, n):
        return "keep", path, "a commit of this pull request is on main (not yet marked merged)"
    if path.startswith("proofs/"):
        if status != "added":
            return "keep", path, f"status {status}, left for the merger"
        pid = path[len("proofs/"):-len(".lean")]
        if pid in FLAGGED:
            return "keep", path, "statement flagged: left for the merger"
        for parent in parents_of(pid, files_on_main):
            after = changed_after(base, ref, path, parent)
            if after is None or after:
                return "keep", path, f"{parent} changed after the proof on main landed (or unknown): left for a person"
        submitted = contents(path, sha)
        local = git_out(base, "show", f"{ref}:{path}")
        if not local or not local.strip() or not submitted.strip():
            return "keep", path, "empty or unreadable file"
        mine, theirs = polarity(submitted), polarity(local)
        if mine is None or theirs is None or mine != theirs:
            return "keep", path, "proof and disproof (or unknown polarity): the statement may need a look"
        res = prooflen(local, submitted)
        if not res.startswith("not_shorter "):
            return "keep", path, f"shorter replacement ({res})"
        # main moves: the decision is taken against the proof on main now, as the merger takes it
        live = contents(path, "main")
        if not live.strip():
            return "keep", path, "empty file on main"
        if live == submitted:
            return "keep", path, "identical to the file on main (its own merge, not yet registered?)"
        if polarity(live) != mine:
            return "keep", path, "proof and disproof on live main (or unknown polarity): the statement may need a look"
        res = prooflen(live, submitted)
        if not res.startswith("not_shorter "):
            return "keep", path, f"shorter replacement ({res})"
        return "dead", path, res
    if status != "added":
        return "keep", path, f"status {status}, left for the merger"
    contents(path, "main")  # still on main now (404 raises Doubt)
    return "dead", path, "already on main"


_writes = {"last": 0.0}


def write(path, method, fields, retry):
    wait = _writes["last"] + WRITE_GAP - time.monotonic()
    if wait > 0:
        time.sleep(wait)
    try:
        return gh(path, method, fields, expect=dict, retry=retry)
    except Doubt as e:
        if len(e.args) > 1 and e.args[1] in (403, 429):
            raise RateLimited(e.args[0]) from e
        raise
    finally:
        _writes["last"] = time.monotonic()


def close(n, sha, path, comment):
    """Close pull request n if its head is still sha; returns (closed, reason), closed None when unknown."""
    cur = gh(f"repos/{REPO}/pulls/{n}", expect=dict)
    if cur.get("state") != "open" or (cur.get("base") or {}).get("ref") != "main":
        return False, "no longer open"
    if (cur.get("head") or {}).get("sha") != sha:
        return False, "head changed"
    if cur.get("draft") or HOLD_LABELS & {lb.get("name") for lb in cur.get("labels") or []}:
        return False, "draft or label since"
    refresh_holds()   # a long run: holds added since the start count
    if n in HELD:
        return False, "on hold since the run started"
    try:
        res = write(f"repos/{REPO}/pulls/{n}", "PATCH", {"state": "closed"}, retry=True)
    except RateLimited:
        # refused, or an earlier attempt of the retried PATCH went through before the limit: unknown either way
        STOP["why"] = "rate limited"
        return None, "close refused or unconfirmed (rate limit): check this pull request"
    except Doubt:
        try:
            res = gh(f"repos/{REPO}/pulls/{n}", expect=dict)  # a lost answer may still have closed it
        except RateLimited:
            STOP["why"] = "rate limited"
            return None, "close sent, its answer lost and the re-read rate limited: check this pull request"
        except Doubt:
            return None, "close sent, its answer and the re-read lost: check this pull request"
    if res.get("state") != "closed" or res.get("merged"):
        return False, "close not confirmed"
    if (res.get("head") or {}).get("sha") != sha:
        # pushed to in between: reopened, its new head gets its own check
        new = (res.get("head") or {}).get("sha")
        try:
            write(f"repos/{REPO}/pulls/{n}", "PATCH", {"state": "open"}, retry=True)
        except RateLimited:
            STOP["why"] = "rate limited"
            return True, f"closed but head changed to {new} meanwhile; reopening refused (rate limit): reopen it"
        except Doubt:
            return True, f"closed but head changed to {new} meanwhile; reopening failed: reopen it"
        return False, "head changed while closing; reopened"
    if comment:
        what = "proof" if path.startswith("proofs/") else "submission"
        try:
            write(f"repos/{REPO}/issues/{n}/comments", "POST", {"body": COMMENT.format(path=path, what=what)},
                  retry=False)  # a retried POST could comment twice
        except RateLimited:
            STOP["why"] = "rate limited"
            return True, "closed; comment refused (rate limit)"
        except Doubt:
            return True, "closed; comment failed"
    return True, "closed"


def list_open(max_pages, newest_first):
    page = 1
    while not max_pages or page <= max_pages:
        direction = "desc" if newest_first else "asc"
        prs = gh(f"repos/{REPO}/pulls?state=open&base=main&per_page=100&sort=created&direction={direction}&page={page}",
                 expect=list)
        for p in prs:
            yield {"number": p.get("number"), "title": p.get("title"), "draft": p.get("draft"),
                   "labels": [{"name": lb.get("name")} for lb in p.get("labels") or []],
                   "base": {"ref": (p.get("base") or {}).get("ref")}, "head": {"sha": (p.get("head") or {}).get("sha")},
                   "author_association": p.get("author_association")}
        if len(prs) < 100:
            return
        page += 1


def main(argv=None):
    ap = argparse.ArgumentParser(description=__doc__.split("\n")[0])
    ap.add_argument("--base", required=True, help="a local checkout of main")
    ap.add_argument("--ref", default="HEAD", help="the commit of main in --base (default HEAD)")
    ap.add_argument("--apply", action="store_true", help="close (default: dry run)")
    ap.add_argument("--limit", type=int, default=200, help="most pull requests closed in one run (default 200)")
    ap.add_argument("--no-comment", action="store_true", help="close without the comment")
    ap.add_argument("--max-pages", type=int, default=0, help="pages of 100 open pull requests to read (0: all)")
    ap.add_argument("--newest-first", action="store_true", help="newest pull requests first (default oldest)")
    ap.add_argument("--thorough", action="store_true", help="read the file list of every pull request, not only "
                    "those whose title names a file on main")
    a = ap.parse_args(argv)
    if a.apply and is_shallow(a.base):
        ap.error("--base is a shallow clone: git fetch --unshallow first (the pull request that added a file is "
                 "read from main's history)")
    refsha = (git_out(a.base, "rev-parse", "--verify", a.ref + "^{commit}") or "").strip()
    try:  # files, holds and "(#N)" come from --ref: it must be main or behind it, never a branch beside it
        cmp = gh(f"repos/{REPO}/compare/{refsha}...main", expect=dict)
        ok_ref = cmp.get("status") in ("ahead", "identical")
    except (Doubt, RateLimited) as e:
        ok_ref = False
        print(f"cannot compare --ref with main: {e.args[0]}", file=sys.stderr)
    if not ok_ref:
        print(f"--ref {a.ref} ({refsha or 'unknown'}) is not main or an ancestor of it", file=sys.stderr)
        if a.apply:
            return {"stopped: --ref not on main": 1}
    FLAGGED.clear()
    FLAGGED.update(flagged_ids(a.base, a.ref))
    src = git_out(a.base, "show", f"{a.ref}:tools/prooflen.py")
    if src:  # the rule as main has it, not as this copy of the tools
        d = tempfile.mkdtemp(prefix="sweep_prooflen_")
        PROOFLEN["path"] = os.path.join(d, "prooflen.py")
        with open(PROOFLEN["path"], "w", encoding="utf-8") as f:
            f.write(src)
    on_main = main_files(a.base, a.ref)
    HELD.clear()
    HELD.update(held_prs(a.base, a.ref))
    _holds["read"] = 0.0
    try:  # maintainers add holds all day: the list on live main counts too, and a sweep that cannot read it stops
        refresh_holds()
    except (Doubt, RateLimited) as e:
        print(f"cannot read tools/merger_hold.txt on main: {e.args[0]}", file=sys.stderr)
        if a.apply:
            return {"stopped: hold list unreadable": 1}
    counts, closed = {}, 0
    STOP.clear()
    print("pr\thead\tpath\tdecision")
    listing = list_open(a.max_pages, a.newest_first)
    if a.apply:
        # each close removes a pull request from the open list and shifts every later page by one: read the whole
        # listing before the first close, so no pull request is skipped
        try:
            listing = iter(list(listing))
        except Doubt as e:
            print(f"listing stopped: {e.args[0]}", file=sys.stderr)
            return {"stopped: listing failed": 1}
        except RateLimited as e:
            print(f"listing stopped: {e.args[0]}", file=sys.stderr)
            return {"stopped: rate limited": 1}
    while True:
        try:
            pr = next(listing)
        except StopIteration:
            break
        except Doubt as e:  # a listing page that keeps failing: stop cleanly, the next run starts over
            print(f"listing stopped: {e.args[0]}", file=sys.stderr)
            counts["stopped: listing failed"] = 1
            break
        except RateLimited as e:
            print(f"listing stopped: {e.args[0]}", file=sys.stderr)
            counts["stopped: rate limited"] = 1
            break
        if a.apply and closed >= a.limit:
            counts["stopped at limit"] = 1
            break
        n, path = pr.get("number"), ""
        try:
            decision, path, reason = judge(pr, on_main, a.base, a.ref, a.thorough)
            if decision == "dead" and a.apply:
                ok, why = close(n, pr["head"]["sha"], path, not a.no_comment)
                decision, reason = ("closed", why) if ok else ("closed?", why) if ok is None else ("keep", why)
                closed += ok is not False
            elif decision == "dead":
                decision = "would close"
        except RateLimited as e:
            decision, reason, STOP["why"] = "keep", f"rate limited, stopping: {e.args[0]}", "rate limited"
        except Doubt as e:
            decision, path, reason = "keep", "", f"doubt: {e.args[0]}"
        except (KeyError, TypeError, AttributeError) as e:
            decision, path, reason = "keep", "", f"doubt: unexpected answer ({e!r})"
        counts[decision] = counts.get(decision, 0) + 1
        if decision != "none":
            print(f"{n}\t{tsv((pr.get('head') or {}).get('sha', ''))}\t{tsv(path)}\t{decision}: {tsv(reason)}",
                  flush=True)
        if STOP.get("why"):
            counts["stopped: " + STOP["why"]] = 1
            break
    counts["listed"] = sum(v for k, v in counts.items() if not k.startswith("stopped"))
    for k in sorted(counts):
        print(f"{k}\t{counts[k]}", file=sys.stderr)
    return counts


def tsv(x):
    """A field of the report: control characters (tab, newline, escape) from a pull request's file name escaped."""
    return re.sub(r"[\x00-\x1f\x7f]", lambda m: "\\x%02x" % ord(m.group()), str(x))


def failed(counts):
    """A run that stopped early (listing, rate limit, hold list) is a failure for cron; the --limit stop is not."""
    return any(k.startswith("stopped") and k != "stopped at limit" for k in counts)


if __name__ == "__main__":
    sys.exit(1 if failed(main()) else 0)
