#!/usr/bin/env python3
"""Community vote on review reports about listed physics problems. Trusted stage, run from main next to
tools/review_vote.py (.github/workflows/proposals.yml), only when PHYSICS_PROPOSALS=1.

An issue titled "Physics review: <id> — ..." (the pre-filled link on each physics problem page) has the sections
"### Physics problem id", "### Finding" (one of the three lines below) and "### Evidence". It is recorded in
content/physics/reviews.json when
  - the id is a problem of content/physics/problems/;
  - at least CONFIRMS established contributors other than the reporter posted a comment line starting with /confirm
    (same rules as tools/review_vote.py: account at least 60 days old, a merged pull request here or write access);
  - nobody qualified has /object as their latest command; it has been open MIN_OPEN_HOURS; no "review-hold" label.
The problem then shows as "Flagged by review" with the finding. Nothing is deleted; a maintainer can revert.

Env: GH_TOKEN, REPO, PHYSICS_PROPOSALS=1. Optional: DRY_RUN=1, CONFIRMS (2), MIN_OPEN_HOURS (24).
"""
import base64
import datetime as dt
import json
import os
import re
import sys
import urllib.parse

sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
import review_vote as rv  # noqa: E402  (sections, clean, CONFIRMS, HOLD; proposal_vote through it)
import physics_check  # noqa: E402

pv = rv.pv
MARK = "<!-- physics-review-tally -->"
PATH = "content/physics/reviews.json"
FINDINGS = {
    "already settled": "settled",
    "not precise": "misstated",
    "promises more than": "not-checkable",
}
WHAT = {"settled": "already settled elsewhere", "misstated": "not precise or mis-stated", "not-checkable": "not checkable as its contract promises"}


def comment(num, body, cs=None):
    if pv.DRY:
        print(f"--- #{num} ---\n{body}\n")
        return
    if cs is None:
        cs = pv.api(f"repos/{pv.REPO}/issues/{num}/comments?per_page=100", paginate=True) or []
    mine = [c for c in cs if MARK in (c.get("body") or "") and c["user"]["login"] == "github-actions[bot]"]
    if mine:
        if mine[-1]["body"] != body:
            pv.api(f"repos/{pv.REPO}/issues/comments/{mine[-1]['id']}", "PATCH", {"body": body})
    else:
        pv.api(f"repos/{pv.REPO}/issues/{num}/comments", "POST", {"body": body})


def get_file(path):
    """(json, sha) of a small file on main, or ({"reviews": []}, None). Calls pv.api at call time (tests replace it)."""
    try:
        r = pv.api(f"repos/{pv.REPO}/contents/{urllib.parse.quote(path)}?ref=main")
    except RuntimeError as e:
        if "404" in str(e) or "Not Found" in str(e):
            return {"reviews": []}, None
        raise
    return json.loads(base64.b64decode(r["content"]).decode("utf-8")), r["sha"]


def put_file(path, data, sha, message):
    body = {"message": message, "branch": "main",
            "content": base64.b64encode((json.dumps(data, ensure_ascii=False, indent=1) + "\n").encode()).decode()}
    if sha:
        body["sha"] = sha
    pv.api(f"repos/{pv.REPO}/contents/{urllib.parse.quote(path)}", "PUT", body)


def finding_of(text):
    """The finding code, or None when there is not exactly one of the three lines left."""
    lines = [l for l in (text or "").lower().splitlines() if l.strip() and not l.strip().startswith("<!--")]
    found = {code for l in lines for key, code in FINDINGS.items() if key in l}
    return found.pop() if len(found) == 1 else None


def process(issue, ids):
    num, reporter = issue["number"], issue["user"]["login"]
    labels = {l["name"] for l in issue.get("labels", [])}
    sec = rv.sections(issue.get("body"))
    pid = rv.clean(sec.get("physics problem id", ""), 100).strip("` ")
    head = [MARK, "**Community check of this physics review report**\n"]
    how = (f"How it works: established contributors (GitHub account at least {pv.MIN_ACCOUNT_DAYS} days old with a merged pull "
           "request here, other than the reporter) check the evidence and post a comment whose line starts with `/confirm`, or "
           f"`/object` with a reason. With {rv.CONFIRMS} confirmations, no objection and {rv.MIN_OPEN_HOURS} h open, the finding is "
           "recorded on the problem's page (https://lefttosolve.com/physics), crediting the reporter and the confirmers.")
    if pid not in ids:
        comment(num, "\n".join(head + [f"`{pid or '?'}` is not a physics problem id (use the id from lefttosolve.com/physics/p/<id>). "
                                       "Edit the issue to fix it.", "", how]))
        return
    code = finding_of(sec.get("finding", ""))
    if not code:
        comment(num, "\n".join(head + ["Keep exactly one of the three lines under **Finding** (edit the issue).", "", how]))
        return
    allc = pv.api(f"repos/{pv.REPO}/issues/{num}/comments?per_page=100", paginate=True) or []
    cmds = {}
    for c in allc:
        u = c.get("user") or {}
        if u.get("type") != "User":
            continue
        for line in (c.get("body") or "").splitlines():
            t = (line.strip().lower().split() or [""])[0].rstrip(".,:;")
            if t in ("/confirm", "/object"):
                cmds[u["login"]] = t
    confirms, objections, ignored = [], [], []
    for login, cmd in sorted(cmds.items()):
        if login.lower() == reporter.lower():
            continue
        good, why = pv.qualifies(login)
        if not good:
            ignored.append(f"@{login} ({why})")
        elif cmd == "/confirm":
            confirms.append(login)
        else:
            objections.append(login)
    blockers = []
    if len(confirms) < rv.CONFIRMS:
        blockers.append(f"{len(confirms)} of {rv.CONFIRMS} confirmations")
    if objections:
        blockers.append("objection by " + ", ".join("@" + o for o in objections))
    if (pv.NOW - pv.ts(issue["created_at"])).total_seconds() / 3600 < rv.MIN_OPEN_HOURS:
        ready = (pv.ts(issue["created_at"]) + dt.timedelta(hours=rv.MIN_OPEN_HOURS)).strftime("%Y-%m-%d %H:%M UTC")
        blockers.append(f"can be recorded from {ready} ({rv.MIN_OPEN_HOURS} h minimum)")
    if rv.HOLD in labels:
        blockers.append("on hold by a maintainer")
    lines = head + [f"- Physics problem: `{pid}` · finding: {WHAT[code]} · reported by @{reporter}",
                    f"- Confirmations: {len(confirms)}/{rv.CONFIRMS}" + (" (" + ", ".join("@" + c for c in confirms) + ")" if confirms else "")]
    if objections:
        lines.append("- Objections: " + ", ".join("@" + o for o in objections))
    if ignored:
        lines.append("- Not counted: " + "; ".join(ignored))
    lines += ["", how, ""]
    if blockers:
        comment(num, "\n".join(lines + ["Not recorded yet:\n" + "\n".join(f"- {b}" for b in blockers)]), allc)
        print(f"#{num}: waiting ({'; '.join(blockers)})")
        return
    entry = {"problem": pid, "finding": code, "issue": num, "date": pv.NOW.date().isoformat(),
             "note": rv.clean(sec.get("evidence", ""), 600), "by": [reporter] + confirms}
    data, sha = get_file(PATH)
    data.setdefault("reviews", [])
    if any(r.get("issue") == num or (r.get("problem") == pid and r.get("finding") == code) for r in data["reviews"]):
        comment(num, "\n".join(lines + ["Already recorded."]), allc)
        return
    if pv.DRY:
        print(f"#{num}: would record {pid} as {WHAT[code]}")
        return
    data["reviews"].append(entry)
    put_file(PATH, data, sha, f"Physics community review: {pid} {WHAT[code]} (issue {num})")
    comment(num, "\n".join(lines + [f"**Recorded:** `{pid}` {WHAT[code]}, crediting @{reporter} and "
                                    + ", ".join("@" + c for c in confirms) + ". A maintainer can still revert it."]), allc)
    pv.api(f"repos/{pv.REPO}/issues/{num}", "PATCH", {"state": "closed", "state_reason": "completed"})
    print(f"#{num}: {pid} recorded")
    return True


def main():
    if os.environ.get("PHYSICS_PROPOSALS") != "1":
        return
    q = f'repo:{pv.REPO} is:issue is:open in:title "Physics review:"'
    items = pv.api(f"search/issues?q={urllib.parse.quote(q)}&per_page=100")["items"]
    items = [i for i in items if i["title"].startswith("Physics review:")]
    if not items:
        return
    ids = physics_check.known_catalogue()[0]
    wrote = 0
    for it in items:
        try:
            wrote += bool(process(it, ids))
        except Exception as e:
            print(f"#{it['number']}: error {e}")
    if wrote and not pv.DRY:
        try:
            pv.api(f"repos/{pv.REPO}/actions/workflows/deploy-cloudflare.yml/dispatches", "POST", {"ref": "main"})
        except RuntimeError as e:
            print(f"deploy dispatch failed: {e}")


if __name__ == "__main__":
    main()
