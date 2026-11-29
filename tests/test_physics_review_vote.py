#!/usr/bin/env python3
"""tools/physics_review_vote.py against a mocked GitHub API (no network). Run: python3 -I tests/test_physics_review_vote.py
The problem id here is a clearly marked example."""
import base64
import contextlib
import io
import json
import os
import sys

HERE = os.path.dirname(os.path.abspath(__file__))
sys.path.insert(0, os.path.join(HERE, "..", "tools"))
os.environ.update({"REPO": "owner/repo", "DRY_RUN": "1", "PHYSICS_PROPOSALS": "1"})
import physics_review_vote as prv  # noqa: E402

pv = prv.pv
FAIL = 0
PID = "example-fixture-problem"


def ok(cond, name):
    global FAIL
    print(("ok   " if cond else "FAIL ") + name)
    FAIL += not cond


def body(pid=PID, finding="The problem was already settled elsewhere"):
    return f"### Physics problem id\n\n{pid}\n\n### Finding\n\n<!-- keep ONE line: -->\n{finding}\n\n### Evidence\n\nhttps://example.org/paper shows it.\n"


def issue(b, created="2020-01-01T00:00:00Z", labels=()):
    return {"number": 9, "user": {"login": "reporter"}, "labels": [{"name": l} for l in labels], "body": b, "created_at": created}


def world(comments, existing=None):
    content = base64.b64encode(json.dumps(existing or {"reviews": []}).encode()).decode()

    def api(path, method="GET", fields=None, paginate=False):
        if "/issues/9/comments" in path:
            return comments
        if path.startswith("users/"):
            return {"type": "User", "created_at": "2015-01-01T00:00:00Z"}
        if "/collaborators/" in path:
            return {"permission": "read"}
        if path.startswith("search/issues"):
            return {"total_count": 1, "items": []}
        if "/contents/" in path:
            return {"content": content, "sha": "s1"}
        raise AssertionError(f"unexpected {method} {path}")
    return api


def c(login, text):
    return {"user": {"login": login, "type": "User"}, "body": text}


def run(iss, comments, existing=None):
    pv.api = world(comments, existing)
    pv._qual.clear()
    out = io.StringIO()
    with contextlib.redirect_stdout(out):
        prv.process(iss, {PID})
    return out.getvalue()


two = [c("a", "/confirm checked the paper"), c("b", "/confirm")]
o = run(issue(body()), two)
ok("would record example-fixture-problem as already settled elsewhere" in o, "two confirmations record a settled finding")
o = run(issue(body(finding="The verification contract promises more than its check can establish")), two)
ok("not checkable as its contract promises" in o, "contract finding")
o = run(issue(body()), [c("a", "/confirm")])
ok("1 of 2 confirmations" in o, "one confirmation is not enough")
o = run(issue(body()), two + [c("d", "/object the paper is about another model")])
ok("objection by @d" in o, "an objection blocks")
o = run(issue(body()), [c("a", "/confirm"), c("reporter", "/confirm")])
ok("1 of 2 confirmations" in o, "the reporter's own confirmation is not counted")
o = run(issue(body(), labels=["review-hold"]), two)
ok("on hold by a maintainer" in o, "hold label blocks")
o = run(issue(body(), created="2099-01-01T00:00:00Z"), two)
ok("h minimum" in o, "24 hour minimum")
o = run(issue(body(pid="no-such-problem")), two)
ok("is not a physics problem id" in o, "unknown id")
o = run(issue(body().replace("The problem was already settled elsewhere", "The problem was already settled elsewhere\nThe statement is not precise")), two)
ok("Keep exactly one" in o, "two findings left: asks to keep one")
o = run(issue(body()), two, existing={"reviews": [{"problem": PID, "finding": "settled", "issue": 3}]})
ok("Already recorded." in o, "no duplicate entry")
ok(prv.finding_of("x\nThe statement is not precise, or ...") == "misstated", "finding_of reads the line")
# off by default
os.environ["PHYSICS_PROPOSALS"] = "0"
pv.api = lambda *a, **k: (_ for _ in ()).throw(AssertionError("no API call when off"))
prv.main()
ok(True, "main() makes no API call without PHYSICS_PROPOSALS=1")

print(f"\n{'FAILED' if FAIL else 'all passed'} ({FAIL} failures)")
sys.exit(1 if FAIL else 0)
