"""verdict_one.sh: a proof filed before its statement or reduction reached main is rejected for good (owner, #146024).

Labelled filed-early, explained and closed; the label keeps a later head from reviving it. A proof whose prerequisite
was on main when it was filed, and any other rejection, are handled as before."""
import json
import os
from pathlib import Path
import shutil
import subprocess
import tempfile
import unittest

REPO = Path(__file__).resolve().parents[1]
MISSING_STATEMENT = "lint: {id} has no Lean statement yet: send statements/{id}.lean first (it must be reviewed and merged)"
MISSING_REDUCTION = ("lint: a step needs its reduction merged first: wait for reductions/{red}.lean on main before "
                     "filing proofs/{id}.lean")
GH = """#!/bin/sh
printf '%s\\n' "$*" >> "$GH_LOG"
case "$*" in
  "api repos/example/test/pulls/7") cat "$PR_JSON" ;;
  "api repos/example/test/commits?"*) cat "$ADDED_AT" ;;
  *"/comments -f body="*|*"/labels -f labels[]="*|"api -X PATCH repos/example/test/pulls/7 -f state=closed") ;;
  *) exit 1 ;;
esac
"""


class FiledEarlyTest(unittest.TestCase):
    def setUp(self):
        temp = tempfile.TemporaryDirectory()
        self.addCleanup(temp.cleanup)
        self.root = Path(temp.name)
        self.source, self.slot, self.bin = self.root / "origin", self.root / "work_1", self.root / "bin"
        for d in (self.source, self.slot / "artifact", self.bin):
            d.mkdir(parents=True)
        self.git("init", "-q", "-b", "main")
        self.git("config", "user.email", "t@example.com")
        self.git("config", "user.name", "t")
        (self.source / "README").write_text("main\n")
        self.git("add", ".")
        self.git("commit", "-qm", "main")
        (self.bin / "gh").write_text(GH)
        (self.bin / "gh").chmod(0o755)
        (self.bin / "flock").write_text("#!/bin/sh\nexit 1\n")   # the comment gate stays closed
        (self.bin / "flock").chmod(0o755)

    def git(self, *args, cwd=None):
        return subprocess.check_output(["git", "-C", str(cwd or self.source), *args], text=True).strip()

    def on_main(self, path):
        (self.source / path).parent.mkdir(parents=True, exist_ok=True)
        (self.source / path).write_text("merged\n")
        self.git("add", ".")
        self.git("commit", "-qm", "prerequisite")

    def run_verdict(self, pid, verdict, reason, created="2026-11-30T07:00:00Z", added="2026-11-30T07:30:00Z", labels=()):
        main = self.git("rev-parse", "main")
        self.git("checkout", "-q", "-b", f"pr-{pid}")
        (self.source / "proofs").mkdir(exist_ok=True)
        (self.source / f"proofs/{pid}.lean").write_text("proof\n")
        self.git("add", ".")
        self.git("commit", "-qm", "proof")
        head = self.git("rev-parse", "HEAD")
        merge = self.git("commit-tree", "HEAD^{tree}", "-p", main, "-p", head, "-m", "merge")
        self.git("update-ref", "refs/pull/7/merge", merge)
        self.git("checkout", "-q", "main")
        shutil.rmtree(self.slot / "base", ignore_errors=True)
        subprocess.run(["git", "clone", "-q", self.source.as_uri(), "base"], cwd=self.slot, check=True)
        (self.slot / "base/data").mkdir()
        (self.slot / "base/data/catalog.json").write_text('{"problems": []}')
        (self.slot / "base/tools").mkdir()
        (self.slot / "artifact/pr.txt").write_text("7\n")
        (self.slot / "artifact/verdict.json").write_text(json.dumps({"verdict": verdict, "reason": reason}))
        pr = {"number": 7, "state": "open", "base": {"ref": "main"}, "head": {"sha": head}, "changed_files": 1,
              "created_at": created, "draft": False, "labels": [{"name": n} for n in labels]}
        (self.root / "pr.json").write_text(json.dumps(pr))
        # the commits API answer for the prerequisite, as verdict_one.sh's --jq prints it: "<count> <oldest date>"
        prereq = (f"reductions/{pid.rsplit('.', 1)[0]}.lean" if ".R" in pid and pid.rsplit(".", 1)[1].startswith("H")
                  else f"statements/{pid}.lean")
        present = subprocess.run(["git", "-C", str(self.source), "cat-file", "-e", f"main:{prereq}"]).returncode == 0
        (self.root / "added").write_text(f"1 {added}\n" if present else "0 -\n")
        log = self.root / "gh.log"
        log.write_text("")
        for name in ("reason.txt", "decision.txt"):
            (self.slot / name).unlink(missing_ok=True)
        env = {**os.environ, "REPO": "example/test", "HEAD_SHA": head, "RUN_URL": "https://example.invalid/run",
               "RUN_ID": "1", "RUN_ATTEMPT": "1", "GH_LOG": str(log), "PR_JSON": str(self.root / "pr.json"),
               "ADDED_AT": str(self.root / "added"), "PATH": str(self.bin) + os.pathsep + os.environ["PATH"]}
        env.pop("GITHUB_WORKSPACE", None)
        result = subprocess.run(["bash", REPO / "tools/verdict_one.sh"], cwd=self.slot, env=env, text=True,
                                capture_output=True)
        self.assertEqual(result.returncode, 0, result.stderr)
        calls = log.read_text()
        reason_file = self.slot / "reason.txt"
        return result.stdout, calls, reason_file.read_text() if reason_file.exists() else ""

    def assert_closed(self, out, calls, reason, prerequisite):
        self.assertIn("REJECTED for good (filed early)", out)
        self.assertIn("labels -f labels[]=filed-early", calls)
        self.assertIn("api -X PATCH repos/example/test/pulls/7 -f state=closed", calls)
        self.assertIn("open a new pull request once it is on main", calls)
        self.assertIn(f"filed before its prerequisite `{prerequisite}`", reason)

    def assert_open(self, calls):
        self.assertNotIn("state=closed", calls)
        self.assertNotIn("filed-early", calls)

    def test_statement_missing_on_main(self):
        self.assert_closed(*self.run_verdict("mo-1", "rejected", MISSING_STATEMENT.format(id="mo-1")),
                           "statements/mo-1.lean")

    def test_step_whose_reduction_is_missing(self):
        reason = MISSING_REDUCTION.format(red="X.x.R1", id="X.x.R1.H2")
        self.assert_closed(*self.run_verdict("X.x.R1.H2", "rejected", reason), "reductions/X.x.R1.lean")

    def test_prerequisite_merged_after_the_pull_request_was_opened(self):
        self.on_main("statements/mo-2.lean")
        out, calls, reason = self.run_verdict("mo-2", "rejected", MISSING_STATEMENT.format(id="mo-2"),
                                              created="2026-11-30T07:00:00Z", added="2026-11-30T07:30:00Z")
        self.assertIn("commits?sha=main&path=statements/mo-2.lean", calls)
        self.assert_closed(out, calls, reason, "statements/mo-2.lean")

    def test_prerequisite_already_merged_when_filed(self):
        self.on_main("statements/mo-3.lean")
        out, calls, reason = self.run_verdict("mo-3", "rejected", MISSING_STATEMENT.format(id="mo-3"),
                                              created="2026-11-30T08:00:00Z", added="2026-11-30T07:30:00Z")
        self.assert_open(calls)
        self.assertEqual(reason, MISSING_STATEMENT.format(id="mo-3") + "\n")

    def test_other_rejections_unchanged(self):
        out, calls, reason = self.run_verdict("mo-4", "rejected", "does not compile")
        self.assert_open(calls)
        self.assertEqual(reason, "does not compile\n")

    def test_api_failure_leaves_it_open(self):
        (self.bin / "gh").write_text(GH.replace('"api repos/example/test/commits?"*) cat "$ADDED_AT" ;;',
                                                '"api repos/example/test/commits?"*) exit 1 ;;'))
        out, calls, reason = self.run_verdict("mo-6", "rejected", MISSING_STATEMENT.format(id="mo-6"))
        self.assert_open(calls)

    def test_label_keeps_a_new_head_closed(self):
        out, calls, reason = self.run_verdict("mo-5", "accepted", "kernel accepted", labels=("filed-early",))
        self.assert_closed(out, calls, reason, "statements/mo-5.lean")
        self.assertNotIn("/merge", calls)


if __name__ == "__main__":
    unittest.main()
