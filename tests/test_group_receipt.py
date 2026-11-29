"""Exercise journaled publication and cold recovery through the real group leader."""
import base64
import json
import os
from pathlib import Path
import shutil
import subprocess
import sys
import tempfile
import unittest


TOOLS = Path(__file__).resolve().parents[1] / 'tools'
sys.path.insert(0, str(TOOLS))
import group_receipt


class GroupReceiptTest(unittest.TestCase):
    def setUp(self):
        temp = tempfile.TemporaryDirectory()
        self.addCleanup(temp.cleanup)
        self.root = Path(temp.name)
        self.work = self.root / 'work_1'
        self.work.mkdir()
        self.repo = self.work / 'base'
        self.remote = self.root / 'server.git'
        self.git(self.root, 'init', '-q', '-b', 'main', self.repo)
        self.git(self.root, 'init', '-q', '--bare', '-b', 'main', self.remote)
        self.git(self.repo, 'config', 'user.name', 'fixture')
        self.git(self.repo, 'config', 'user.email', 'fixture@example.test')
        self.git(self.repo, 'commit', '-qm', 'initial', '--allow-empty')
        self.git(self.repo, 'remote', 'add', 'origin', self.remote.as_uri())
        self.main = self.git(self.repo, 'rev-parse', 'HEAD')
        self.git(self.repo, 'push', '-q', 'origin', 'main')
        self.spool = self.root / 'spool'
        self.requests = self.spool / 'req'
        self.requests.mkdir(parents=True)
        (self.spool / 'res').mkdir()
        self.tools = self.repo / 'tools'
        self.tools.mkdir()
        for name in ('group_receipt.py', 'group_commits.py', 'prooflen.py'):
            shutil.copy(TOOLS / name, self.tools)
        control = self.root / 'base/.github'
        control.mkdir(parents=True)
        self.control = control / 'merger-writer-receipts'
        self.control.write_text('use 4102444800\n')
        (self.repo / '.github').mkdir()
        (self.repo / '.github/merger-push-gap').write_text('0\n')
        self.script = self.root / 'leader.sh'
        actual = (TOOLS / 'git_merge.sh').read_text()
        functions = actual[actual.index('try_group_build() {'):actual.index('\nfor ROUND in ')]
        self.script.write_text(functions.replace('/tmp/oma-last-group-push', '"$GITHUB_WORKSPACE/last-group-push"') + '''
set -uo pipefail
G="git -C base"; MYREPO=$(git -C base rev-parse --absolute-git-dir)
MAXCHAIN=60; RACE=non-fast-forward
ID=(-c user.name=fixture -c user.email=fixture@example.test)
lead
''')
        self.env = {**os.environ, 'GITHUB_WORKSPACE': str(self.root), 'Q': str(self.spool), 'OMA_PUSH_GAP': '0'}

    def git(self, repo, *args):
        return subprocess.check_output(['git', '-C', repo, *args], text=True).strip()

    def queue(self, number, revision=None):
        if revision is not None:
            key, head, path = revision
            (self.requests / key).write_text(f'{number}\t{head}\t{path}\tnew\t{os.getpid()}\t{base64.b64encode(f"Proof #{number}".encode()).decode()}\t-\n')
            return revision
        self.git(self.repo, 'switch', '-q', '--detach', self.main)
        path = f'proofs/{number}.lean'
        (self.repo / 'proofs').mkdir(exist_ok=True)
        (self.repo / path).write_text(f'checked {number}\n')
        self.git(self.repo, 'add', path)
        self.git(self.repo, 'commit', '-qm', f'pull {number}')
        head = self.git(self.repo, 'rev-parse', 'HEAD')
        self.git(self.repo, 'push', '-q', 'origin', f'{head}:refs/pull/{number}/head')
        key = f'17959800000000000{number}.{number}.{os.getpid()}'
        title = base64.b64encode(f'Proof #{number}'.encode()).decode()
        (self.requests / key).write_text(f'{number}\t{head}\t{path}\tnew\t{os.getpid()}\t{title}\t-\n')
        return key, head, path

    def lead(self, behavior=None):
        env = self.env.copy()
        if behavior:
            bin_dir = self.root / 'bin'
            bin_dir.mkdir(exist_ok=True)
            shim = bin_dir / 'git'
            shim.write_text('''#!/bin/sh
case " $* " in
  *' push '*' --atomic '*)
    if [ "$TEST_PUSH" = lost ]; then "$REAL_GIT" "$@" || exit "$?"; fi
    echo 'Simulated transport error' >&2
    exit 1 ;;
esac
exec "$REAL_GIT" "$@"
''')
            shim.chmod(0o755)
            env.update(PATH=f'{bin_dir}:{env["PATH"]}', REAL_GIT=shutil.which('git'), TEST_PUSH=behavior)
        result = subprocess.run(['bash', self.script], cwd=self.work, env=env,
                                capture_output=True, text=True, timeout=30)
        self.assertEqual(result.returncode, 0, result.stderr)
        return result

    def result(self, key):
        return (self.spool / 'res' / key).read_text().strip().split('\t')

    def test_lost_response_and_cold_credit_recovery(self):
        records = [self.queue(20), self.queue(21)]
        self.assertIn('journal-confirmed', self.lead('lost').stderr)
        previous = self.main
        expected = []
        for pr, (key, head, path) in zip(('20', '21'), records, strict=True):
            result, sha = self.result(key)
            self.assertEqual(result, 'JOURNALED')
            self.assertEqual(self.git(self.remote, 'show', '-s', '--format=%P', sha), f'{previous} {head}')
            self.assertEqual(self.git(self.remote, 'diff', '--name-only', previous, sha), path)
            expected.append([pr, head, sha])
            previous = sha
        self.assertEqual(self.git(self.remote, 'rev-parse', 'main'), previous)
        receipt = self.git(self.remote, 'rev-parse', group_receipt.REF)
        manifest = json.loads(self.git(self.remote, 'show', f'{receipt}:group.json'))
        self.assertEqual(manifest, dict(version=1, base=self.main, tip=previous, members=expected))

        fresh = self.root / 'cold'
        self.git(self.root, 'init', '-q', fresh)
        self.git(fresh, 'remote', 'add', 'origin', self.remote.as_uri())
        inbox, cursor = fresh / 'credit.txt', fresh / 'cursor'
        self.assertEqual(group_receipt.recover(fresh, inbox, cursor), 2)
        credit = ''.join(' '.join(member) + '\n' for member in expected)
        self.assertEqual(inbox.read_text(), credit)
        self.assertEqual(cursor.read_text().strip(), receipt)
        self.assertIsNone(group_receipt.recover(fresh, inbox, cursor))
        out = self.queue(22)
        self.assertIn('journaled', self.lead().stderr)
        status, merge = self.result(out[0])
        self.assertEqual(status, 'JOURNALED')
        latest = f'22 {out[1]} {merge}\n'
        self.assertEqual(group_receipt.recover(fresh, inbox, cursor), 1)
        self.assertEqual(inbox.read_text(), credit + latest)
        older_checkpoint = fresh / 'older-cursor'
        older_checkpoint.write_text(receipt + '\n')
        restored_inbox = fresh / 'restored-inbox.txt'
        self.assertEqual(group_receipt.recover(fresh, restored_inbox, older_checkpoint), 1)
        self.assertEqual(restored_inbox.read_text(), latest)
        absent_cursor = fresh / 'absent-cursor'
        absent_cursor.write_text('f' * 40 + '\n')
        with self.assertRaises(ValueError):
            group_receipt.recover(fresh, inbox, absent_cursor)
        self.assertEqual(absent_cursor.read_text().strip(), 'f' * 40)
        self.assertEqual(inbox.read_text(), credit + latest)

    def test_unconfirmed_push_defers_review_and_expiry_restores_baseline(self):
        revision = self.queue(20)
        key = revision[0]
        self.lead('refused')
        self.assertEqual(self.result(key), ['DEFER', '-'])
        self.assertEqual(self.git(self.remote, 'rev-parse', 'main'), self.main)
        self.assertIsNone(group_receipt.remote_receipt(self.repo))
        self.control.write_text('use 1000000000\n')
        self.queue(20, revision)
        self.lead()
        self.assertEqual(self.result(key)[0], 'OK')
        self.assertIsNone(group_receipt.remote_receipt(self.repo))


if __name__ == '__main__':
    unittest.main()
