from __future__ import annotations

import os
import subprocess
import sys
import tempfile
import unittest
from dataclasses import replace
from pathlib import Path

from verified_agent import Binding, Rejected, Store


KEY = Binding(1, 2, 3, 4, 5)
EVIDENCE = {"key": KEY, "verified": True}
ROOT = Path(__file__).resolve().parents[1]


def crash_child(folder: Path, cut: str):
    store = Store(folder / "state.sqlite", KEY, 7)
    store.apply("claim")
    if cut == "claimed":
        os._exit(71)
    store.apply("issue", **EVIDENCE)
    with (folder / "synthetic-effect").open("xb") as f:
        f.write(b"one synthetic attempt\n")
        f.flush()
        os.fsync(f.fileno())
    os._exit(72)


class ReferenceTests(unittest.TestCase):
    def setUp(self):
        self.tmp = tempfile.TemporaryDirectory()
        self.addCleanup(self.tmp.cleanup)
        self.root = Path(self.tmp.name)
        self.store = Store(self.root / "state.sqlite", KEY, 7)
        self.addCleanup(lambda: self.store.close())

    def apply(self, event, **kwargs):
        return self.store.apply(event, **kwargs)

    def rejected(self, event, **kwargs):
        before = self.store.state()
        with self.assertRaises(Rejected):
            self.apply(event, **kwargs)
        self.assertEqual(self.store.state(), before)

    def claimed(self):
        self.apply("claim")

    def issued(self):
        self.claimed()
        self.apply("issue", **EVIDENCE)

    def delivered(self):
        self.issued()
        self.apply("receipt", **EVIDENCE)

    def test_success(self):
        self.delivered()
        self.assertEqual(self.store.state().phase, "delivered")
        self.assertEqual(self.store.state().issues, 1)
        self.rejected("issue", **EVIDENCE)

    def test_denied(self):
        self.claimed()
        self.rejected("issue", key=KEY, verified=False)
        self.apply("cancelBeforeEffect")
        self.assertEqual(self.store.state().issues, 0)

    def test_wrong_owner(self):
        self.claimed()
        self.rejected("issue", key=replace(KEY, owner=99), verified=True)

    def test_wrong_epoch(self):
        self.claimed()
        self.rejected("issue", key=replace(KEY, epoch=99), verified=True)

    def test_wrong_receipt_digest(self):
        self.issued()
        self.rejected("receipt", key=replace(KEY, content=99), verified=True)
        self.apply("uncertain")
        self.rejected("issue", **EVIDENCE)

    def test_wrong_receipt_kind(self):
        self.issued()
        self.rejected("receipt", key=replace(KEY, action=99), verified=True)

    def test_unverified_receipt(self):
        self.issued()
        self.rejected("receipt", key=KEY, verified=False)

    def test_known_cancel(self):
        self.claimed()
        self.apply("cancelBeforeEffect")
        self.apply("restart")
        self.assertEqual(self.store.state().phase, "cancelled")
        self.rejected("claim")

    def test_recover_ready(self):
        self.apply("restart")
        self.rejected("claim")
        self.rejected("reconcile", **EVIDENCE)

    def test_acknowledge(self):
        self.issued()
        self.apply("uncertain")
        self.apply("acknowledge")
        self.rejected("claim")

    def test_heartbeat(self):
        before = self.store.state()
        self.assertEqual(self.apply("heartbeat"), before)

    def test_checkpoint(self):
        self.delivered()
        self.rejected("checkpoint", version=7, **EVIDENCE)
        self.rejected("checkpoint", version=9, **EVIDENCE)
        self.rejected("checkpoint", key=KEY, version=8, verified=False)
        self.apply("checkpoint", version=8, **EVIDENCE)
        self.apply("restart")
        self.assertEqual(self.store.state().version, 8)
        self.rejected("checkpoint", version=9, **EVIDENCE)
        self.rejected("issue", **EVIDENCE)

    def test_reconcile(self):
        self.issued()
        self.apply("restart")
        self.rejected("reconcile", key=replace(KEY, epoch=99), verified=True)
        self.apply("reconcile", **EVIDENCE)
        self.apply("checkpoint", version=8, **EVIDENCE)
        self.assertEqual(self.store.state().issues, 1)

    def cut(self, phase, code, effect):
        folder = self.root / phase
        folder.mkdir()
        p = subprocess.run(
            [sys.executable, "-c",
             "import sys; from pathlib import Path; "
             "from test_reference import crash_child; crash_child(Path(sys.argv[1]), sys.argv[2])",
             str(folder), phase],
            cwd=ROOT, env={**os.environ, "PYTHONPATH": str(ROOT / "tests")},
            timeout=10, capture_output=True,
        )
        self.assertEqual(p.returncode, code, p.stderr)
        reopened = Store(folder / "state.sqlite")
        try:
            self.assertEqual(reopened.state().phase, phase)
            self.assertEqual((folder / "synthetic-effect").exists(), effect)
            recovered = reopened.apply("restart")
            self.assertEqual(recovered.phase, "review")
            self.assertEqual(recovered.issues, int(effect))
            with self.assertRaises(Rejected):
                reopened.apply("issue", **EVIDENCE)
            if effect:
                reopened.apply("reconcile", **EVIDENCE)
                reopened.apply("checkpoint", version=8, **EVIDENCE)
                self.assertEqual((folder / "synthetic-effect").read_bytes(),
                                 b"one synthetic attempt\n")
            self.assertEqual(reopened.db.execute("PRAGMA integrity_check").fetchone()[0], "ok")
        finally:
            reopened.close()

    def test_cut_after_claim_commit(self):
        self.cut("claimed", 71, False)

    def test_cut_after_synthetic_effect(self):
        self.cut("issued", 72, True)


if __name__ == "__main__":
    unittest.main()
