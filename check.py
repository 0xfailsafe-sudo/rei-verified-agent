"""Audit Lean kernel output, and compare its executable fixtures to SQLite."""
from __future__ import annotations

import re
import subprocess
import sys
import tempfile
from dataclasses import replace
from pathlib import Path

from verified_agent import Binding, Rejected, Store

ROOT = Path(__file__).resolve().parent
STANDARD_AXIOMS = {"propext", "Classical.choice", "Quot.sound"}
THEOREMS = set("""
initial_valid recover_not_dispatchable step_valid trace_valid
no_duplicate_issuance step_issue_count trace_issue_count no_duplicate_event
run_sound run_no_duplicate_event step_key checkpoint_version_monotone
trace_key trace_version_monotone issue_requires_authority
receipt_requires_evidence reconciliation_requires_evidence
checkpoint_requires_evidence restart_never_dispatches heartbeat_inert
review_cannot_reissue checkpoint_cannot_reissue
""".split())
KEY = Binding(1, 2, 3, 4, 5)
EVIDENCE = {"key": KEY, "verified": True}
CLAIM = ("claim", {})
ISSUE = ("issue", EVIDENCE)
RECEIPT = ("receipt", EVIDENCE)
UNCERTAIN = ("uncertain", {})
RESTART = ("restart", {})
CANCEL = ("cancelBeforeEffect", {})
RECONCILE = ("reconcile", EVIDENCE)
FIXTURES = {
    "success": [CLAIM, ISSUE, RECEIPT],
    "denied": [CLAIM, CANCEL],
    "wrong_owner": [],
    "bad_receipt_digest": [CLAIM, ISSUE, UNCERTAIN],
    "bad_receipt_kind": [CLAIM, ISSUE, UNCERTAIN],
    "callback_error": [CLAIM, ISSUE, UNCERTAIN],
    "known_cancel": [CLAIM, CANCEL],
    "restart_ready": [RESTART],
    "restart_claim": [CLAIM, RESTART],
    "restart_issued": [CLAIM, ISSUE, RESTART],
    "acknowledge_review": [CLAIM, ISSUE, UNCERTAIN, ("acknowledge", {})],
    "heartbeat_ready": [("heartbeat", {})],
    "reconcile_checkpoint_extension": [
        CLAIM, ISSUE, RESTART, RECONCILE,
        ("checkpoint", {**EVIDENCE, "version": 8}), RESTART],
    "stale_epoch_extension": [
        CLAIM, ("issue", {"key": replace(KEY, epoch=99), "verified": True})],
    "unverified_checkpoint_extension": [
        CLAIM, ISSUE, RECEIPT,
        ("checkpoint", {"key": KEY, "verified": False, "version": 8})],
}


def require(condition, reason):
    if not condition:
        raise RuntimeError(reason)


def parse(output: str):
    proof, fixtures = {}, {}
    for line in output.splitlines():
        if line.startswith("'VerifiedAgent."):
            match = re.fullmatch(
                r"'VerifiedAgent\.([a-z_]+)' (?:depends on axioms: \[(.*?)\]|does not depend on any axioms)",
                line,
            )
            require(match is not None, f"invalid theorem report: {line}")
            name, axioms = match.groups()
            dependencies = set(axioms.split(", ")) if axioms else set()
            require(name in THEOREMS and name not in proof
                    and dependencies <= STANDARD_AXIOMS, f"unexpected theorem/axioms: {line}")
            proof[name] = dependencies
        elif line.startswith("MODEL|"):
            _, name, phase, issues, version = line.split("|")
            require(name in FIXTURES and name not in fixtures, f"unexpected fixture: {line}")
            fixtures[name] = (phase, int(issues), int(version))
        elif line.strip():
            raise RuntimeError(f"unexpected Lean output: {line}")
    require(set(proof) == THEOREMS, "missing theorem")
    require(set(fixtures) == set(FIXTURES), "missing fixture")
    return proof, fixtures


def synthetic_results():
    results = {}
    with tempfile.TemporaryDirectory() as tmp:
        for name, events in FIXTURES.items():
            store = Store(Path(tmp) / (name + ".sqlite"), KEY, 7)
            try:
                for event, params in events:
                    store.apply(event, **params)
                s = store.state()
                results[name] = (s.phase, s.issues, s.version)
            except Rejected:
                results[name] = ("rejected", 0, 0)
            finally:
                store.close()
    return results


def main():
    lean = sys.argv[1] if len(sys.argv) > 1 else "lean"
    command = [lean, "-DwarningAsError=true", "--run", "VerifiedAgent.lean"]
    result = subprocess.run(command, cwd=ROOT, capture_output=True,
                            encoding="utf-8", timeout=120)
    require(result.returncode == 0 and not result.stderr.strip(),
            f"Lean rejected model: {result.stdout}\n{result.stderr}")
    proof, fixtures = parse(result.stdout)
    require(fixtures == synthetic_results(), "model and reference fixtures disagree")
    print(f"LEAN_KERNEL_OK {len(proof)} | STANDARD_AXIOMS_ONLY")
    print(f"REFERENCE_FIXTURE_PARITY_OK {len(fixtures)}")


if __name__ == "__main__":
    main()
