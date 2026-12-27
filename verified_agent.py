"""Small SQLite reference implementation of the abstract single-proposal model.

The admitted/verified booleans stand for external deterministic verification.
This module is a demonstration, not an authority or production execution engine.
"""
from __future__ import annotations

import sqlite3
from dataclasses import dataclass
from contextlib import contextmanager
from pathlib import Path


@dataclass(frozen=True)
class Binding:
    owner: int
    proposal: int
    epoch: int
    action: int
    content: int


@dataclass(frozen=True)
class State:
    key: Binding
    phase: str
    issues: int
    version: int


class Rejected(Exception):
    """Invalid event: no state transition."""


class Store:
    """One proposal per database. Opening does not implicitly recover it."""

    def __init__(self, path: Path, key: Binding | None = None, version: int = 0):
        self.db = sqlite3.connect(path, isolation_level=None, timeout=5.0)
        self.db.execute("PRAGMA journal_mode=WAL")
        self.db.execute("PRAGMA synchronous=FULL")
        self.db.execute("""CREATE TABLE IF NOT EXISTS state (
            singleton INTEGER PRIMARY KEY CHECK(singleton=1),
            owner INTEGER NOT NULL, proposal INTEGER NOT NULL,
            epoch INTEGER NOT NULL, action INTEGER NOT NULL,
            content INTEGER NOT NULL, phase TEXT NOT NULL,
            issues INTEGER NOT NULL CHECK(issues BETWEEN 0 AND 1),
            version INTEGER NOT NULL CHECK(version >= 0))""")
        if key is not None:
            self.db.execute(
                "INSERT INTO state VALUES(1,?,?,?,?,?,?,?,?)",
                (key.owner, key.proposal, key.epoch, key.action, key.content,
                 "ready", 0, version),
            )

    def close(self):
        self.db.close()

    def state(self) -> State:
        row = self.db.execute(
            "SELECT owner,proposal,epoch,action,content,phase,issues,version FROM state"
        ).fetchone()
        if row is None:
            raise RuntimeError("no initialized proposal")
        return State(Binding(*row[:5]), *row[5:])

    @contextmanager
    def transaction(self):
        self.db.execute("BEGIN IMMEDIATE")
        try:
            yield
        except BaseException:
            self.db.execute("ROLLBACK")
            raise
        else:
            self.db.execute("COMMIT")

    def apply(self, event: str, *, key: Binding | None = None,
              verified: bool = False, version: int | None = None) -> State:
        """Atomically accept one event or reject it without changing state."""
        with self.transaction():
            s = self.state()
            phase, issues, next_version = s.phase, s.issues, s.version
            matches = key == s.key and verified is True
            if event == "claim" and phase == "ready":
                phase = "claimed"
            elif event == "issue" and phase == "claimed" and matches:
                phase, issues = "issued", issues + 1
            elif event == "receipt" and phase == "issued" and matches:
                phase = "delivered"
            elif event == "uncertain" and phase == "issued":
                phase = "review"
            elif event == "cancelBeforeEffect" and phase == "claimed":
                phase = "cancelled"
            elif event == "restart":
                if phase in ("ready", "claimed", "issued"):
                    phase = "review"
            elif event == "acknowledge" and phase == "review":
                phase = "acknowledged"
            elif event == "reconcile" and phase == "review" and issues == 1 and matches:
                phase = "delivered"
            elif (event == "checkpoint" and phase == "delivered" and matches
                  and type(version) is int and version == s.version + 1):
                phase, next_version = "checkpointed", version
            elif event == "heartbeat":
                pass
            else:
                raise Rejected(event)
            self.db.execute("UPDATE state SET phase=?,issues=?,version=? WHERE singleton=1",
                            (phase, issues, next_version))
            return State(s.key, phase, issues, next_version)
