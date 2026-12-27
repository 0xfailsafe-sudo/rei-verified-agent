# REI Verified Agent

A small, reproducible formal model of safe agent checkpoint and recovery
transitions, with a standalone Python/SQLite reference implementation.

Autonomous software agents may be interrupted after requesting an external
action, but before receiving or storing its result. Blindly retrying can repeat
an effect. Treating the missing result as success can corrupt a checkpoint.
This project models a conservative alternative: persist the state of a single
proposal, bind the action and receipt to an immutable identity, and put uncertain
operations into review rather than silently retrying.

The experiment originated in REI (Research & Engineering Intelligence), a
local agent architecture. This repository does not require that project,
a language model, private memory, hardware acceleration or network access
once its toolchain is installed.

## What is included

- `VerifiedAgent.lean`: a Lean 4 model, **22 named theorems**, 16 concrete
  examples and 15 executable fixtures.
- `verified_agent.py`: a deliberately small, independent SQLite state machine.
- `check.py`: validates Lean's theorem/axiom reports and compares the executable
  fixtures with the Python reference.
- `tests/test_reference.py`: ordinary state-transition checks plus two actual
  process exits with temporary databases and a synthetic external-effect marker.

## Run locally

Install [Lean 4](https://lean-lang.org/) using elan, and Python 3.10+.
The `lean-toolchain` file pins Lean 4.37.1; no mathlib or Python packages
are needed.

From the repository root:

```sh
lean --version
python -B -m unittest discover -s tests -v
python check.py
```

You can also inspect the proof and executable fixtures directly:

```sh
lean -DwarningAsError=true --run VerifiedAgent.lean
```

The Python tests and check write only their temporary synthetic databases and
fixture file. Lean reads the source. No private data is needed.

## Design

```text
ready -> claimed -> issued -> delivered -> checkpointed
            |          |          ^
            v          v          |
         cancelled   review ------+  (verified reconciliation only)
                       |
                       v
                  acknowledged
```

A restart maps uncompleted ready, claimed and issued proposals to review.
Heartbeat events do not change state. Every proposal has an immutable binding:
owner, proposal identifier, execution epoch, action and expected content.
The natural-number fields in Lean are abstract identifiers, not a cryptographic
implementation.

The verified properties include:

| Property | Interpretation in the model |
| --- | --- |
| At most one issuance | An accepted trace from an initial state contains at most one issue event. |
| Authority | Issuance requires a claimed phase, matching binding and trusted admission. |
| Evidence | Delivery and reconciliation require a matching binding and trusted verification. |
| Restart safety | Restart does not issue anything, and review cannot reissue. |
| Checkpoint integrity | Checkpoint advancement requires verified evidence and exactly the next version. |
| Monotonicity | The checkpoint version never decreases across accepted transitions. |
| Stable identity | The binding remains unchanged across accepted transitions. |

## Results and limitations

The original abstract specification was checked with Lean 4.37.1 on Windows:
22 named theorems, 16 examples, standard Lean axioms only. This distribution
keeps the specification's logic and renames its namespace to make it standalone;
run the provided checks to verify the released snapshot in your environment.

The Python reference has 15 synthetic tests, including two real process cuts:
after a durable claim and after a synthetic effect was written. These demonstrate
how conservative recovery can be exercised under controlled conditions. The
15 executable Lean fixtures are separately compared with corresponding
Python state-transition traces. The old project-specific integration tests are
not shipped.

Lean checks the abstract transition system, **not** Python, SQLite, the OS,
cryptography or a real external service. The model accepts admission, receipt
and artifact-verification booleans as trusted inputs, not model assertions.
A production implementation must independently authenticate and verify them.
The reference assumes a single initialized proposal and requires explicit
restart handling before dispatching recovered work. It does not execute external
tools, authorize principals, enforce sandboxing, prove exactly-once delivery,
or guarantee liveness. A crash may leave an effect unconfirmed; reviewing that
uncertainty rather than issuing again is intentional. Reconciliation must use
independent evidence of an already-issued operation.

## License

Apache License 2.0. See [LICENSE](LICENSE).
