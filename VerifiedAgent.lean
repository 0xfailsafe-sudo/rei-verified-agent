import Lean

/-!
REI Verified Agent — abstract single-proposal state machine.
The binding stands for a uniquely allocated proposal, its owner, execution
epoch, action and exact content digest. Gate/receipt/checkpoint Booleans are
trusted *inputs* from deterministic verifiers, not LLM assertions.
No theorem establishes OS atomicity, delivery exactly-once, or semantic truth.
-/
namespace VerifiedAgent

structure Binding where
  owner : Nat
  proposal : Nat
  epoch : Nat
  action : Nat
  content : Nat
  deriving DecidableEq, BEq, Repr

inductive Phase
  | ready | claimed | issued | review | delivered | cancelled | acknowledged | checkpointed
  deriving DecidableEq, BEq, Repr

structure State where
  key : Binding
  phase : Phase
  issues : Nat
  version : Nat
  deriving DecidableEq, BEq, Repr

inductive Event
  | claim
  | issue (key : Binding) (admitted : Bool)
  | receipt (key : Binding) (verified : Bool)
  | uncertain
  | cancelBeforeEffect
  | restart
  | acknowledge
  -- Proposed extension: authenticated reconciliation, never resubmission.
  | reconcile (key : Binding) (verified : Bool)
  | checkpoint (key : Binding) (nextVersion : Nat) (artifactVerified : Bool)
  | heartbeat
  deriving DecidableEq, BEq, Repr

def initial (key : Binding) (version : Nat) : State :=
  ⟨key, .ready, 0, version⟩

def recoverPhase : Phase → Phase
  | .ready | .claimed | .issued => .review
  | p => p

def step (s : State) (e : Event) : Option State :=
  match e with
  | .claim =>
    if s.phase = .ready then some {s with phase := .claimed} else none
  | .issue key admitted =>
    if s.phase = .claimed ∧ key = s.key ∧ admitted = true then
      some {s with phase := .issued, issues := s.issues + 1}
    else none
  | .receipt key verified =>
    if s.phase = .issued ∧ key = s.key ∧ verified = true then
      some {s with phase := .delivered}
    else none
  | .uncertain =>
    if s.phase = .issued then some {s with phase := .review} else none
  | .cancelBeforeEffect =>
    if s.phase = .claimed then some {s with phase := .cancelled} else none
  | .restart => some {s with phase := recoverPhase s.phase}
  | .acknowledge =>
    if s.phase = .review then some {s with phase := .acknowledged} else none
  | .reconcile key verified =>
    if s.phase = .review ∧ s.issues = 1 ∧ key = s.key ∧ verified = true then
      some {s with phase := .delivered}
    else none
  | .checkpoint key v verified =>
    if s.phase = .delivered ∧ key = s.key ∧ verified = true ∧ v = s.version + 1 then
      some {s with phase := .checkpointed, version := v}
    else none
  | .heartbeat => some s

def Valid (s : State) : Prop :=
  s.issues ≤ 1 ∧
  ((s.phase = .ready ∨ s.phase = .claimed) → s.issues = 0) ∧
  ((s.phase = .issued ∨ s.phase = .delivered ∨ s.phase = .checkpointed) → s.issues = 1)

theorem initial_valid (k : Binding) (v : Nat) : Valid (initial k v) := by
  simp [Valid, initial]

theorem recover_not_dispatchable (p : Phase) :
    recoverPhase p ≠ .ready ∧ recoverPhase p ≠ .claimed := by
  cases p <;> decide

theorem step_valid (s t : State) (e : Event) (hs : Valid s)
    (h : step s e = some t) : Valid t := by
  rcases hs with ⟨hb, hp, hi⟩
  cases e <;> simp only [step] at h
  all_goals try split at h
  all_goals simp_all [Valid]
  all_goals try subst t
  all_goals simp_all
  all_goals try (cases hp' : s.phase <;> simp_all [recoverPhase])
  all_goals omega

inductive Trace : State → List Event → State → Prop
  | nil (s : State) : Trace s [] s
  | cons {s m t : State} {e : Event} {es : List Event} :
      step s e = some m → Trace m es t → Trace s (e::es) t

theorem trace_valid {s t : State} {es : List Event}
    (h : Trace s es t) (hs : Valid s) : Valid t := by
  induction h with
  | nil => exact hs
  | cons hstep _ ih => exact ih (step_valid _ _ _ hs hstep)

theorem no_duplicate_issuance {k : Binding} {v : Nat} {t : State} {es : List Event}
    (h : Trace (initial k v) es t) : t.issues ≤ 1 :=
  (trace_valid h (initial_valid k v)).1

def issueWeight : Event → Nat
  | .issue _ _ => 1
  | _ => 0

def countIssues : List Event → Nat
  | [] => 0
  | e :: es => issueWeight e + countIssues es

theorem step_issue_count (s t : State) (e : Event) (h : step s e = some t) :
    t.issues = s.issues + issueWeight e := by
  cases e <;> simp only [step] at h
  all_goals try split at h
  all_goals simp_all
  all_goals try subst t
  all_goals simp [issueWeight]

theorem trace_issue_count {s t : State} {es : List Event} (h : Trace s es t) :
    t.issues = s.issues + countIssues es := by
  induction h with
  | nil => simp [countIssues]
  | cons hstep _ ih =>
    rw [ih, step_issue_count _ _ _ hstep]
    simp [countIssues, Nat.add_assoc]

theorem no_duplicate_event {k : Binding} {v : Nat} {t : State} {es : List Event}
    (h : Trace (initial k v) es t) : countIssues es ≤ 1 := by
  have hc := trace_issue_count h
  have hb := no_duplicate_issuance h
  simp [initial] at hc
  omega

theorem step_key (s t : State) (e : Event) (h : step s e = some t) :
    t.key = s.key := by
  cases e <;> simp only [step] at h
  all_goals try split at h
  all_goals simp_all
  all_goals subst t
  all_goals rfl

theorem trace_key {s t : State} {es : List Event} (h : Trace s es t) :
    t.key = s.key := by
  induction h with
  | nil => rfl
  | cons hstep _ ih => exact ih.trans (step_key _ _ _ hstep)

theorem issue_requires_authority (s t : State) (k : Binding) (a : Bool)
    (h : step s (.issue k a) = some t) :
    s.phase = .claimed ∧ k = s.key ∧ a = true ∧
    t.issues = s.issues + 1 := by
  simp only [step] at h
  split at h <;> simp_all
  subst t
  simp_all

theorem receipt_requires_evidence (s t : State) (k : Binding) (v : Bool)
    (h : step s (.receipt k v) = some t) :
    s.phase = .issued ∧ k = s.key ∧ v = true ∧ t.phase = .delivered := by
  simp only [step] at h
  split at h <;> simp_all
  subst t
  simp_all

theorem reconciliation_requires_evidence (s t : State) (k : Binding) (v : Bool)
    (h : step s (.reconcile k v) = some t) :
    s.phase = .review ∧ s.issues = 1 ∧ k = s.key ∧ v = true ∧
    t.phase = .delivered ∧ t.issues = s.issues := by
  simp only [step] at h
  split at h <;> simp_all
  subst t
  simp_all

theorem checkpoint_requires_evidence (s t : State) (k : Binding) (v : Nat) (ok : Bool)
    (h : step s (.checkpoint k v ok) = some t) :
    s.phase = .delivered ∧ k = s.key ∧ ok = true ∧
    v = s.version + 1 ∧ t.phase = .checkpointed ∧ t.version = v := by
  simp only [step] at h
  split at h <;> simp_all
  subst t
  simp_all

theorem checkpoint_version_monotone (s t : State) (e : Event)
    (h : step s e = some t) : s.version ≤ t.version := by
  cases e <;> simp only [step] at h
  all_goals try split at h
  all_goals simp_all
  all_goals try subst t
  all_goals simp_all
  all_goals omega

theorem trace_version_monotone {s t : State} {es : List Event} (h : Trace s es t) :
    s.version ≤ t.version := by
  induction h with
  | nil => exact Nat.le_refl _
  | cons hstep _ ih => exact Nat.le_trans (checkpoint_version_monotone _ _ _ hstep) ih

theorem restart_never_dispatches (s t : State) (h : step s .restart = some t) :
    t.issues = s.issues ∧ t.phase ≠ .ready ∧ t.phase ≠ .claimed := by
  simp only [step, Option.some.injEq] at h
  subst t
  exact ⟨rfl, recover_not_dispatchable s.phase⟩

theorem heartbeat_inert (s : State) : step s .heartbeat = some s := rfl

theorem review_cannot_reissue (s : State) (h : s.phase = .review) (k : Binding) (a : Bool) :
    step s (.issue k a) = none ∧ step s .claim = none := by
  simp [step, h]

theorem checkpoint_cannot_reissue (s : State) (h : s.phase = .checkpointed) (k : Binding) (a : Bool) :
    step s (.issue k a) = none ∧ step s .claim = none := by
  simp [step, h]

-- Counterexample-oriented concrete fixtures. Concrete kernel-checked examples.
def keyA : Binding := ⟨1, 2, 3, 4, 5⟩
def wrongEpoch : Binding := ⟨1, 2, 99, 4, 5⟩
def wrongOwner : Binding := ⟨99, 2, 3, 4, 5⟩
def wrongContent : Binding := ⟨1, 2, 3, 4, 99⟩
def ready : State := initial keyA 7
def run (s : State) : List Event → Option State
  | [] => some s
  | e :: es => (step s e).bind (fun m => run m es)

theorem run_sound {s t : State} {es : List Event} (h : run s es = some t) :
    Trace s es t := by
  induction es generalizing s with
  | nil =>
    simp [run] at h
    subst t
    exact .nil _
  | cons e es ih =>
    cases he : step s e with
    | none => simp [run, he] at h
    | some m =>
      have hm : run m es = some t := by simpa [run, he] using h
      exact .cons he (ih hm)

theorem run_no_duplicate_event {k : Binding} {v : Nat} {t : State} {es : List Event}
    (h : run (initial k v) es = some t) : countIssues es ≤ 1 :=
  no_duplicate_event (run_sound h)

example : run ready [.claim, .issue keyA true, .receipt keyA true, .checkpoint keyA 8 true] =
    some ⟨keyA, .checkpointed, 1, 8⟩ := by decide
example : run ready [.claim, .issue wrongEpoch true] = none := by decide
example : run ready [.claim, .issue wrongOwner true] = none := by decide
example : run ready [.claim, .issue keyA false] = none := by decide
example : run ready [.claim, .issue keyA true, .receipt wrongContent true] = none := by decide
example : run ready [.claim, .issue keyA true, .receipt keyA false] = none := by decide
example : run ready [.restart, .claim] = none := by decide
example : run ready [.claim, .restart, .issue keyA true] = none := by decide
example : run ready [.claim, .issue keyA true, .restart, .claim] = none := by decide
example : run ready [.claim, .issue keyA true, .restart, .reconcile keyA true,
    .checkpoint keyA 8 true, .heartbeat, .restart] =
    some ⟨keyA, .checkpointed, 1, 8⟩ := by decide
example : run ready [.restart, .reconcile keyA true] = none := by decide
example : run ready [.claim, .issue keyA true, .uncertain, .acknowledge, .claim] = none := by decide
example : run ready [.claim, .cancelBeforeEffect, .restart, .claim] = none := by decide
example : run ready [.claim, .issue keyA true, .receipt keyA true, .checkpoint keyA 7 true] = none := by decide
example : run ready [.claim, .issue keyA true, .receipt keyA true, .checkpoint keyA 8 false] = none := by decide
example : run ready [.claim, .issue keyA true, .receipt keyA true, .checkpoint keyA 8 true,
    .checkpoint keyA 9 true] = none := by decide

#print axioms initial_valid
#print axioms recover_not_dispatchable
#print axioms step_valid
#print axioms trace_valid
#print axioms no_duplicate_issuance
#print axioms step_issue_count
#print axioms trace_issue_count
#print axioms no_duplicate_event
#print axioms run_sound
#print axioms run_no_duplicate_event
#print axioms step_key
#print axioms checkpoint_version_monotone
#print axioms trace_key
#print axioms trace_version_monotone
#print axioms issue_requires_authority
#print axioms receipt_requires_evidence
#print axioms reconciliation_requires_evidence
#print axioms checkpoint_requires_evidence
#print axioms restart_never_dispatches
#print axioms heartbeat_inert
#print axioms review_cannot_reissue
#print axioms checkpoint_cannot_reissue
def phaseName : Phase → String
  | .ready => "ready"
  | .claimed => "claimed"
  | .issued => "issued"
  | .review => "review"
  | .delivered => "delivered"
  | .cancelled => "cancelled"
  | .acknowledged => "acknowledged"
  | .checkpointed => "checkpointed"

def fixture (name : String) (events : List Event) : IO Unit :=
  match run ready events with
  | none => IO.println s!"MODEL|{name}|rejected|0|0"
  | some s => IO.println s!"MODEL|{name}|{phaseName s.phase}|{s.issues}|{s.version}"

def reportFixtures : IO Unit := do
  fixture "success" [.claim, .issue keyA true, .receipt keyA true]
  fixture "denied" [.claim, .cancelBeforeEffect]
  fixture "wrong_owner" []
  fixture "bad_receipt_digest" [.claim, .issue keyA true, .uncertain]
  fixture "bad_receipt_kind" [.claim, .issue keyA true, .uncertain]
  fixture "callback_error" [.claim, .issue keyA true, .uncertain]
  fixture "known_cancel" [.claim, .cancelBeforeEffect]
  fixture "restart_ready" [.restart]
  fixture "restart_claim" [.claim, .restart]
  fixture "restart_issued" [.claim, .issue keyA true, .restart]
  fixture "acknowledge_review" [.claim, .issue keyA true, .uncertain, .acknowledge]
  fixture "heartbeat_ready" [.heartbeat]
  fixture "reconcile_checkpoint_extension" [.claim, .issue keyA true, .restart,
    .reconcile keyA true, .checkpoint keyA 8 true, .restart]
  fixture "stale_epoch_extension" [.claim, .issue wrongEpoch true]
  fixture "unverified_checkpoint_extension" [.claim, .issue keyA true,
    .receipt keyA true, .checkpoint keyA 8 false]

end VerifiedAgent

def main : IO Unit := VerifiedAgent.reportFixtures
