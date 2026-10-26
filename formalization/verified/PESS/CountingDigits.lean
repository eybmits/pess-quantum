module
public import PESS.CountingAutomaton
public import Mathlib.Data.ZMod.Basic
public import Mathlib.Logic.Equiv.Fin.Basic
public import Mathlib.Tactic

@[expose] public section

/-!
# Concrete digit-bound residue automaton

Bits are read most significant first. The bound word encodes `d-1`.
The Boolean state says whether the prefix is already smaller. The second
state is the residue still required. Encoding into `Fin (2*p)` is explicit
and executable, so these transitions instantiate the array-backed count and
unrank compiler in `CountingAutomaton`.
-/

namespace PESS.CountingDigits

/-- Most-significant-bit-first binary value. -/
def value : List Bool → ℕ
  | [] => 0
  | b :: bs => (if b then 2 ^ bs.length else 0) + value bs

theorem value_lt (bs : List Bool) : value bs < 2 ^ bs.length := by
  induction bs with
  | nil => simp [value]
  | cons b bs ih =>
    cases b <;> simp [value, pow_succ] <;> omega

/-- Update the prefix-bound comparison. `true` means already smaller. -/
def compareStep (bound smaller bit : Bool) : Option Bool :=
  if smaller || !bit || bound then some (smaller || (!bit && bound)) else none

def compareRun : List Bool → Bool → List Bool → Option Bool
  | [], smaller, [] => some smaller
  | [], _, _ :: _ => none
  | _ :: _, _, [] => none
  | bound :: bounds, smaller, bit :: bits =>
      (compareStep bound smaller bit).bind fun next => compareRun bounds next bits

theorem compareRun_length {bounds bits : List Bool} {smaller result : Bool}
    (h : compareRun bounds smaller bits = some result) : bits.length = bounds.length := by
  induction bounds generalizing smaller result bits with
  | nil => cases bits <;> simp_all [compareRun]
  | cons b bs ih =>
    cases bits with
    | nil => simp [compareRun] at h
    | cons x xs =>
      simp only [compareRun] at h
      cases hs : compareStep b smaller x with
      | none => simp [hs] at h
      | some next =>
        simp only [hs, Option.bind_some] at h
        simpa using ih h

theorem compareRun_true (bounds bits : List Bool) (hlen : bits.length = bounds.length) :
    compareRun bounds true bits = some true := by
  induction bounds generalizing bits with
  | nil => cases bits <;> simp_all [compareRun]
  | cons b bs ih =>
    cases bits with
    | nil => simp at hlen
    | cons x xs =>
      simp only [List.length_cons, Nat.add_right_cancel_iff] at hlen
      cases x <;> cases b <;> simpa [compareRun, compareStep] using ih xs hlen

/-- Exact numeric meaning of the comparison automaton on equal-length words. -/
theorem compareRun_numeric (bounds bits : List Bool)
    (hlen : bits.length = bounds.length) (smaller : Bool) :
    compareRun bounds smaller bits =
      if smaller || decide (value bits ≤ value bounds) then
        some (smaller || decide (value bits < value bounds)) else none := by
  induction bounds generalizing bits smaller with
  | nil =>
    cases bits <;> cases smaller <;> simp_all [value, compareRun]
  | cons b bs ih =>
    cases bits with
    | nil => simp at hlen
    | cons x xs =>
      have hlen' : xs.length = bs.length := by simpa using hlen
      have hb := value_lt bs
      have hx := value_lt xs
      rw [hlen'] at hx
      cases smaller
      · cases x <;> cases b <;>
          simp [compareRun, compareStep, ih xs hlen', value, hlen'] <;> omega
      · rw [compareRun_true _ _ hlen]
        simp

variable {p : ℕ} [NeZero p]

abbrev State (p : ℕ) := Bool × ZMod p

/-- Explicit finite-state encoding; neither classical choice nor enumeration is used. -/
def stateEquiv (p : ℕ) [NeZero p] : State p ≃ Fin (2 * p) :=
  (Equiv.prodCongr finTwoEquiv.symm (ZMod.finEquiv p).symm.toEquiv).trans finProdFinEquiv

/-- A bound bit together with the signed/key increment represented modulo `p`. -/
abbrev Place (p : ℕ) := Bool × ZMod p

def stepState (a : Place p) (s : State p) (bit : Bool) : Option (State p) :=
  (compareStep a.1 s.1 bit).map fun smaller =>
    (smaller, s.2 - if bit then a.2 else 0)

def runState : List (Place p) → State p → List Bool → Option (State p)
  | [], s, [] => some s
  | [], _, _ :: _ => none
  | _ :: _, _, [] => none
  | a :: as, s, bit :: bits =>
      (stepState a s bit).bind fun next => runState as next bits

def key : List (Place p) → List Bool → ZMod p
  | [], _ => 0
  | _ :: _, [] => 0
  | a :: as, bit :: bits => (if bit then a.2 else 0) + key as bits

def step (a : Place p) : CountingAutomaton.Step (2 * p) :=
  fun s bit => (stepState a ((stateEquiv p).symm s) bit).map (stateEquiv p)

def terminal (s : Fin (2 * p)) : Bool := decide (((stateEquiv p).symm s).2 = 0)

omit [NeZero p] in
/-- The comparison and residue parts separate exactly, including rejected inputs. -/
theorem runState_exact (as : List (Place p)) (bits : List Bool) (s : State p) :
    runState as s bits =
      (compareRun (as.map Prod.fst) s.1 bits).map fun smaller =>
        (smaller, s.2 - key as bits) := by
  induction as generalizing bits s with
  | nil => cases bits <;> simp [runState, compareRun, key]
  | cons a as ih =>
    cases bits with
    | nil => simp [runState, compareRun]
    | cons b bs =>
      simp only [runState, stepState, List.map_cons, compareRun, key]
      cases hc : compareStep a.1 s.1 b with
      | none => simp
      | some smaller =>
        simp only [Option.map_some, Option.bind_some]
        rw [ih]
        cases hr : compareRun (as.map Prod.fst) smaller bs <;>
          simp [sub_sub]

/-- Encoded finite states execute the same concrete automaton. -/
theorem accepts_encoding (as : List (Place p)) (bits : List Bool) (s : State p) :
    CountingAutomaton.accepts terminal (as.map step) (stateEquiv p s) bits =
      match runState as s bits with
      | none => false
      | some result => decide (result.2 = 0) := by
  induction as generalizing bits s with
  | nil => cases bits <;> simp [CountingAutomaton.accepts, terminal, runState]
  | cons a as ih =>
    cases bits with
    | nil => simp [CountingAutomaton.accepts, runState]
    | cons b bs =>
      simp only [List.map_cons, CountingAutomaton.accepts, step, Equiv.symm_apply_apply,
        runState]
      cases h : stepState a s b <;> simp [ih]

/-- Concrete counting/unranking acceptance equals numeric digit validity and target residue. -/
theorem accepts_digit_iff (as : List (Place p)) (bits : List Bool) (r : ZMod p) :
    CountingAutomaton.accepts terminal (as.map step) (stateEquiv p (false, r)) bits = true ↔
      bits.length = as.length ∧ value bits ≤ value (as.map Prod.fst) ∧ key as bits = r := by
  rw [accepts_encoding, runState_exact]
  by_cases hlen : bits.length = as.length
  · rw [compareRun_numeric _ _ (by simpa using hlen)]
    simp only [Bool.false_or, Option.map_ite]
    by_cases hv : value bits ≤ value (as.map Prod.fst)
    · simp [hv, hlen, sub_eq_zero]
      exact eq_comm
    · simp [hv]
  · have hn : compareRun (as.map Prod.fst) false bits = none := by
      cases h : compareRun (as.map Prod.fst) false bits with
      | none => rfl
      | some result => exact (hlen (by simpa using compareRun_length h)).elim
    simp [hn, hlen]

/-- The actual fixed-row decoder bijects accepted ranks with bounded digit words in one residue. -/
theorem digit_unrank_bijection (as : List (Place p)) (bits : List Bool) (r : ZMod p) :
    (bits.length = as.length ∧ value bits ≤ value (as.map Prod.fst) ∧ key as bits = r) ↔
      ∃! z : ℕ,
        z < CountingAutomaton.count terminal (as.map step) (stateEquiv p (false, r)) ∧
        CountingAutomaton.unrank terminal (as.map step) (stateEquiv p (false, r)) z = some bits := by
  rw [← accepts_digit_iff]
  exact CountingAutomaton.unrank_bijection terminal (as.map step) (stateEquiv p (false, r)) bits

/-- Consume a fixed-length prefix and continue with an arbitrary terminal program. -/
theorem accepts_prefix (accept : Fin (2 * p) → Bool) (as : List (Place p))
    (bits : List Bool) (s : State p) (rest : List (CountingAutomaton.Step (2 * p)))
    (tail : List Bool) (hlen : bits.length = as.length) :
    CountingAutomaton.accepts accept (as.map step ++ rest) (stateEquiv p s) (bits ++ tail) =
      match runState as s bits with
      | none => false
      | some result => CountingAutomaton.accepts accept rest (stateEquiv p result) tail := by
  induction as generalizing bits s with
  | nil =>
    have : bits = [] := List.length_eq_zero_iff.mp hlen
    subst bits
    simp [runState]
  | cons a as ih =>
    cases bits with
    | nil => simp at hlen
    | cons b bs =>
      have hlen' : bs.length = as.length := by simpa using hlen
      simp only [List.map_cons, List.cons_append, CountingAutomaton.accepts, step,
        Equiv.symm_apply_apply, runState]
      cases hs : stepState a s b <;> simp [ih bs _ hlen']

/-- The first bit of every coordinate resets comparison to equality. -/
def resetStep (a : Place p) : CountingAutomaton.Step (2 * p) :=
  fun s b => (stepState a (false, ((stateEquiv p).symm s).2) b).map (stateEquiv p)

def digitSteps : List (Place p) → List (CountingAutomaton.Step (2 * p))
  | [] => []
  | a :: as => resetStep a :: as.map step

theorem accepts_reset_prefix (accept : Fin (2 * p) → Bool) (a : Place p)
    (as : List (Place p)) (bits : List Bool) (s : State p)
    (rest : List (CountingAutomaton.Step (2 * p))) (tail : List Bool)
    (hlen : bits.length = (a :: as).length) :
    CountingAutomaton.accepts accept (digitSteps (a :: as) ++ rest)
      (stateEquiv p s) (bits ++ tail) =
      match runState (a :: as) (false, s.2) bits with
      | none => false
      | some result => CountingAutomaton.accepts accept rest (stateEquiv p result) tail := by
  cases bits with
  | nil => simp at hlen
  | cons b bs =>
    have hlen' : bs.length = as.length := by simpa using hlen
    simp only [digitSteps, List.cons_append, CountingAutomaton.accepts, resetStep,
      Equiv.symm_apply_apply, runState]
    cases hs : stepState a (false, s.2) b <;>
      simp [accepts_prefix accept as bs _ rest tail hlen']

def boxSteps (digits : List (List (Place p))) : List (CountingAutomaton.Step (2 * p)) :=
  digits.flatMap digitSteps

def boxKey (digits : List (List (Place p))) (bits : List (List Bool)) : ZMod p :=
  (List.zipWith key digits bits).sum

/-- Exact numeric meaning of all digit-bound state resets and residue updates. -/
theorem accepts_box_iff (digits : List (List (Place p))) (bits : List (List Bool))
    (hlen : List.Forall₂ (fun d b => b.length = d.length) digits bits) (s : State p) :
    CountingAutomaton.accepts terminal (boxSteps digits) (stateEquiv p s) bits.flatten = true ↔
      List.Forall₂ (fun d b => value b ≤ value (d.map Prod.fst)) digits bits ∧
      boxKey digits bits = s.2 := by
  induction hlen generalizing s with
  | nil => simp [boxSteps, boxKey, CountingAutomaton.accepts, terminal, eq_comm]
  | @cons d b ds bs hlen htail ih =>
    cases d with
    | nil =>
      have hb : b = [] := List.length_eq_zero_iff.mp hlen
      subst b
      simpa [boxSteps, digitSteps, boxKey, key, value] using ih s
    | cons a as =>
      change CountingAutomaton.accepts terminal
        (digitSteps (a :: as) ++ boxSteps ds) (stateEquiv p s) (b ++ bs.flatten) = true ↔ _
      rw [accepts_reset_prefix terminal a as b s (boxSteps ds) bs.flatten hlen,
        runState_exact, compareRun_numeric _ _ (by simpa using hlen)]
      simp only [Bool.false_or, Option.map_ite]
      by_cases hv : value b ≤ value ((a :: as).map Prod.fst)
      · simp only [hv, decide_true, ite_true]
        rw [ih]
        simp only [List.forall₂_cons, hv, true_and, boxKey, List.zipWith_cons_cons, List.sum_cons]
        constructor
        · rintro ⟨hb, hk⟩
          refine ⟨hb, ?_⟩
          change key (a :: as) b + boxKey ds bs = s.2
          change boxKey ds bs = s.2 - key (a :: as) b at hk
          rw [hk]
          ring
        · rintro ⟨hb, hk⟩
          refine ⟨hb, ?_⟩
          change key (a :: as) b + boxKey ds bs = s.2 at hk
          change boxKey ds bs = s.2 - key (a :: as) b
          linear_combination hk
      · have hv' : ¬value b ≤ value (a.1 :: as.map Prod.fst) := hv
        simp [hv']

/-- Actual fixed-table unranking for a complete bounded-digit residue bin. -/
theorem box_unrank_bijection (digits : List (List (Place p))) (bits : List (List Bool))
    (hlen : List.Forall₂ (fun d b => b.length = d.length) digits bits) (r : ZMod p) :
    (List.Forall₂ (fun d b => value b ≤ value (d.map Prod.fst)) digits bits ∧
      boxKey digits bits = r) ↔
      ∃! z : ℕ,
        z < CountingAutomaton.count terminal (boxSteps digits) (stateEquiv p (false, r)) ∧
        CountingAutomaton.unrank terminal (boxSteps digits) (stateEquiv p (false, r)) z =
          some bits.flatten := by
  rw [← accepts_box_iff digits bits hlen (false, r)]
  exact CountingAutomaton.unrank_bijection terminal (boxSteps digits)
    (stateEquiv p (false, r)) bits.flatten

end PESS.CountingDigits
