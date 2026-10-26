module

public import PESS.NativeNumericSource
public import PESS.QuantumNumericBoxSchedule

@[expose] public section

/-! # Propagating native source execution through every guessed scale

The same captured dictionary is retained across retries. All guesses are
positive, and every attempt uses the native arithmetic source's measured
law. The complete finite-control law equals the numerical law in the
original success proof.
-/

namespace PESS.NativeNumericSchedule

open scoped BigOperators
open DenseBin DenseAlgorithmLaw ProbabilisticControl CompactDictionary QuantumCompactSampler
open QuantumUniformSolver

variable {m q : ℕ} [NeZero q] (d : Fin m → ℕ) (a : Fin m → ZMod q)
variable {X L R : Type*} [Fintype X] [DecidableEq X]
  [Fintype R] [Nonempty R] [DecidableEq R]
variable (D : Split X L R (ZMod q)) (code : ZMod q → ℤ)

noncomputable def attempt (table : SortedDictionary.Prepared L) (B : ℕ) :
    Law (Option (X × X)) :=
  bindLaw (NativeNumericSource.residueLaw d a B) (fun o => match o with
    | none => pureLaw none
    | some r => capturedTargetLaw D code table r)

theorem attempt_correct (table : SortedDictionary.Prepared L) (B : ℕ) (hB : 0 < B) :
    attempt d a D code table B = QuantumNumericCompact.sampledAttemptLaw d a D code table B := by
  rw [attempt, NativeNumericSource.residueLaw_correct d a B hB]
  rfl

noncomputable def schedule (table : SortedDictionary.Prepared L) :
    List ℕ → Law (Option (X × X))
  | [] => failLaw
  | B :: bs => thenLaw (retryLaw (attempt d a D code table B) 1024) (schedule table bs)

theorem schedule_correct (table : SortedDictionary.Prepared L) (bs : List ℕ)
    (hbs : ∀B ∈ bs, 0 < B) :
    schedule d a D code table bs = QuantumNumericSchedule.sampledSchedule d a D code table bs := by
  induction bs with
  | nil => rfl
  | cons B bs ih =>
      have hB := hbs B (List.mem_cons_self ..)
      have ht : ∀C ∈ bs, 0 < C := fun C hC => hbs C (List.mem_cons_of_mem B hC)
      simp only [schedule, QuantumNumericSchedule.sampledSchedule,
        attempt_correct d a D code table B hB, ih ht]

theorem guesses_positive (Delta B : ℕ) (hB : B ∈ QuantumUniformSolver.guessSchedule Delta) : 0 < B := by
  rcases List.mem_map.mp hB with ⟨k, _, rfl⟩
  positivity

noncomputable def smallLaw (leftInputs : List L) (embed : L → X) (Delta : ℕ) :
    Law (Option (X × X)) :=
  let table := prepared D code leftInputs
  match table.collision with
  | none => schedule d a D code table (QuantumUniformSolver.guessSchedule Delta)
  | some lr => pureLaw (some (embed lr.1, embed lr.2))

theorem smallLaw_correct (leftInputs : List L) (embed : L → X) (Delta : ℕ) :
    smallLaw d a D code leftInputs embed Delta =
      QuantumNumericSchedule.smallLaw d a D code leftInputs embed Delta := by
  cases hc : (prepared D code leftInputs).collision with
  | none =>
      simp only [smallLaw, QuantumNumericSchedule.smallLaw, hc]
      exact schedule_correct d a D code _ _ (guesses_positive Delta)
  | some pair => simp only [smallLaw, QuantumNumericSchedule.smallLaw, hc]

end PESS.NativeNumericSchedule

namespace PESS.NativeNumericBoxSchedule

open CarryCore KernelDomain StabilityProfile CompactBoxSplit
open DenseBin DenseAlgorithmLaw
open ModularBoxSchedule (code)

variable {m q : ℕ} [NeZero q]

noncomputable def smallLaw (d : Fin m → ℕ) (a : Fin m → ZMod q)
    (hd : ∀ j, 1 ≤ d j) (S : ℕ) (hS : 1 ≤ S) (hSN : S < boxPopulation d)
    (Delta : ℕ) : Law (Option (DigitBox d × DigitBox d)) :=
  let c := choose d hd S hS hSN
  let : Nonempty (Right d c.index c.lowSize) := ⟨zeroRight d hd c.index c.lowSize⟩
  NativeNumericSchedule.smallLaw d a (split d a c.index c.lowSize c.positive)
    code (leftInputs d c.index c.lowSize)
    (includeLow d c.index c.lowSize hd c.withinDigit) Delta

theorem smallLaw_correct (d : Fin m → ℕ) (a : Fin m → ZMod q)
    (hd : ∀ j, 1 ≤ d j) (S : ℕ) (hS : 1 ≤ S) (hSN : S < boxPopulation d) (Delta : ℕ) :
    smallLaw d a hd S hS hSN Delta = QuantumNumericBoxSchedule.smallLaw d a hd S hS hSN Delta := by
  let c := choose d hd S hS hSN
  let : Nonempty (Right d c.index c.lowSize) := ⟨zeroRight d hd c.index c.lowSize⟩
  exact NativeNumericSchedule.smallLaw_correct d a (split d a c.index c.lowSize c.positive)
    code (leftInputs d c.index c.lowSize)
    (includeLow d c.index c.lowSize hd c.withinDigit) Delta

theorem smallLaw_success (d : Fin m → ℕ) (a : Fin m → ZMod q)
    (hd : ∀ j, 1 ≤ d j) (S : ℕ) (hS : 1 ≤ S) (hSN : S < boxPopulation d)
    (Delta : ℕ) (hq : q < boxPopulation d)
    (hF : ExcessProfile.excess (ExcessFourier.multiplicity
      (fun x : DigitBox d => value a x.val)) ≤ Delta) :
    (2 : ℝ) / 3 ≤ success (smallLaw d a hd S hS hSN Delta) := by
  rw [smallLaw_correct]
  exact QuantumNumericBoxSchedule.smallLaw_success d a hd S hS hSN Delta hq hF

end PESS.NativeNumericBoxSchedule
