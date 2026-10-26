module

public import PESS.ClassicalStructuralArithmetic

@[expose] public section

/-!
# Executed compact split selection

The split uses the counted completed-prefix scan, a division, a repeated
halving logarithm, and a repeated doubling power.  Its complete returned
record equals `CompactBoxSplit.choose`, including the chosen bit width.
-/

namespace PESS.ClassicalCompactChoice

open ClassicalCoordinates ClassicalStructuralArithmetic KernelStructure
open StabilityFourier StabilityProfile CompactBoxSplit

set_option maxHeartbeats 1500000

def logarithm (n : ℕ) : Run ℕ :=
  if h : 2 ≤ n then
    let rest := logarithm (n / 2)
    ⟨rest.value + 1, [.compare, .divide] ++ rest.trace ++ [.add, .write]⟩
  else ⟨0, [.compare, .write]⟩
termination_by n
decreasing_by exact Nat.div_lt_self (by omega) (by decide)

theorem logarithm_value (n : ℕ) : (logarithm n).value = n.log2 := by
  induction n using Nat.strong_induction_on with
  | h n ih =>
    rw [logarithm, Nat.log2_def]
    split_ifs with hn
    · dsimp only
      rw [ih (n / 2) (Nat.div_lt_self (by omega) (by decide))]
    · rfl

theorem logarithm_cost (n : ℕ) : (logarithm n).cost = 4 * n.log2 + 2 := by
  induction n using Nat.strong_induction_on with
  | h n ih =>
    rw [logarithm, Nat.log2_def]
    split_ifs with hn
    · have hi := ih (n / 2) (Nat.div_lt_self (by omega) (by decide))
      simp only [Run.cost, List.length_append, List.length_cons, List.length_nil] at *
      omega
    · rfl

def powerTwo : ℕ → Run ℕ
  | 0 => ⟨1, [.write]⟩
  | n + 1 =>
    let rest := powerTwo n
    ⟨2 * rest.value, rest.trace ++ [.read, .multiply, .write]⟩

theorem powerTwo_value (n : ℕ) : (powerTwo n).value = 2 ^ n := by
  induction n with
  | zero => rfl
  | succ n ih => simp only [powerTwo, ih, pow_succ]; omega

theorem powerTwo_cost (n : ℕ) : (powerTwo n).cost = 3 * n + 1 := by
  induction n with
  | zero => rfl
  | succ n ih =>
    simp only [powerTwo, Run.cost, List.length_append, List.length_cons, List.length_nil] at *
    omega

def chooseRun {m : ℕ} (d : Fin m → ℕ) (hd : ∀j, 1 ≤ d j) (S : ℕ)
    (hS : 1 ≤ S) (hSN : S < boxPopulation d) : Run (Choice d S) := by
  cases m with
  | zero =>
    have hN : boxPopulation d = 1 := by simp [boxPopulation]
    omega
  | succ n =>
    let found := firstCrossingRun d (S + 1)
    let i := found.value
    have hi : i = firstCrossing d (S + 1) hSN := firstCrossingRun_value d (S + 1) hSN
    let P := prefixProduct d i
    let bits := logarithm (S / P.value)
    let low := powerTwo bits.value
    have hP : P.value = place d i := prefix_value d i
    have hb : bits.value = (S / place d i).log2 := by simp only [bits, logarithm_value, hP]
    have hl : low.value = 2 ^ (S / place d i).log2 := by simp only [low, powerTwo_value, hb]
    have hpre := firstCrossing_before d (S + 1) hSN (by omega)
    have hreach := firstCrossing_reaches d (S + 1) hSN
    rw [← hi] at hpre hreach
    change S + 1 ≤ place d i * d i at hreach
    obtain ⟨hp, hdi, hleft, hlarge⟩ := CompactBudget.dyadic_cut_bounds S (place d i) (d i)
      (place_positive d hd i) (by omega) (by omega)
    refine ⟨⟨i, low.value, ?_, ?_, ?_, ?_, bits.value, ?_⟩,
      found.trace ++ P.trace ++ [.read, .divide] ++ bits.trace ++ low.trace ++
        [.write, .write, .write]⟩
    · rwa [hl]
    · rwa [hl]
    · rwa [hl]
    · rwa [hl]
    · exact powerTwo_value bits.value

theorem chooseRun_value {m : ℕ} (d : Fin m → ℕ) (hd : ∀j, 1 ≤ d j) (S : ℕ)
    (hS : 1 ≤ S) (hSN : S < boxPopulation d) :
    (chooseRun d hd S hS hSN).value = CompactBoxSplit.choose d hd S hS hSN := by
  cases m with
  | zero =>
    have hN : boxPopulation d = 1 := by simp [boxPopulation]
    omega
  | succ n =>
    simp only [chooseRun, CompactBoxSplit.choose, Nat.casesAuxOn, firstCrossingRun_value d (S + 1) hSN,
      prefix_value, logarithm_value, powerTwo_value]
    rfl

theorem chooseRun_cost {m : ℕ} (d : Fin m → ℕ) (hd : ∀j, 1 ≤ d j) (S : ℕ)
    (hS : 1 ≤ S) (hSN : S < boxPopulation d) :
    (chooseRun d hd S hS hSN).cost ≤ 40 * (m + 1) ^ 2 + 10 * (S.log2 + 1) := by
  cases m with
  | zero =>
    have hN : boxPopulation d = 1 := by simp [boxPopulation]
    omega
  | succ n =>
    let found := firstCrossingRun d (S + 1)
    let P := prefixProduct d found.value
    let bits := logarithm (S / P.value)
    have hf := firstCrossingRun_cost d (S + 1)
    have hp := prefix_cost d found.value
    have hi := found.value.isLt
    have hb := logarithm_cost (S / P.value)
    have hl := powerTwo_cost bits.value
    have hlog : (S / P.value).log2 ≤ S.log2 := by
      simpa only [Nat.log2_eq_log_two] using (Nat.log_mono_right (b := 2) (Nat.div_le_self S P.value))
    have hbits : bits.value = (S / P.value).log2 := logarithm_value _
    change found.cost ≤ _ at hf
    change P.cost = _ at hp
    change bits.cost = _ at hb
    have he : (chooseRun d hd S hS hSN).cost =
        found.cost + P.cost + 2 + bits.cost + (powerTwo bits.value).cost + 3 := by
      simp only [chooseRun, Nat.casesAuxOn, id, Run.cost, List.length_append, List.length_cons, List.length_nil,
        found, P, bits]
    rw [he]
    nlinarith

end PESS.ClassicalCompactChoice
