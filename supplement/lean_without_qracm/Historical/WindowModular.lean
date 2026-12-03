import Historical.WindowDense
import Historical.WindowSmall

/-! Original modular PESS at the intermediate cube-root bound, with the
archived coherent lookup primitive. This implementation combines the
native numerical low-excess procedure and the native padded high-excess
procedure at the computed threshold. It uses no excess oracle. -/
namespace PESS.PaperWindowModular
open scoped BigOperators
open CarryCore CompactBoxSplit StabilityProfile KernelDomain DenseBin DenseAlgorithmLaw HybridExecution
open QuantumUniformSolver AlgorithmComposition PESSProof.Historical.ModularCost PaperTradeoff PaperModular
open PaperWindowDense (bin desc)
set_option maxRecDepth 4000
set_option maxHeartbeats 2000000

variable {m q : ℕ} [NeZero q]
def threshold (m S : ℕ) := ModularBoxSchedule.threshold (2^m) S
noncomputable def small (a : Fin m → ℤ) (S : ℕ) (hS : 1≤S) (hM : S<2^m) :=
  NativeSmallBoxExecution.small (bin m) (fun i => (a i : ZMod q)) (fun _ => by exact Nat.le_succ 1)
    S hS (by rw [show boxPopulation (bin m)=_ from BinaryResourceBounds.binary_population m]; exact hM)
    (threshold m S)

noncomputable def run (a : Fin m → ℤ) (S : ℕ) (hS : 1≤S) (hM : S<2^m) :=
  (small (q:=q) a S hS hM).followed (PaperWindowDense.run (q:=q) a S hS hM)

def valid (a : Fin m → ℤ) (xy : Mask m × Mask m) : Prop :=
  xy.1 ≠ xy.2 ∧ (weightedSum a xy.1.val : ZMod q) = (weightedSum a xy.2.val : ZMod q)

theorem correctness (a : Fin m → ℤ) (S : ℕ) (hS : 1≤S) (hM : S<2^m) (hq : q<2^m) :
    let E := run (q:=q) a S hS hM
    (∀xy, ¬valid (q:=q) a xy → E.output.weight (some xy)=0) ∧ (2:ℝ)/3 ≤ success E.output := by
  dsimp only
  let d := bin m
  let hd : ∀i,1≤d i := fun _ => by exact Nat.le_succ 1
  let w := fun i : Fin m => (a i:ZMod q)
  have hp : boxPopulation d = 2^m := BinaryResourceBounds.binary_population m
  have hc : Fintype.card (Mask m) = 2^m := (digitBox_card d).trans hp
  have hsm : S < boxPopulation d := hp ▸ hM
  have hsc : S < Fintype.card (Mask m) := hc ▸ hM
  let D := threshold m S
  have out : (small (q:=q) a S hS hM).output = QuantumNumericBoxSchedule.smallLaw d w hd S hS hsm D :=
    (NativeSmallBoxExecution.small_output d w hd S hS hsm D).trans
      (NativeCompactSchedule.smallLaw_correct d w hd S hS hsm D)
  rw [run,Execution.followed_output,out,PaperWindowDense.output]
  constructor
  · apply thenLaw_support
    · intro xy hb
      apply QuantumNumericBoxSchedule.smallLaw_support
      rintro ⟨hne,hkey⟩
      change value (fun i => (a i:ZMod q)) _ = value (fun i => (a i:ZMod q)) _ at hkey
      rw [ModularProductSolver.value_cast,ModularProductSolver.value_cast] at hkey
      exact hb ⟨hne,hkey⟩
    · exact ModularProductSolver.dense_support (desc a) S D hS hsc
  · let F := totalExcess (ModularProductSolver.modularKey (q:=q) (fun x : Mask m => weightedSum a x.val))
    by_cases low : F ≤ D
    · apply le_trans _ (success_then_first _ _)
      apply QuantumNumericBoxSchedule.smallLaw_success
      · rw [hp]; exact hq
      · exact (ModularProductSolver.small_excess (q:=q) (desc a)).le.trans low
    · apply le_trans _ (success_then_second _ _)
      apply ModularProductSolver.dense_success
      · exact ModularBoxSchedule.threshold_pos _ _ (by positivity) (by omega)
      · rw [hc]; exact (ceilDiv_le_iff_le_mul (by omega : 0<S)).mp le_rfl
      · change D ≤ F; omega

def polynomial (m : ℕ) := 5*m+1 + PaperWindowSmall.setup m + PaperWindowSmall.searchTime m +
  PaperWindowDense.setup m + PaperWindowDense.time m

def bits (m : ℕ) := max (bitCap m) (PaperWindowDense.bits m)
def records (m S : ℕ) := max (PaperWindowSmall.records m S) (PaperWindowDense.records m S) + 6

theorem resources (a : Fin m → ℤ) (S : ℕ) (hS : 1≤S) (hM : S<2^m) (hq : q≤2^m) :
    let E := run (q:=q) a S hS hM
    E.WorkBound ((PaperWindowSmall.setup m:ℝ)*S +
      (PaperWindowSmall.searchTime m:ℝ)*Real.sqrt ((2^m:ℕ)/(S:ℝ)) +
      ((PaperWindowDense.setup m:ℝ)+(PaperWindowDense.time m:ℝ)*((S:ℝ)+Real.sqrt ((2^m:ℕ)/(S:ℝ))))) ∧
    E.SpaceBound (bits m) (records m S) := by
  dsimp only
  let d := bin m
  let hd : ∀i,1≤d i := fun _ => by exact Nat.le_succ 1
  have hp : boxPopulation d = 2^m := BinaryResourceBounds.binary_population m
  have hsm : S < boxPopulation d := hp ▸ hM
  have hb := PaperWindowSmall.bounds d (fun i => (a i:ZMod q)) hd hp hq S hS hsm
  dsimp only at hb
  rw [hp] at hb
  have hdense := PaperWindowDense.bounds a hq S hS hM
  exact ⟨Execution.followed_workBound _ _ _ _ (by positivity) hb.1 hdense.1,
    Execution.followed_space _ _ _ _
      (Execution.space_mono _ hb.2 (le_max_left ..) (by unfold records; omega))
      (Execution.space_mono _ hdense.2 (le_max_right ..) (by unfold records; omega))⟩

def budget (m : ℕ) := 2^(m/3)
theorem budget_pos (m : ℕ) : 1 ≤ budget m := Nat.one_le_two_pow
theorem budget_lt {m : ℕ} (hm : 0<m) : budget m < 2^m :=
  Nat.pow_lt_pow_right (by decide) (by omega)
theorem budget_scale {m q : ℕ} (hclose : 2^m ≤ 2*q) :
    (budget m : ℝ) + Real.sqrt ((2^m:ℕ)/(budget m:ℝ)) ≤ 6*(q:ℝ)^(1/3:ℝ) := by
  let S := budget m
  have hp : 0 < S := budget_pos m
  have hT : S^3 = 2^(m/3*3) := by dsimp [S,budget]; rw [pow_mul]
  have hL : S^3 ≤ 2^m := by rw [hT]; exact Nat.pow_le_pow_right (by decide) (by omega)
  have hU : 2^m ≤ 4*S^3 := by
    calc _ ≤ 2^(m/3*3+2) := Nat.pow_le_pow_right (by decide) (by omega)
         _ = _ := by rw [pow_add,←hT]; ring
  have hs : 0<(S:ℝ) := by exact_mod_cast hp
  have hUr : ((2^m:ℕ):ℝ) ≤ 4*(S:ℝ)^3 := by exact_mod_cast hU
  have hr : Real.sqrt (((2^m:ℕ):ℝ)/S) ≤ 2*S := by
    apply (Real.sqrt_le_iff).mpr
    refine ⟨by positivity, (div_le_iff₀ hs).mpr ?_⟩
    nlinarith only [hUr]
  have hLc : (S:ℝ)^3 ≤ 2*(q:ℝ) := by exact_mod_cast hL.trans hclose
  have hroot : ((q:ℝ)^(1/3:ℝ))^3 = q := by
    rw [←Real.rpow_mul_natCast (by positivity),show (1/3:ℝ)*(3:ℕ)=1 by norm_num,Real.rpow_one]
  have hqr : 0 ≤ (q:ℝ)^(1/3:ℝ) := Real.rpow_nonneg (by positivity) _
  have hsr : (S:ℝ) ≤ 2*(q:ℝ)^(1/3:ℝ) := by
    apply le_of_pow_le_pow_left₀ (n:=3) (by decide) (by positivity)
    nlinarith only [hLc,hroot,(Nat.cast_nonneg q : (0:ℝ)≤q)]
  change (S:ℝ)+_ ≤ _
  linarith

end PESS.PaperWindowModular
