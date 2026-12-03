module

public import Historical.ModularCost
import all Mathlib.Basic.Real.Basic

@[expose] public section

/-! A single native modular excess-sampling attempt on binary subset sums.
The result measures the mass of returned residues with at least two
representations. It does not require an oracle for checking that event. -/
namespace PESS.PaperSimpleSampler

open PESSProof.Historical.ModularCost PESS.QuantumExcessExecution

open PESS PESS.CarryCore PESS.CompactBoxSplit PESS.QuantumUniformSolver
open PESS.NumericSamplerResources PESS.QuantumSourceCircuit PESS.QuantumPaddedExecution
open PESS.NativeCompactCost PESS.HybridExecution PESS.KernelStructure
open scoped BigOperators
set_option maxRecDepth 3500
set_option maxHeartbeats 1500000
set_option linter.style.haveILetI false
attribute [local irreducible] NativeLoaderExecution.circuit NativeZeroReflection.circuit
  NumericSamplerResources.phaseGateCount NativeSearchReflection.reflectionEvents NativeSearchReflection.activeBits

variable {m q : ℕ} [NeZero q]

/-- The source budget holds at every numerical scale in range, including nonpowers of two. -/
private theorem local_cap_of_bound (d : Fin m → ℕ) (a : Fin m → ZMod q) (hd : ∀i, 1 ≤ d i)
    (hM : StabilityProfile.boxPopulation d = 2^m) (hq : q ≤ 2^m)
    (B : ℕ) (hb : B ≤ 2^(m+1)) :
    let p := QuantumNumericSampler.precision B
    NativeSamplerCost.preparationEvents d a p B ≤ NativeSamplerCost.inputPolynomial (inputScale m) ∧
    NativeSamplerCost.zeroEvents q + 1 + NativeSamplerCost.measurementEvents (q:=q) p ≤
      NativeSamplerCost.inputPolynomial (inputScale m) ∧
    NativeSamplerSpace.activeBits d a p B ≤ NativeSamplerSpace.inputPolynomial (inputScale m) := by
  let p := QuantumNumericSampler.precision B
  let I := inputScale m
  have hr : sourceDimension q ≤ 2^(m+1) := by
    have hv := (sourceDimension_bounds q).2.le
    rw [pow_succ]; omega
  have hprec := precision_of_power_bound _ _ hb
  have hBLog := CoreResourceExecution.log2_le_of_le_power _ _ hb
  have hqLog := CoreResourceExecution.log2_le_of_le_power _ _ hq
  have hrLog := CoreResourceExecution.log2_le_of_le_power _ _ hr
  have hrnd := roundsTotal_le d hd
  rw [hM,Nat.log2_two_pow] at hrnd
  have hpar : LoaderWidthBound.parameter (q:=q) p B (sourceDimension q) d + 1 ≤ 12*(I+30) := by
    have hprod : (∏ i, d i).log2 = m := by change (StabilityProfile.boxPopulation d).log2 = m; rw [hM,Nat.log2_two_pow]
    unfold LoaderWidthBound.parameter
    unfold RawCoefficientCost.roundsTotal at hrnd
    dsimp [p,I,inputScale]; omega
  have hpow := Nat.pow_le_pow_left hpar 15
  have hmon : 10^18*(LoaderWidthBound.parameter (q:=q) p B (sourceDimension q) d+1)^15 ≤
      10^18*12^15*(I+30)^15 := by
    calc _ ≤ 10^18*(12*(I+30))^15 := Nat.mul_le_mul_left _ hpow
         _ = _ := by rw [mul_pow]; ring
  have hEvents (beta : Bool) := (NativeLoaderResources.event_polynomial p B (sourceDimension q) beta d a).trans hmon
  have hBits (beta : Bool) := (NativeLoaderResources.physicalBits_polynomial p B (sourceDimension q) beta d a).trans hmon
  have hindex := indexBits_le q m (NeZero.pos q) hq
  have htime := timeBits_le q m (NeZero.pos q) hq
  have hpI : p ≤ I+27 := by dsimp [p,I,inputScale]; omega
  have hrI : indexBits q ≤ I+5 := by dsimp [I,inputScale]; omega
  have htI : timeBits q ≤ 2*I+11 := by dsimp [I,inputScale]; omega
  have hphase := (phaseGateCount_bound q (timeBits q) (timeBits_valid q)).trans
    (Nat.mul_le_mul_left 6009 (Nat.pow_le_pow_left (show timeBits q+1 ≤ 2*I+12 by omega) 3))
  have hfixed := NativeSamplerCost.localCosts_of_bounds d a p B I (hEvents false) (hEvents true) hpI hrI htI hphase
  exact ⟨hfixed.1,hfixed.2,NativeSamplerSpace.activeBits_of_bounds d a p B I (hBits false) (hBits true)
    hpI hrI htI (by dsimp [I,inputScale]; omega) (by rw [QuantumNativeShift.qubit_count]; omega)⟩

/-- Positive excess summed over modular subset-sum fibers. -/
noncomputable def binaryExcess (a : Fin m → ZMod q) : ℕ :=
  ExcessProfile.excess (ExcessFourier.multiplicity
    (ExcessFourier.boxSum (fun _ : Fin m => 2) a))

/-- For every numerical guess in the stated range, the same explicit native
program has the stated colliding-residue mass, time, space and zero-read
guarantee. The input entries are residue words, and an output of `none` is
allowed. Work and space bound every possible execution history. -/
theorem correct_guess (a : Fin m → ZMod q) (hq : q < 2^m)
    (B : ℕ) (hB : 0 < B) (hFB : binaryExcess a ≤ B) (hBF : B ≤ 2 * binaryExcess a) :
    let d := fun _ : Fin m => 2
    let E := NativeSmallExecution.sample d a B hB
    (1 : ℝ)/32 ≤
      (∑ r : ZMod q, if 2 ≤ ExcessFourier.multiplicity (ExcessFourier.boxSum d a) r
        then E.output.weight (some r) else 0)
    ∧ E.WorkBound (128 * Real.sqrt (B : ℝ) * NativeSamplerCost.inputPolynomial (inputScale m))
    ∧ E.SpaceBound (NativeSamplerSpace.inputPolynomial (inputScale m)) 0
    ∧ ∀ h, (E.usage h).tableReads = 0 := by
  let d := fun _ : Fin m => 2
  let K := NativeSamplerCost.inputPolynomial (inputScale m)
  have hcard : Fintype.card (∀ i : Fin m, Fin (d i)) = 2^m := by simp [d]
  have hpop := excess_le_population (ExcessFourier.boxSum d a)
  rw [hcard] at hpop
  have hF : binaryExcess a ≤ 2^m := hpop
  have hb : B ≤ 2^(m+1) := by rw [pow_succ]; omega
  have caps := local_cap_of_bound d a (fun _ => by decide) (BinaryResourceBounds.binary_population m) hq.le B hb
  have hIt : 1 ≤ naturalIterationCap B := Nat.one_le_pow _ _ (by decide)
  have hprep := Nat.mul_le_mul_left (2*naturalIterationCap B) caps.1
  have hfixed := Nat.mul_le_mul_left (naturalIterationCap B) caps.2.1
  have hmeasure := Nat.mul_le_mul_right (NativeSamplerCost.measurementEvents (q:=q) (QuantumNumericSampler.precision B)) hIt
  have hcost : NativeSamplerCost.attemptCap d a B ≤ 4 * naturalIterationCap B * K := by
    dsimp [NativeSamplerCost.attemptCap, K]
    nlinarith only [hprep, hfixed, hmeasure]
  have hcostReal : (NativeSamplerCost.attemptCap d a B : ℝ) ≤
      128 * Real.sqrt (B : ℝ) * (K : ℝ) := by
    calc
      _ ≤ ((4 * naturalIterationCap B * K : ℕ) : ℝ) := by exact_mod_cast hcost
      _ ≤ _ := by
        push_cast
        have hx := mul_le_mul_of_nonneg_right (naturalIterationCap_bound B hB) (Nat.cast_nonneg K)
        nlinarith only [hx]
  change _ ∧ (NativeSmallExecution.sample d a B hB).WorkBound _ ∧
    (NativeSmallExecution.sample d a B hB).SpaceBound _ _ ∧ _
  refine ⟨?_, (NativeSmallExecution.sample d a B hB).workBound_mono
    (NativeSmallExecution.sample_workBound d a B hB) hcostReal,
    (NativeSmallExecution.sample d a B hB).space_mono (NativeSmallExecution.sample_space d a B hB)
    caps.2.2 le_rfl, fun _ => rfl⟩
  have hs := QuantumNumericSampler.sampledCollision_success d a B hB (hcard ▸ hq) hFB hBF
  rw [← QuantumNumericSampler.residueWeight_collision] at hs
  simp only [isCollision, decide_eq_true_eq] at hs
  change (1 : ℝ) / 32 ≤ ∑ r, if 2 ≤ ExcessFourier.multiplicity (ExcessFourier.boxSum d a) r
    then (NativeSmallExecution.sample d a B hB).output.weight (some r) else 0
  rw [NativeSmallExecution.sample_output, NativeNumericSource.residueLaw_correct d a B hB]
  exact hs

end PESS.PaperSimpleSampler
