import Analysis.QRACMDrawDirect
import Analysis.QRACMDrawCaseTwo
import PESS.QuantumUniformSolver

/-! Running both branches of Lemma 5.3 with fresh table seeds.
The cap and the continuation do not inspect the number of ordered
collisions or the fixed pairs used by the proof. -/
namespace PESS.QRACMDrawBranches

open DenseBin DenseAlgorithmLaw ProbabilisticControl QuantumUniformSolver
open QRACMDraw QRACMDrawCaseTwo QRACMGoodClass SearchExecution

noncomputable section

variable {Ω X A : Type} [Fintype Ω] [Fintype X] [Fintype A]
  [LinearOrder X] [DecidableEq A] [Nonempty X] [Nonempty A]

omit [Fintype Ω] [Fintype A] [DecidableEq A] [Nonempty X] [Nonempty A] in
theorem equalPairs_le_ordered {D : ℕ} (vals : Fin D → ℕ) (key : X → ℤ)
    (left : Fin D → X) (injective : Function.Injective left)
    (key_agrees : ∀ i, key (left i) = (vals i : ℤ)) :
    equalPairs vals ≤ (orderedPairs key).card := by
  let f (ij : Fin D × Fin D) : X × X := (left ij.1,left ij.2)
  have fi : Function.Injective f := fun _ _ h =>
    Prod.ext (injective (congrArg Prod.fst h)) (injective (congrArg Prod.snd h))
  unfold equalPairs
  rw [← Finset.card_image_of_injective _ fi]
  apply Finset.card_le_card
  intro z hz
  obtain ⟨ij,mem,rfl⟩ := Finset.mem_image.mp hz
  have hm := (Finset.mem_filter.mp mem).2
  exact (mem_orderedPairs key _).mpr ⟨fun h => hm.1 (injective h),
    by simp only [f,key_agrees,hm.2]⟩

private theorem swallows_first {B : Type*} [Fintype B] (u v : Law (Option B)) :
    success u ≤ success (thenLaw u v) := by
  unfold success
  rw [attempt_sum_some,attempt_sum_some]
  linarith only [thenLaw_failure_le_first u v]

private theorem swallows_second {B : Type*} [Fintype B] (u v : Law (Option B)) :
    success v ≤ success (thenLaw u v) := by
  unfold success
  rw [attempt_sum_some,attempt_sum_some]
  linarith only [thenLaw_failure_le_second u v]

variable (Q : Ω → ℕ) (K : ℕ) (hK : 0<K) (bounds : ∀ w, K≤Q w ∧ Q w≤8*K)
variable (p : Law Ω) (key : X → ℤ) (readExact : Ω → ℤ → A → Option X)
variable (readResidue : Ω × Fin (8*K) → A → Option X)

/-- The first success stops the algorithm. No pair counts are inputs. -/
def run (T P Δ R : ℕ) : Law (Option (X × X)) :=
  let M := Fintype.card X
  thenLaw (bindLaw p fun w =>
    directOnTable key (readExact w) (directCap M (Fintype.card A) K Δ))
    (caseTwo Q K hK bounds p key readResidue T M P Δ R)

theorem run_sound (T P Δ R : ℕ) (xy : X × X)
    (invalid : ¬(xy.1≠xy.2 ∧ key xy.1=key xy.2)) :
    (run Q K hK bounds p key readExact readResidue T P Δ R).weight (some xy) = 0 := by
  apply thenLaw_support _ _ (fun z => z.1≠z.2 ∧ key z.1=key z.2)
  · intro z hz
    exact direct_sound key readExact p _ (fun h => hz ((mem_orderedPairs key z).mp h))
  · intro z hz
    exact caseTwo_sound Q K hK bounds p key readResidue T _ P Δ R hz
  · exact invalid

/-- Either ordered collisions are numerous enough for the direct search
or equal-value fixed pairs are infrequent enough for the random class. -/
theorem run_success {D : ℕ} (vals : Fin D → ℕ)
    (left right : Fin D → X) (leftInj : Function.Injective left) (rightInj : Function.Injective right)
    (pairValid : ∀ i, left i≠right i ∧ key (left i)=key (right i))
    (key_agrees : ∀ i, key (left i) = (vals i : ℤ))
    (C : ℝ) (hC : 0≤C) (T P Δ R : ℕ) (hP : 0<P) (hΔ : 0<Δ)
    (boundP : 1024*(C+2)≤P) (hDK : K≤D) (ΔD : Δ≤2*D)
    (exactMiss : ∀ x, p.mass (fun w => ¬covered key (readExact w) x) ≤ 1/4)
    (retained : ∀ i, (1:ℝ)/2 ≤ p.mass (keptPair vals Q K hK bounds readResidue left right i))
    (hash : ∀ i j, vals i≠vals j → p.mass (fun w => vals i % Q w = vals j % Q w) ≤ C/K)
    (hT : T*K≤Fintype.card X) (hscale : 4096*P^2*Fintype.card X≤T*Δ)
    (hB : (Fintype.card A:ℝ)≤P*R*Fintype.card X/K)
    (liveMean : (withResidue p Q K hK bounds).expect
      (fun z => (markedCount (fun a => (readResidue z a).isSome):ℝ)) ≤ P*Fintype.card X/K) :
    (5:ℝ)/(72*P) ≤ success (run Q K hK bounds p key readExact readResidue T P Δ R) := by
  have Mpos : 0<Fintype.card X := Fintype.card_pos
  unfold run
  by_cases many : D^2 < (orderedPairs key).card*K
  · have threshold := direct_threshold (orderedPairs key).card D K Δ many ΔD
    have direct := direct_success key readExact p K Δ hK hΔ threshold exactMiss
    have const : (5:ℝ)/(72*P) ≤ 1/8 := by
      apply (div_le_iff₀ (by positivity)).2
      have h : (1:ℝ)≤P := by exact_mod_cast hP
      linarith
    exact const.trans (direct.trans (swallows_first ..))
  · have le := equalPairs_le_ordered vals key left leftInj key_agrees
    have le' : (equalPairs vals:ℝ)*(K:ℝ) ≤ (D:ℝ)^2 := by
      exact_mod_cast (Nat.mul_le_mul_right K le).trans (le_of_not_gt many)
    have repetition := (le_div_iff₀ (by exact_mod_cast hK : (0:ℝ)<K)).2 le'
    have success := caseTwo_success vals Q K hK bounds p key readResidue
      left right leftInj rightInj pairValid C hC T (Fintype.card X) P Δ R Mpos hP
      boundP hDK (by exact_mod_cast ΔD) retained repetition hash hT hscale hB liveMean
    exact success.trans (swallows_second ..)

end
end PESS.QRACMDrawBranches
