import Analysis.CompressedSearch
import Historical.SimpleSampler

/-! The compressed two-search experiment starts from the actual measured
residue of the native excess sampler. Search uses ideal validated marks. -/
namespace PESS.CompressedSearch
open scoped BigOperators
open SearchExecution
variable {X Y A : Type*} [Fintype A] [Nonempty A] [DecidableEq X] [DecidableEq Y]
variable (key : X → Y) (rd : Y → Option X → A → Option X)

noncomputable def pair (v : Y) (i j : A) : ℝ :=
  outputWeight (valid key rd v none) i * outputWeight (valid key rd v (rd v none i)) j

theorem pair_sound (v : Y) (i j : A) (h : pair key rd v i j ≠ 0) :
    ∃ x y, rd v none i=some x ∧ rd v (some x) j=some y ∧ x≠y ∧ key x=v ∧ key y=v := by
  have first : valid key rd v none i=true := Bool.eq_true_of_not_eq_false (by
    intro hf; apply h; simp [pair,outputWeight_invalid _ _ hf])
  obtain ⟨x,hx,kx,_⟩ := (valid_iff ..).mp first
  have second : valid key rd v (some x) j=true := Bool.eq_true_of_not_eq_false (by
    intro hf; apply h; simp [pair,hx,outputWeight_invalid _ _ hf])
  obtain ⟨y,hy,ky,ne⟩ := (valid_iff ..).mp second
  exact ⟨x,y,hx,hy,fun e => ne (by rw [e]),kx,ky⟩

theorem small (cover : Covers key rd) (v : Y) (two : ∃ x y,x≠y ∧ key x=v ∧ key y=v) :
    (1:ℝ)/16 ≤ ∑ i, ∑ j,pair key rd v i j := by
  obtain ⟨x,y,ne,kx,ky⟩ := two
  have ex (s : Option X) : ∃ a,key a=v ∧ some a≠s := by
    by_cases e : some x=s
    · exact ⟨y,ky,fun f => ne (Option.some.inj (e.trans f.symm))⟩
    · exact ⟨x,kx,e⟩
  have h (s : Option X) := search_success _ (cover v s (ex s))
  have term (i : A) : outputWeight (valid key rd v none) i * (1/4:ℝ) ≤ ∑ j,pair key rd v i j := by
    simp only [pair,←Finset.mul_sum]
    exact mul_le_mul_of_nonneg_left (h _) (outputWeight_nonneg _ _)
  have H := Finset.sum_le_sum (s:=Finset.univ) (fun i _ => term i)
  rw [←Finset.sum_mul] at H
  linarith [h none]

variable {q m : ℕ} [NeZero q]
abbrev Binary (m : ℕ) := Fin m → Fin 2
def sumKey (a : Fin m → ZMod q) : Binary m → ZMod q :=
  ExcessFourier.boxSum (fun _ : Fin m => 2) a

theorem measured_small (a : Fin m → ZMod q) (rd : ZMod q → Option (Binary m) → A → Option (Binary m))
    (cover : Covers (sumKey a) rd) (hq : q < 2^m) (B : ℕ) (hB : 0<B)
    (lo : PaperSimpleSampler.binaryExcess a ≤ B) (hi : B ≤ 2*PaperSimpleSampler.binaryExcess a) :
    let E := NativeSmallExecution.sample (fun _ : Fin m => 2) a B hB
    (1:ℝ)/512 ≤ ∑ v : ZMod q, E.output.weight (some v) * ∑ i, ∑ j,pair (sumKey a) rd v i j := by
  let E := NativeSmallExecution.sample (fun _ : Fin m => 2) a B hB
  have H := (PaperSimpleSampler.correct_guess a hq B hB lo hi).1
  let f := sumKey a
  have step (v : ZMod q) :
      (if 2 ≤ ExcessFourier.multiplicity f v then E.output.weight (some v) else 0) * (1/16:ℝ) ≤
      E.output.weight (some v) * ∑ i, ∑ j,pair f rd v i j := by
    split_ifs with ht
    · exact mul_le_mul_of_nonneg_left (small f rd cover v
        (QuantumCollisionCorrectness.two_witnesses_of_multiplicity f v ht)) (E.output.weight_nonneg _)
    · rw [zero_mul]; apply mul_nonneg (E.output.weight_nonneg _)
      exact Finset.sum_nonneg (fun i _ => Finset.sum_nonneg (fun j _ => mul_nonneg (outputWeight_nonneg _ _) (outputWeight_nonneg _ _)))
  have hh := Finset.sum_le_sum (s:=Finset.univ) (fun v _ => step v)
  rw [← Finset.sum_mul] at hh
  change (1:ℝ)/32 ≤ ∑ v, if 2 ≤ ExcessFourier.multiplicity f v then E.output.weight (some v) else 0 at H
  linarith only [hh,H]
end PESS.CompressedSearch
