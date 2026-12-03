import Historical.WindowValidated
import PESS.DenseAlgorithmTape

/-! Simultaneous coverage for coherent half recovery. The table builders may
share randomness between halves in one draw. Only successive draws of the
whole seed are independent. The search address includes the table index. -/
namespace PESS.WindowCappedCoverage
open DenseBin DenseAlgorithmTape DenseAlgorithmLaw DenseAlgorithmRejection DenseAlgorithmSampling
open PaperWindowValidated QuantumPreparation QuantumAmplification QuantumHadamard
open PaperWindowRecovery PaperWindowSearchCircuit PaperWindowTickets
open scoped BigOperators

def select {S : Type} : {n : ℕ} → Tape S n → Fin n → S
  | _ + 1, t, i => Fin.cases t.1 (fun j => select t.2 j) i

private theorem all_miss_succ {S : Type} (hit : S → Prop) {n : ℕ} (t : Tape S (n+1)) :
    (∀ i : Fin (n+1), ¬ hit (select t i)) ↔ ¬hit t.1 ∧ ∀ i : Fin n, ¬hit (select t.2 i) := by
  constructor
  · intro h
    exact ⟨h 0,fun i => h i.succ⟩
  · rintro ⟨h,rest⟩ i
    exact Fin.cases h rest i

section
open Classical
variable {S : Type} [Fintype S] [DecidableEq S]

private theorem mass_indicator {W : Type} [Fintype W] (p : Law W) (E : W → Prop) [DecidablePred E] :
    p.mass E = p.expect (fun w => if E w then 1 else 0) := by
  unfold Law.mass Law.restricted
  congr 1
  funext w
  by_cases h : E w <;> simp [h]

/-- Failure to cover this word in an independent tape of tables. -/
theorem miss (p : Law S) (hit : S → Prop) (n : ℕ) :
    (tapeLaw p n).mass (fun t => ∀ i : Fin n, ¬hit (select t i)) = (1-p.mass hit)^n := by
  induction n with
  | zero =>
    simp [Law.mass,Law.restricted,tapeLaw,pure_expect]
  | succ n ih =>
    let F (t : Tape S n) : ℝ := if ∀ i : Fin n, ¬hit (select t i) then 1 else 0
    rw [mass_indicator]
    rw [tape_expect_succ]
    have rearrange (s : S) : (tapeLaw p n).expect (fun t =>
        if ∀ i : Fin (n+1), ¬hit (select (n:=n+1) (s,t) i) then 1 else 0) =
        (tapeLaw p n).expect F * (if ¬ hit s then 1 else 0) := by
      by_cases hs : hit s
      · simp [all_miss_succ,hs,Law.expect_const]
      · simp [all_miss_succ,hs,F]
    simp_rw [rearrange]
    rw [Law.expect_mul_const]
    rw [←mass_indicator p (fun s => ¬hit s),mass_complement]
    have fixed : (tapeLaw p n).expect F = (tapeLaw p n).mass (fun t => ∀i, ¬hit (select t i)) :=
      (mass_indicator _ _).symm
    rw [fixed,ih,pow_succ]

theorem mass_exists_le {T W : Type} [Fintype T] [Fintype W] (p : Law W) (E : T → W → Prop) :
    p.mass (fun w => ∃ x,E x w) ≤ ∑ x, p.mass (E x) := by
  let f (x : T) (w : W) : ℝ := if E x w then 1 else 0
  rw [mass_indicator]
  calc
    _ ≤ p.expect (fun w => ∑ x, f x w) := by
      apply p.expect_mono
      intro w
      split
      next h =>
        obtain ⟨x,hx⟩ := h
        calc 1 = f x w := by simp [f,hx]
             _ ≤ _ := Finset.single_le_sum (f:=fun i => f i w)
               (fun i _ => by simp [f]; split <;> norm_num) (Finset.mem_univ x)
      next =>
        exact Finset.sum_nonneg (fun i _ => by dsimp [f]; split <;> norm_num)
    _ = _ := expect_finset_sum p Finset.univ f

/-- Union bound over all original words using the same tape of tables. -/
theorem all_words {T : Type} [Fintype T] (p : Law S) (hit : T → S → Prop) (n : ℕ)
    (ε : ℝ) (per : ∀ x,1-ε ≤ p.mass (hit x)) :
    1-(Fintype.card T:ℝ)*ε^n ≤ (tapeLaw p n).mass (fun t => ∀ x, ∃i, hit x (select t i)) := by
  let good (t : Tape S n) := ∀ x, ∃i,hit x (select t i)
  have bad (t : Tape S n) : (¬ good t) ↔ ∃x, ∀i, ¬hit x (select t i) := by simp [good]
  have hu := mass_exists_le (tapeLaw p n) (fun x t => ∀i, ¬hit x (select t i))
  have terms (x : T) : (tapeLaw p n).mass (fun t => ∀i, ¬hit x (select t i)) ≤ ε^n := by
    rw [miss]
    apply pow_le_pow_left₀
    · rw [←mass_complement]; apply Law.mass_nonneg
    · linarith [per x]
  have total := hu.trans (Finset.sum_le_sum (s:=Finset.univ) (fun x _ => terms x))
  have h : (tapeLaw p n).mass (fun t => ¬good t) ≤ (Fintype.card T:ℝ)*ε^n := by
    simpa only [bad,Finset.sum_const,Finset.card_univ,nsmul_eq_mul] using total
  rw [mass_complement] at h
  change _ ≤ (tapeLaw p n).mass good
  linarith

end
end PESS.WindowCappedCoverage
