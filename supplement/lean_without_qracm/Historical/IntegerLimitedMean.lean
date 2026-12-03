import Historical.IntegerLimitedBatch
import Historical.IntegerFairProgram

/-! The size of a capped batch is controlled by the unconditioned address
frequency. Target and both tapes are drawn only after fixing the table. -/
namespace PESS.IntegerLimitedMean
open DenseBin PrimeHash PaperBirthday IntegerLimitedBatch IntegerFairProgram
open scoped BigOperators

noncomputable section
open Classical
variable {A W : Type} [Fintype A] [Nonempty A]

private def hit (decode : A → Option W) (a : A) : ℝ := if (decode a).isSome then 1 else 0

private def count {k : ℕ} (decode : A → Option W) (x : Fin k → A) :=
  ((List.ofFn x).filterMap decode).length

omit [Fintype A] [Nonempty A] in
private theorem cons_count (decode : A → Option W) (k : ℕ) (a : A) (x : Fin k → A) :
    (count decode (Fin.cons a x) : ℝ) = hit decode a + (count decode x : ℝ) := by
  cases h : decode a <;> simp [count,List.ofFn_succ,h,hit,add_comm]

private theorem one_tape (decode : A → Option W) (k : ℕ) :
    (uniformLaw (Fin k → A)).expect (fun x => (count decode x : ℝ)) =
        (k:ℝ)*(uniformLaw A).expect (hit decode) := by
  induction k with
  | zero => simp [count,Law.expect_const]
  | succ k ih =>
    let e := Fin.consEquiv (fun _ : Fin (k+1) => A)
    let g := fun x : Fin (k+1) → A => (count decode x : ℝ)
    rw [← uniform_equiv e g,uniform_prod]
    change (uniformLaw A).expect (fun a => (uniformLaw (Fin k → A)).expect (fun x =>
      (count decode (Fin.cons a x):ℝ)))=_
    simp_rw [cons_count]
    simp only [Law.expect_add,Law.expect_const,ih,Nat.cast_succ]
    ring

private theorem both_tapes (decode : A → Option W) (k : ℕ) :
    (uniformLaw ((Fin k → A) × (Fin k → A))).expect (fun w => ((decodedTapes decode w).length:ℝ)) =
      (2*k:ℝ)*(uniformLaw A).expect (hit decode) := by
  rw [uniform_prod]
  simp only [decodedTapes,List.filterMap_append,List.length_append,Nat.cast_add]
  change (uniformLaw (Fin k → A)).expect (fun x => (uniformLaw (Fin k → A)).expect (fun y =>
    (count decode x:ℝ)+(count decode y:ℝ)))=_
  simp only [Law.expect_add,Law.expect_const,one_tape]
  ring

private theorem label_mean {X Y : Type} [Fintype X] [Fintype Y] [Nonempty Y]
    (L : Law X) (f : X × Y → ℝ) :
    (HashMoments.withUniformLabel L).expect f = L.expect fun x => (uniformLaw Y).expect fun y => f (x,y) := by
  simp only [Law.expect,HashMoments.withUniformLabel,uniformLaw,Fintype.sum_prod_type,Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro x _
  apply Finset.sum_congr rfl
  intro y _
  ring

/-- Fraction of valid addresses, averaged over a fresh target. An early
solution contributes zero to the number of records retained. -/
def frequency (B : DensePlan W) (t : B.Table) : ℝ :=
  if (B.early t).isSome then 0 else
    (uniformLaw B.Target).expect fun v =>
      (uniformLaw B.Address).expect fun a => if (B.decode t v a).isSome then 1 else 0

theorem expected_retained (B : DensePlan W) (k : ℕ) :
    (B.trialLaw k).expect (fun h => (retained B k h:ℝ)) = (2*k:ℝ)*B.tableLaw.expect (frequency B) := by
  rw [DensePlan.trialLaw,label_mean,label_mean,←Law.expect_mul_const]
  congr 1
  funext t
  by_cases e : (B.early t).isSome = true
  · simp [retained,e,frequency,Law.expect_const]
  · simp [retained,e,frequency,both_tapes,Law.expect_mul_const]
    exact Or.inl rfl
/-- Valid pairs are counted before averaging over either uniform draw. -/
def validPairs (B : DensePlan W) (t : B.Table) : Finset (B.Target × B.Address) :=
  Finset.univ.filter fun va => (B.decode t va.1 va.2).isSome

theorem frequency_count (B : DensePlan W) (t : B.Table) :
    frequency B t = if (B.early t).isSome then 0 else
      ((validPairs B t).card : ℝ) / Fintype.card (B.Target × B.Address) := by
  unfold frequency
  split
  · rfl
  · let f := fun u : B.Target × B.Address => if (B.decode t u.1 u.2).isSome then (1:ℝ) else 0
    change (uniformLaw B.Target).expect (fun t => (uniformLaw B.Address).expect fun a => f (t,a))=_
    rw [← uniform_prod]
    change _ = freq (validPairs B t)
    rw [←freq_mass]
    unfold Law.mass Law.restricted
    apply congrArg (uniformLaw (B.Target × B.Address)).expect
    funext va
    simp [f,validPairs]

theorem capped_success_of_density [DecidableEq W] (B : DensePlan W) (cap k : ℕ) (hc : 0 < cap)
    (key : W → ℤ) (density : ℝ) (bound : ∀ t, frequency B t ≤ density) :
    (B.trialLaw k).mass (fun h => ((IntegerHeadlineBatches.finish B k key h).1).isSome) -
      (2*k:ℝ)*density/(cap:ℝ) ≤ (B.trialLaw k).mass (fun h => (capped B cap k key h).isSome) := by
  have av := B.tableLaw.expect_mono bound
  rw [Law.expect_const] at av
  have loss := success_loss B cap k hc key (B.trialLaw k)
  rw [expected_retained] at loss
  apply le_trans _ loss
  gcongr

end
end PESS.IntegerLimitedMean
