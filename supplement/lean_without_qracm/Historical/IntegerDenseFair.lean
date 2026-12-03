import Historical.IntegerFairProgram
import Historical.IntegerDenseRun

/-! Ordinary fair-bit generation of the prime settings, target, and both
address tapes in the integer dense trial. The physical program exposes a
timeout, including when a requested range has non-dyadic cardinality. -/
namespace PESS.IntegerDenseFair
open IntegerFairProgram DenseBin DenseAlgorithmLaw PaperBirthday
open ResidueFamily PrimeHash IntegerRankControl
open scoped BigOperators

noncomputable section
open Classical

private theorem with_label {X Y : Type} [Fintype X] [Fintype Y] [Nonempty Y]
    (L : Law X) (f : X×Y → ℝ) : (HashMoments.withUniformLabel L).expect f =
      L.expect fun x => (uniformLaw Y).expect fun y => f (x,y) := by
  simp only [Law.expect,HashMoments.withUniformLabel,uniformLaw,Fintype.sum_prod_type,Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro x _
  apply Finset.sum_congr rfl
  intro y _
  ring

private theorem mixed_expect {X : Type} [Fintype X] (Y : X → Type) [∀ x,Fintype (Y x)]
    (L : Law X) (M : (x : X) → Law (Y x)) (f : (Σ x,Y x) → ℝ) :
    (mixedTrial Y L M).expect f = L.expect fun x => (M x).expect fun y => f ⟨x,y⟩ := by
  simp only [Law.expect,mixedTrial,Fintype.sum_sigma,Finset.mul_sum,mul_assoc]

variable {ws os : List ℕ} (C : Parameters ws os) (k : ℕ)
abbrev History := (PrimeSettings C.P C.R C.labels × Fin C.cap) ×
  ((Fin k → Fin C.addressSize) × (Fin k → Fin C.addressSize))
def historyLaw : Law (History C k) :=
  HashMoments.withUniformLabel (T:=(Fin k → Fin C.addressSize) × (Fin k → Fin C.addressSize))
    (HashMoments.withUniformLabel (T:=Fin C.cap) (primeTableLaw C.P C.R C.primeP C.labels))

theorem actual_trial : C.flatPlan.trialLaw k = historyLaw C k := rfl

abbrev slots := ((0+k)+k+1+1+C.labels)+1

/-- Every vector coordinate uses a separate finite rank. The actual first
prime sets the range of each primary-label draw. -/
def arm {A : Type} (next : History C k → Program A 0) : Program A (slots C k) :=
  prime C.P C.nonemptyP fun p =>
    vector p.val (C.primeP _ p.property).pos C.labels fun labels =>
      prime C.R C.nonemptyR fun r =>
        .rank C.cap C.capPos fun v =>
          vector C.addressSize (NeZero.pos _) k fun l =>
            vector C.addressSize (NeZero.pos _) k fun h =>
              next (((⟨p,labels⟩,r),v),(l,h))

theorem arm_expect {A : Type} [Fintype A] (next : History C k → Program A 0) (f : A → ℝ) :
    (idealLaw (arm C k next)).expect f =
      (historyLaw C k).expect fun h => (idealLaw (next h)).expect f := by
  unfold historyLaw
  rw [with_label,with_label,primeTableLaw,with_label,firstPrimeLaw,mixed_expect]
  dsimp only [arm]
  rw [prime_expect]
  apply congrArg (uniformLaw C.P).expect
  funext p
  let : NeZero p.val := ⟨(C.primeP _ p.property).ne_zero⟩
  rw [vector_expect]
  apply congrArg (uniformLaw (Fin C.labels → Fin p.val)).expect
  funext labels
  rw [prime_expect]
  apply congrArg (uniformLaw C.R).expect
  funext r
  rw [idealLaw,bind_expect]
  apply congrArg (uniformLaw (Fin C.cap)).expect
  funext v
  simp only [vector_expect]
  exact (uniform_prod (X:=(Fin k → Fin C.addressSize)) (Y:=(Fin k → Fin C.addressSize))
    (fun lr => (idealLaw (next (((⟨p,labels⟩,r),v),lr))).expect f)).symm

theorem arm_loss (calls : ℕ) (f : History C k → Set.Icc (0:ℝ) 1) :
    (historyLaw C k).expect (fun h => (f h).val) -
      (fairLaw calls (arm C k Program.ret)).expect (score f)
      ≤ (slots C k:ℝ)/(32*(calls+1)) := by
  have h := loss calls (arm C k Program.ret) f
  simpa only [arm_expect,idealLaw,pure_expect] using h

end
end PESS.IntegerDenseFair
