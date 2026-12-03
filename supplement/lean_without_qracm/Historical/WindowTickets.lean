import Historical.WindowErasure
import PESS.TableWordSearch

/-! Coherent, unmeasured iteration tickets and independent repetitions for
any finite compressed address decoder. Coverage means at least one address
returns the desired word; soundness allows arbitrarily many such addresses. -/
namespace PESS.PaperWindowTickets
open scoped BigOperators
open QuantumAmplification SearchExecution PaperWindowErasure
variable {A : Type*} [Fintype A] [Nonempty A] {b : ℕ}

abbrev TicketSpace (A : Type*) [Fintype A] := Fin (searchCap A) × SearchBasis A

noncomputable def ticketState (p : A → Bool) (z : TicketSpace A) : ℂ :=
  run uniformSource (searchMark p) z.1.val z.2 / (Real.sqrt (searchCap A):ℂ)

private theorem ticket_norm (p : A → Bool) (z : TicketSpace A) :
    Complex.normSq (ticketState p z) = Complex.normSq (run uniformSource (searchMark p) z.1.val z.2) / searchCap A := by
  rw [ticketState,Complex.normSq_div,Complex.normSq_ofReal,Real.mul_self_sqrt (Nat.cast_nonneg _)]

theorem ticket_mass (p : A → Bool) : mass (ticketState p) = 1 := by
  unfold mass; rw [Fintype.sum_prod_type]
  simp only [ticket_norm,←Finset.sum_div]
  have h (j : Fin (searchCap A)) :
      (∑ z : SearchBasis A, Complex.normSq (run uniformSource (searchMark p) j.val z)) = 1 :=
    run_mass_normalized _ _ uniformSource_mass _
  simp only [h,Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul,mul_one]
  exact div_self (by exact_mod_cast (searchCap_pos (X:=A)).ne')

noncomputable def accepted (p : A → Bool) (z : TicketSpace A) : Bool := searchMark p z.2

theorem ticket_success (p : A → Bool) (hp : ∃ x,p x = true) :
    1/4 ≤ markedMass (accepted p) (ticketState p) := by
  have h := SearchExecution.search_success p hp
  rw [outputWeight_sum] at h
  apply h.trans_eq
  unfold randomizedSuccess markedMass
  rw [Fintype.sum_prod_type,←Fin.sum_univ_eq_sum_range]
  unfold accepted
  simp only [ticket_norm,Finset.sum_div]
  apply Finset.sum_congr rfl; intro j _
  apply Finset.sum_congr rfl; intro z _; cases searchMark p z <;> simp

private theorem fail_mass (p : A → Bool) (hp : ∃ x,p x=true) :
    (∑ z : TicketSpace A, if accepted p z then 0 else Complex.normSq (ticketState p z)) ≤ 3/4 := by
  have ht := ticket_mass p
  have hg := ticket_success p hp
  have hh : markedMass (accepted p) (ticketState p) +
        (∑ z : TicketSpace A, if accepted p z then 0 else Complex.normSq (ticketState p z)) =
      mass (ticketState p) := by
    unfold markedMass mass; rw [←Finset.sum_add_distrib]
    apply Finset.sum_congr rfl; intro z _; cases accepted p z <;> simp
  linarith

noncomputable def addressMark (rd : A → Option (BitVec b)) (x : A) := (rd x).isSome
noncomputable def trials (rd : A → Option (BitVec b)) (t : ℕ) (z : Fin t → TicketSpace A) : ℂ :=
  ∏ i, ticketState (addressMark rd) (z i)

noncomputable def readOne (rd : A → Option (BitVec b)) (z : TicketSpace A) : Option (BitVec b) :=
  if accepted (addressMark rd) z then rd (decode z.2.1) else none

private theorem readOne_some (rd : A → Option (BitVec b)) (y : BitVec b) (z : TicketSpace A)
    (sound : ∀ x u, rd x=some u → u=y) (ok : accepted (addressMark rd) z=true) :
    readOne rd z=some y := by
  simp only [readOne,ok,↓reduceIte]
  unfold accepted searchMark at ok
  split at ok
  · have hv := (Bool.and_eq_true_iff.mp ok).1
    change (rd (decode z.2.1)).isSome = true at hv
    cases e : rd (decode z.2.1) with
    | none => simp [e] at hv
    | some x => rw [sound _ x e]
  · contradiction

def firstWord : List (Option (BitVec b)) → BitVec b
  | [] => 0
  | none::xs => firstWord xs
  | (some x)::_ => x

private theorem firstWord_eq (xs : List (Option (BitVec b))) (y : BitVec b)
    (any : some y∈xs) (unique : ∀v∈xs, ∀u, v=some u → u=y) : firstWord xs = y := by
  induction xs with
  | nil => simp at any
  | cons o xs ih =>
    cases o with
    | none => apply ih (by simpa using any); exact fun v hv => unique v (by simp [hv])
    | some x => exact unique (some x) (by simp) x rfl

noncomputable def readTrials (rd : A → Option (BitVec b)) (t : ℕ) (z : Fin t → TicketSpace A) :=
  firstWord (List.ofFn (fun i => readOne rd (z i)))

private theorem readTrials_eq (rd : A → Option (BitVec b)) (t : ℕ) (y : BitVec b)
    (sound : ∀ x u,rd x=some u → u=y) (z : Fin t → TicketSpace A)
    (hit : ∃ i, accepted (addressMark rd) (z i)=true) : readTrials rd t z=y := by
  obtain ⟨i,hi⟩ := hit
  unfold readTrials
  apply firstWord_eq
  · exact List.mem_ofFn.mpr ⟨i,readOne_some _ _ _ sound hi⟩
  · intro v hv u hu
    obtain ⟨j,hj⟩ := List.mem_ofFn.mp hv
    have e := hj.trans hu
    unfold readOne at e
    split at e
    · exact sound _ _ e
    · contradiction

/-- The correct word is returned in a coherent collection of unmeasured
trials except on squared amplitude at most (3/4)^t. The decoder may have
multiple successful addresses for this word. -/
theorem pointwise_error (rd : A → Option (BitVec b)) (y : BitVec b) (t : ℕ)
    (sound : ∀ x u,rd x=some u → u=y) (cover : ∃x,rd x=some y) :
    wrong (readTrials rd t) y (trials rd t) ≤ (3/4:ℝ)^t := by
  classical
  let p := addressMark rd
  let f (z : TicketSpace A) : ℝ := if accepted p z then 0 else Complex.normSq (ticketState p z)
  have hp : ∃x,p x=true := by obtain ⟨x,hx⟩ := cover; exact ⟨x,by simp [p,addressMark,hx]⟩
  have one : ∑ z, f z ≤ 3/4 := fail_mass _ hp
  have nonneg (z) : 0≤f z := by unfold f; split <;> first | exact le_rfl | exact Complex.normSq_nonneg _
  have each (z : Fin t → TicketSpace A) :
      (if readTrials rd t z=y then 0 else Complex.normSq (trials rd t z)) ≤ ∏ i,f (z i) := by
    by_cases has : ∃ i, accepted p (z i)=true
    · rw [ite_eq_left (readTrials_eq rd t y sound z has)]
      exact Finset.prod_nonneg (fun i _ => nonneg (z i))
    · have no (i) : accepted p (z i)=false := Bool.eq_false_iff.mpr (fun hh => has ⟨i,hh⟩)
      have hf : ∀i, f (z i)=Complex.normSq (ticketState p (z i)) := by simp [f,no]
      simp only [hf,trials,map_prod]
      split
      · exact Finset.prod_nonneg (fun _ _ => Complex.normSq_nonneg _)
      · exact le_rfl
  unfold wrong
  apply (Finset.sum_le_sum (fun z _ => each z)).trans
  calc _ = ∏_ : Fin t, ∑ z, f z := by
         simpa using (Fintype.prod_sum (fun (_ : Fin t) (z : TicketSpace A) => f z)).symm
       _ = (∑z,f z)^t := by simp
       _ ≤ _ := pow_le_pow_left₀ (Finset.sum_nonneg (fun z _ => nonneg z)) one t

end PESS.PaperWindowTickets
