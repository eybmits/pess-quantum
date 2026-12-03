import Historical.IntegerMeasuredBudget

/-! Worst-case classical recovery work for the entire sequence of measured
targets. A missing history represents an arm or retry that was skipped. -/
namespace PESS.IntegerMeasuredSchedule
open IntegerMeasuredBudget IntegerRunResources IntegerHeadlineBudget IntegerHeadlineThreshold
open CorrectionAccess PivotAccess SmallSchedule QuantumUniformSolver Polynomial
open scoped BigOperators
set_option maxRecDepth 4000
set_option maxHeartbeats 800000
set_option exponentiation.threshold 1024

def factor {R : Type*} [CommSemiring R] (n : R) :=
  let C : R := ((2^810 : ℕ):R)
  let h := 2*n+3
  let w := 1000*(1+3*(h+1)*h)
  let t := 4000*w
  let M := 8*w*C*(h+1)^2
  let F := 4*h+2*h+1+5*(3+w+h+1)+18
  let sieve := (40*(h+1)+10)*(C*(h+1)^2)+5
  let prep := (28*h+8+h)+(28*(2*h+h)*(h+1)+8*(h+1)+(2*h+h))+
    t*M*(7*h+3)+t*(F*M+h+h+3)
  let enum := t*((15*h+10)*(16*w*(C*(h+1)^2))+2)
  let A := (h+h+1)*(2048000*w^2)
  let read := 12*(2*h+h)+5*(h+h)+7*h+3*h+h+56
  sieve+prep+enum+(read+(2*(h+h)+5)+4)*A+t+h+h+10

noncomputable def polynomial : ℕ[X] := (2*X+2)*64*factor X

private theorem poly_eval (n : ℕ) : polynomial.eval n = (2*n+2)*64*factor n := by
  simp only [polynomial, factor, eval_add, eval_mul, eval_X, eval_pow, eval_ofNat, eval_natCast, eval_one, Nat.cast_id]

theorem one_bound {n q : ℕ} (ws os : List ℕ) (hq : 0<q)
    (fits : q<2^(ws++os).length) (len : (ws++os).length≤n)
    (split : ws.length = min (ws.length+os.length) (2*budgetBits n))
    (small : (2^(ws.length+os.length))^2 < 256*2^n*(2^budgetBits n)^2)
    (red : ∀x∈ws++os,x<q) (s : PaperBirthday.FirstDraw (P ws (radius ws.length)) (4000*w ws (radius ws.length)))
    (r : ℕ) :
    letI : NeZero (modulus ws s.1.val) := ⟨Nat.mul_ne_zero (by omega) ((pr ws _ _ s.1.property).ne_zero)⟩
    letI : NeZero (modulus [] s.1.val) := ⟨Nat.mul_ne_zero (by decide) ((pr ws _ _ s.1.property).ne_zero)⟩
    scanOps ws os s.1.val (w ws (radius ws.length)) q r s.2 ≤ factor n*2^budgetBits n := by
  let d := radius ws.length
  let a := w ws d
  let R := ws.length.choose d
  let L := 2*n+3
  let W := 1000*(1+3*(L+1)*L)
  have hd : d ≤ ws.length := by have := (radius_bounds ws.length).1; dsimp only [d]; omega
  have prime := pr ws d s.1.val s.1.property
  let : NeZero (modulus ws s.1.val) := ⟨Nat.mul_ne_zero (by omega) prime.ne_zero⟩
  let : NeZero (modulus [] s.1.val) := ⟨Nat.mul_ne_zero (by decide) prime.ne_zero⟩
  have hp : s.1.val≤2*R := ((ConcretePrimes.mem R _).mp s.1.property).1.trans (ConcretePrimes.ceiling (Nat.choose_pos hd))
  have h := attempt_bound n ws os s.1.val a q r prime.pos hq s.2 hp red split small
  have bw := (IntegerSmallResources.padded_dimensions n q (ws++os) len fits red).2
  have wsle : ws.sum ≤ (PaddedDense.padded (ws++os) q).sum := by simp [PaddedDense.padded]
  have b : ws.sum.size ≤ L := (Nat.size_le_size wsle).trans bw
  have ow : os.length ≤ L := by rw [List.length_append] at len; omega
  have wl : ws.length ≤ L := by rw [List.length_append] at len; omega
  have hW : a ≤ W := (ConcretePrimes.cap_in_input_bits _).trans (by dsimp [W]; gcongr)
  have bits : a.size ≤ W := (Nat.size_le.mpr Nat.lt_two_pow_self).trans hW
  apply h.trans
  apply Nat.mul_le_mul_right
  dsimp only [sieveCoeff,prepCoeff,enumCoeff,pivotCoeff,readFactor,factor]
  simp only [show (1:ℕ).size=1 by decide,Nat.cast_id]
  gcongr

/-- Every attempted measured lookup, with the actual sieve-prime/label outcome
and the observed target. The same guess and 64-retry limits as the native
sampler allow a skipped or failed measurement to contribute zero. -/
abbrev Record (ws : List ℕ) := PaperBirthday.FirstDraw (P ws (radius ws.length)) (4000*w ws (radius ws.length)) × ℕ

noncomputable def work {n q : ℕ} (ws os : List ℕ)
    (log : Fin (guessSchedule (2^block n (ws++os).length)).length → Fin 64 →
      Option (PaperBirthday.FirstDraw (P ws (radius ws.length)) (4000*w ws (radius ws.length)) × ℕ)) :=
  ∑ i, ∑ j, ((log i j).map (fun (z : Record ws) =>
    letI : NeZero (modulus ws z.1.1.val) := ⟨Nat.mul_ne_zero (by omega) ((pr ws _ _ z.1.1.property).ne_zero)⟩
    letI : NeZero (modulus [] z.1.1.val) := ⟨Nat.mul_ne_zero (by decide) ((pr ws _ _ z.1.1.property).ne_zero)⟩
    scanOps ws os z.1.1.val (w ws (radius ws.length)) q z.2 z.1.2)).getD 0

theorem all_attempts {n q : ℕ} (ws os : List ℕ) (hq : 0<q)
    (fits : q<2^(ws++os).length) (len : (ws++os).length≤n)
    (split : ws.length = min (ws.length+os.length) (2*budgetBits n))
    (small : (2^(ws.length+os.length))^2 < 256*2^n*(2^budgetBits n)^2)
    (red : ∀x∈ws++os,x<q) (log) :
    work (n:=n) (q:=q) ws os log ≤ polynomial.eval n * 2^budgetBits n := by
  let S := 2^budgetBits n
  let nr := (guessSchedule (2^block n (ws++os).length)).length
  have hl : nr ≤ 2*n+2 := by
    simp only [nr,guessSchedule,List.length_map,List.length_range,Nat.log2_two_pow]
    have hh := min_le_left (ws++os).length (2*budgetBits n)
    unfold block; omega
  unfold work
  refine (Finset.sum_le_sum (g:=fun _ => 64*(factor n*S)) ?_).trans ?_
  · intro i _
    apply (Finset.sum_le_sum (g:=fun _ : Fin 64 => factor n*S) ?_).trans_eq (by simp)
    intro j _
    cases h : log i j with
    | none => exact Nat.zero_le _
    | some z => exact one_bound ws os hq fits len split small red z.1 z.2
  · rw [Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul]
    change nr*(64*(factor n*S)) ≤ _
    apply (Nat.mul_le_mul_right _ hl).trans_eq
    rw [poly_eval]
    dsimp only [S]
    ac_rfl

end PESS.IntegerMeasuredSchedule
