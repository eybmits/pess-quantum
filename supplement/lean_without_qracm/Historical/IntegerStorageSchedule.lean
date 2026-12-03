import Historical.IntegerLowMemory
import Historical.IntegerDenseFairPolynomial
import Historical.IntegerMeasuredFair
import Historical.IntegerOriginalCosts

/-! Cumulative reservations on visible keys. Both complete dense attempts and
all rounds may coexist; a history can release buffers after any individual
phase. All fair random bits are counted without packing them into words. -/
namespace PESS.IntegerPhaseMemory
open IntegerRunResources IntegerDenseRun IntegerHeadlineBudget IntegerHeadlineThreshold
open IntegerDenseFairRun IntegerFairProgram CorrectionAccess PivotAccess SmallSchedule
open IntegerStructure IntegerSmallPlan IntegerSmallRun Polynomial
open scoped BigOperators
noncomputable section
open Classical
set_option maxRecDepth 5000
set_option exponentiation.threshold 1024

def denseSlots {n : ℕ} (a : Fin n → ℕ) (hp : total a+1<2^n) (runs : Fin 2 → ScheduledTapes a hp) :=
  ∑ i, (let ws := (visibleDenseKeys a hp).get i
        let p := program n ws
        2*bitCap p.1 p.2+ ∑ j, ∑ k, ((runs j i k).map denseLayout).getD 0)

def denseSlotsFactor {R : Type*} [CommSemiring R] (n : R) :=
  (n+1)*(bitExpression n (maxLen n) (maxLen n)+2*repeatFactor (maxLen n)*denseLayoutFactor n)

theorem dense_slots_bound {n : ℕ} (a : Fin n → ℕ) (hp : total a+1<2^n)
    (runs : Fin 2 → ScheduledTapes a hp) :
    denseSlots a hp runs ≤ denseSlotsFactor n*2^budgetBits n := by
  let L := maxLen n
  let S := 2^budgetBits n
  let F := denseLayoutFactor n
  let R := repeatFactor L
  let B := bitExpression n L L
  obtain ⟨num,dims⟩ := visible_dimensions a hp
  have per (i : Fin (visibleDenseKeys a hp).length) :
      let ws := (visibleDenseKeys a hp).get i
      let p := program n ws
      2*bitCap p.1 p.2 + ∑ j, ∑ k, ((runs j i k).map denseLayout).getD 0 ≤ (B+2*R*F)*S := by
    dsimp only
    let ws := (visibleDenseKeys a hp).get i
    obtain ⟨hl,hb⟩ := dims _ (List.get_mem _ i)
    have tickets : 2*bitCap (program n ws).1 (program n ws).2≤B*S :=
      (polynomial_bits n ws).trans (Nat.mul_le_mul_right _ (coefficient_mono n _ _ _ _ hl hb))
    have rr := reps_le n ws hl hb
    have one (j : Fin 2) : (∑ k, ((runs j i k).map denseLayout).getD 0) ≤ R*(F*S) := by
      calc
        _ ≤ ∑ _ : Fin (repetitions n ws), F*S := by
          apply Finset.sum_le_sum
          intro k _
          cases e : runs j i k with
          | none => exact Nat.zero_le _
          | some u => exact dense_layout_bound u hl hb
        _ = repetitions n ws*(F*S) := by simp
        _ ≤ _ := Nat.mul_le_mul_right _ rr
    have both := (Finset.sum_le_sum (s:=Finset.univ) fun j _ => one j)
    simp only [Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul] at both
    exact (Nat.add_le_add tickets both).trans_eq (by ring)
  unfold denseSlots
  calc
    _ ≤ ∑ _ : Fin (visibleDenseKeys a hp).length, (B+2*R*F)*S := Finset.sum_le_sum fun i _ => per i
    _ = (visibleDenseKeys a hp).length*((B+2*R*F)*S) := by simp
    _ ≤ (n+1)*((B+2*R*F)*S) := Nat.mul_le_mul_right _ num
    _ = _ := (Nat.mul_assoc ..).symm

/-- Only measured targets with values in the actual residue type can enter
the recovery loop. Its returned mask pair may trigger a second recovery. -/
abbrev ReadLog (n q : ℕ) (ws os : List ℕ) :=
  Fin (QuantumUniformSolver.guessSchedule (2^block n (ws++os).length)).length → Fin 64 →
    Option (PaperBirthday.FirstDraw (P ws (radius ws.length)) (4000*w ws (radius ws.length)) × Fin q)

def measuredSlots (n q : ℕ) [NeZero q] (ws os : List ℕ) (hd : radius ws.length≤ws.length)
    (log : ReadLog n q ws os) :=
  let d := radius ws.length
  let S := sieveWords (ws.length.choose d).size
  let labels := 4000*w ws d
  let arms := (QuantumUniformSolver.guessSchedule (2^block n (ws++os).length)).length
  let bits := IntegerMeasuredFair.coinBudget ws q d hd (2^block n (ws++os).length)
  32*bits+arms*64*(2*S+4*labels+8)+ ∑ i, ∑ j, ((log i j).map (fun (z : PaperBirthday.FirstDraw (P ws d) (4000*w ws d) × Fin q) =>
    let _ : NeZero (modulus ws z.1.1.val) := ⟨Nat.mul_ne_zero (by omega) ((pr ws _ _ z.1.1.property).ne_zero)⟩
    let _ : NeZero (modulus [] z.1.1.val) := ⟨Nat.mul_ne_zero (by decide) ((pr ws _ _ z.1.1.property).ne_zero)⟩
    2*lowLayout ws os z.1.1.val (w ws d) q z.2.val z.1.2)).getD 0

def measuredFactor {R : Type*} [CommSemiring R] (n : R) :=
  let L := maxLen n
  let sieve := (40*(L+1)+10)*(2^810*(L+1)^2)+5
  (2*n+2)*64*(4*sieve+4*(4000*wLimit L)+8+2*lowLayoutFactor n)

theorem measured_slots_bound (n q : ℕ) [NeZero q] (ws os : List ℕ)
    (hd : radius ws.length≤ws.length) (hq : 0<q)
    (fits : q<2^(ws++os).length) (len : (ws++os).length≤n)
    (split : ws.length=min (ws.length+os.length) (2*budgetBits n))
    (small : (2^(ws.length+os.length))^2 < 256*2^n*(2^budgetBits n)^2)
    (red : ∀x∈ws++os,x<q) (log : ReadLog n q ws os) :
    measuredSlots n q ws os hd log ≤
      (32*IntegerMeasuredFair.coinPolynomial.eval n+measuredFactor n)*2^budgetBits n := by
  let L := maxLen n
  let S := 2^budgetBits n
  let h := ws.length
  let d := radius h
  let labels := 4000*w ws d
  let N := (QuantumUniformSolver.guessSchedule (2^block n (ws++os).length)).length
  let sieve := (40*(L+1)+10)*(2^810*(L+1)^2)+5
  let F := lowLayoutFactor n
  have hs : 1≤S := Nat.one_le_pow _ _ (by decide)
  have inLen : (ws++os).length≤L := len.trans (by dsimp [L,maxLen]; omega)
  have hl : h≤L := by rw [List.length_append] at inLen; dsimp only [h]; omega
  have wsle : ws.sum≤(PaddedDense.padded (ws++os) q).sum := by simp [PaddedDense.padded]
  have D : ws.sum.size≤L := (Nat.size_le_size wsle).trans (IntegerSmallResources.padded_dimensions n q (ws++os) len fits red).2
  have nr : N≤2*n+2 := by
    simp only [N,QuantumUniformSolver.guessSchedule,List.length_map,List.length_range,Nat.log2_two_pow]
    have hh := min_le_left (ws++os).length (2*budgetBits n)
    unfold block; omega
  have within : h≤2*budgetBits n := split.trans_le (min_le_right ..)
  have wr : w ws d≤wLimit L := (ConcretePrimes.cap_in_input_bits ws.sum.size).trans
    (by dsimp only [wLimit]; gcongr)
  have labelsBound : 4*labels+8 ≤ (4*(4000*wLimit L)+8)*S :=
    (Nat.add_le_add_right (Nat.mul_le_mul_left 4 (Nat.mul_le_mul_left 4000 wr)) 8).trans
      (by simpa only [Nat.mul_one] using Nat.mul_le_mul_left (4*(4000*wLimit L)+8) hs)
  have st := ((IntegerHeadline.prime_setup n h 1 within).2 _ (Or.inl rfl)).2
  change _ ≤ (40*(h+1)+10)*(2^810*(h+1)^2*S)+5 at st
  have larger : (40*(h+1)+10)*(2^810*(h+1)^2*S) ≤ (40*(L+1)+10)*(2^810*(L+1)^2*S) := by gcongr
  have sv : sieveWords (h.choose d).size ≤ 2*sieve*S := by
    have u := sieve_work_space (h.choose d).size
    dsimp only [sieve]; nlinarith only [u,st,larger,hs]
  let G (z : PaperBirthday.FirstDraw (P ws d) (4000*w ws d) × Fin q) :=
    let _ : NeZero (modulus ws z.1.1.val) := ⟨Nat.mul_ne_zero (by omega) ((pr ws _ _ z.1.1.property).ne_zero)⟩
    let _ : NeZero (modulus [] z.1.1.val) := ⟨Nat.mul_ne_zero (by decide) ((pr ws _ _ z.1.1.property).ne_zero)⟩
    2*lowLayout ws os z.1.1.val (w ws d) q z.2.val z.1.2
  have per (i : Fin N) : (∑ j, ((log i j).map G).getD 0) ≤ 64*(2*(F*S)) := by
    apply (Finset.sum_le_sum (g:=fun _ : Fin 64 => 2*(F*S)) ?_).trans_eq (by simp)
    intro j _
    cases e : log i j with
    | none => exact Nat.zero_le _
    | some z => exact Nat.mul_le_mul_left 2 (low_layout_bound ws os hq fits len split small red (z.1,z.2.val))
  have all := Finset.sum_le_sum (s:=Finset.univ) fun i _ => per i
  simp only [Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul] at all
  have coin := IntegerMeasuredFair.coins_polynomial n ws os q d (budgetBits n) hd inLen D
  let coinRate := IntegerMeasuredFair.coinPolynomial.eval n
  change IntegerMeasuredFair.coinBudget ws q d hd (2^block n (ws++os).length)≤coinRate at coin
  have coinC : coinRate≤coinRate*S := by simpa only [Nat.mul_one] using Nat.mul_le_mul_left coinRate hs
  have one : 2*sieveWords (h.choose d).size+4*labels+8 ≤ (4*sieve+4*(4000*wLimit L)+8)*S := by
    nlinarith only [sv,labelsBound]
  have pay := Nat.mul_le_mul (Nat.mul_le_mul_right 64 nr) one
  have read := all.trans (Nat.mul_le_mul_right _ nr)
  change 32*IntegerMeasuredFair.coinBudget ws q d hd (2^block n (ws++os).length)+
    N*64*(2*sieveWords (h.choose d).size+4*labels+8)+(∑ i, ∑ j, ((log i j).map G).getD 0) ≤
    (32*coinRate+(2*n+2)*64*(4*sieve+4*(4000*wLimit L)+8+2*F))*S
  nlinarith only [coin.trans coinC,pay,read]

end
end PESS.IntegerPhaseMemory
