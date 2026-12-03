import Historical.IntegerSetupMemory
import Historical.IntegerTimeoutMemory

/-! Uniform classical data reservation for the original integer input.
The schedule charges even buffers of finished attempts simultaneously, so the
peak bound does not assume deallocation between retries. -/
namespace PESS.IntegerPhaseMemory
open IntegerRunResources IntegerHeadlineBudget IntegerHeadlineThreshold IntegerSmallPlan IntegerSmallRun
open IntegerStructure IntegerOrdinaryOverhead Polynomial
open scoped BigOperators
noncomputable section
open Classical
set_option maxRecDepth 7000
set_option maxHeartbeats 1500000
set_option exponentiation.threshold 1024

abbrev AnyMeasuredLog (n : ℕ) := (q : ℕ) → (ws os : List ℕ) → ReadLog n q ws os

def shortVisible {n : ℕ} (a : Fin n → ℕ) (hp : total a+1<2^n) :=
  ∑ i : Fin (visibleDenseKeys a hp).length, 4*shortCells n ((visibleDenseKeys a hp).get i)

private theorem short_visible_bound {n : ℕ} (a : Fin n → ℕ) (hp : total a+1<2^n) :
    shortVisible a hp ≤ (n+1)*(4*shortFactor (maxLen n))*2^budgetBits n := by
  obtain ⟨num,dim⟩ := visible_dimensions a hp
  let B := shortFactor (maxLen n)
  let S := 2^budgetBits n
  have per (i : Fin (visibleDenseKeys a hp).length) : 4*shortCells n ((visibleDenseKeys a hp).get i) ≤ 4*(B*S) :=
    Nat.mul_le_mul_left 4 (short_cells_bound n _ _ (dim _ (List.get_mem _ i)).1 (dim _ (List.get_mem _ i)).2)
  have s := Finset.sum_le_sum (s:=Finset.univ) (fun i _ => per i)
  simp only [Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul] at s
  exact s.trans ((Nat.mul_le_mul_right _ num).trans_eq (by dsimp only [S,B]; ring))

def smallBuffers {n : ℕ} (a : Fin n → ℕ) (hp : total a+1<2^n) (hn : 32≤n) (hs : Small a)
    (log : AnyMeasuredLog n) :=
  let p := make a hp (window_ok a hn hs)
  let _ : NeZero p.key.q := ⟨p.key.positive.ne'⟩
  let xs := ModularOriginalMasks.words p.key.q (fun i => (p.weights i:ℤ))
  let l := xs.take (block n xs.length)
  let r := xs.drop (block n xs.length)
  let hd : radius l.length≤l.length := by have w := (radius_bounds l.length).1; omega
  4*shortCells n xs + measuredSlots n p.key.q l r hd (log p.key.q l r)

private theorem small_buffers_bound {n : ℕ} (a : Fin n → ℕ) (hp : total a+1<2^n) (hn : 32≤n)
    (hs : Small a) (log : AnyMeasuredLog n) :
    smallBuffers a hp hn hs log ≤ (4*shortFactor (maxLen n)+32*IntegerMeasuredFair.coinPolynomial.eval n+
       measuredFactor n)*2^budgetBits n := by
  let p := make a hp (window_ok a hn hs)
  let q := p.key.q
  let _ : NeZero q := ⟨p.key.positive.ne'⟩
  let xs := ModularOriginalMasks.words q (fun i => (p.weights i:ℤ))
  let l := xs.take (block n xs.length)
  let r := xs.drop (block n xs.length)
  have lr : l++r=xs := List.take_append_drop .. 
  obtain ⟨len,fit,_,red⟩ := ModularOriginalMasks.reduced_prefix (fun i => (p.weights i:ℤ)) p.key.positive p.key.fits
  have hlen : xs.length≤n := len.trans p.len
  have span := (IntegerSmallResources.padded_dimensions n q xs hlen fit red).2
  have cmp : xs.sum ≤ (PaddedDense.padded xs q).sum := by simp [PaddedDense.padded]
  have sc := short_cells_bound n xs (maxLen n) (hlen.trans (by dsimp [maxLen]; omega))
    ((Nat.size_le_size cmp).trans span)
  have add : l.length+r.length=xs.length := by simpa only [List.length_append] using congrArg List.length lr
  have split : l.length=min (l.length+r.length) (2*budgetBits n) := by
    rw [add]; exact List.length_take.trans (min_eq_left (min_le_left ..))
  have hd : radius l.length≤l.length := by have z := (radius_bounds l.length).1; omega
  have low := measured_slots_bound n q l r hd p.key.positive (lr ▸ fit) (lr ▸ hlen) split
    (add ▸ IntegerOriginalCosts.scope a hp hn hs) (lr ▸ red) (log q l r)
  change 4*shortCells n xs+measuredSlots n q l r hd (log q l r) ≤ _
  nlinarith only [sc,low]

def originalCells {n : ℕ} (a : Fin n → ℕ) (hp : total a+1<2^n) (runs : Fin 2 → ScheduledTapes a hp)
    (log : AnyMeasuredLog n) :=
  preprocessingCells n+shortVisible a hp+denseSlots a hp runs+timeoutSlots a hp+
    if hn : 32≤n then if hs : Small a then smallBuffers a hp hn hs log else 0 else 0

def storagePolynomial : ℕ[X] :=
  preprocessingCells X + (X+1)*(4*shortFactor (maxLen X))+denseSlotsFactor X+(X+1)*timeoutFactor X+
    (4*shortFactor (maxLen X)+32*IntegerMeasuredFair.coinPolynomial+measuredFactor X)

theorem storage_eval (n : ℕ) :
    storagePolynomial.eval n = preprocessingCells n+(n+1)*(4*shortFactor (maxLen n))+denseSlotsFactor n+(n+1)*timeoutFactor n+
      (4*shortFactor (maxLen n)+32*IntegerMeasuredFair.coinPolynomial.eval n+measuredFactor n) := by
  simp only [storagePolynomial,preprocessingCells,shortFactor,maxLen,denseSlotsFactor,denseLayoutFactor,
    wLimit,tLimit,kLimit,repeatFactor,IntegerDenseFairRun.bitExpression,measuredFactor,lowLayoutFactor,
    IntegerMeasuredSchedule.factor,timeoutFactor,IntegerDenseSetup.factor,eval_add,eval_mul,eval_pow,eval_X,eval_ofNat,eval_natCast,eval_one,Nat.cast_id]

theorem original_cells_bound {n : ℕ} (a : Fin n → ℕ) (hp : total a+1<2^n)
    (runs : Fin 2 → ScheduledTapes a hp) (log : AnyMeasuredLog n) :
    originalCells a hp runs log ≤ storagePolynomial.eval n * 2^budgetBits n := by
  let S := 2^budgetBits n
  let K := 4*shortFactor (maxLen n)+32*IntegerMeasuredFair.coinPolynomial.eval n+measuredFactor n
  have base : preprocessingCells n ≤ preprocessingCells n*S := by
    simpa only [Nat.mul_one] using Nat.mul_le_mul_left (preprocessingCells n) (show 1≤S from Nat.one_le_pow _ _ (by decide))
  have visible := short_visible_bound a hp
  have dense := dense_slots_bound a hp runs
  have tickets := timeout_all a hp
  have low : (if hn : 32≤n then if hs : Small a then smallBuffers a hp hn hs log else 0 else 0) ≤ K*S := by
    split
    next hn => split
               next hs => exact small_buffers_bound a hp hn hs log
               next => exact Nat.zero_le _
    next => exact Nat.zero_le _
  unfold originalCells; rw [storage_eval,add_mul,add_mul,add_mul,add_mul]
  exact Nat.add_le_add (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add base visible) dense) tickets) low

/-- Every linear word address of the simultaneous reservation fits a
polynomial number of classical bits, including every fair-bit array. -/
theorem pointer_width {n : ℕ} (a : Fin n → ℕ) (hp : total a+1<2^n)
    (runs : Fin 2 → ScheduledTapes a hp) (log : AnyMeasuredLog n)
    (ptr : Fin (originalCells a hp runs log)) : ptr.val.size≤storagePolynomial.eval n+n+1 := by
  let P := storagePolynomial.eval n
  have bound := original_cells_bound a hp runs log
  have k : budgetBits n≤n := by unfold budgetBits; omega
  have ptrCap : ptr.val ≤ 2^(P+n) := by
    rw [pow_add]
    exact ptr.isLt.le.trans (bound.trans (Nat.mul_le_mul Nat.lt_two_pow_self.le (Nat.pow_le_pow_right (by decide) k)))
  exact (Nat.size_le_size ptrCap).trans_eq Nat.size_pow

end
end PESS.IntegerPhaseMemory
