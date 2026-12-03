import Historical.IntegerDenseFairBudget

/-! The required rank widths and the logarithmic timeout factor are polynomial
in the size parameters. The only exponential in the random bit bound is the
original n-dependent integer solver budget. -/
namespace PESS.IntegerDenseFairRun
open IntegerFairProgram IntegerDenseRun IntegerHeadlineThreshold IntegerHeadlineBudget
open ConcreteDense ConcreteDictionary ResidueFamily DenseAlgorithmRejection
noncomputable section

private def addrCoeff (m D : ℕ) := 32000*(ConcreteDense.width m D)^2*bucketCap m D
private def widthCoeff (m D : ℕ) := addrCoeff m D + 7*m+25

private theorem card_below (s : Finset ℕ) (b : ℕ) (h : ∀ x∈s,x≤b) : s.card≤b+1 := by
  apply (Finset.card_le_card (t:=Finset.range (b+1)) (fun x hx => Finset.mem_range.mpr (by have := h _ hx; omega))).trans
  simp

private theorem kernel_width (n : ℕ) (ws : List ℕ) (t : Tested n ws) (i : Tag n ws) :
    armWidth (params n ws t i) ≤ widthCoeff ws.length ws.sum.size := by
  let l := ws.take i.val
  let r := ws.drop i.val
  let m := ws.length
  let D := ws.sum.size
  let C := params n ws t i
  let h := l.length
  let d := IntegerHeadlineDense.radii n ws i
  have hl : l.length ≤ m := by simp [l,m]
  have hsum : l.sum ≤ ws.sum := by
    have eq := congrArg List.sum (List.take_append_drop i.val ws)
    rw [List.sum_append] at eq
    dsimp only [l]; omega
  have hD : l.sum.size ≤ D := Nat.size_le_size hsum
  have hh : d≤h := IntegerDenseRun.valid n ws i
  have sizes : l.length+r.length=m := by simpa only [List.length_append] using congrArg List.length (List.take_append_drop i.val ws)
  have extent : C.cap = 2^(h+2) := by change 4*2^h=2^(h+2); rw [pow_add]; ring
  have powlt (v : ℕ) : 2^v+1 < 2^(v+2) := by
    rw [pow_add]
    have pos : 0<2^v := by positivity
    omega
  have pool {X Y : Finset ℕ} (isP : ∀p∈X,p.Prime) (isR : ∀r∈Y,r.Prime) (exist : Y.Nonempty)
      (bound : ∀p∈X,∀r∈Y,p*r≤C.cap) : (∀p∈X,p≤C.cap) ∧ X.card.size≤h+4 := by
    obtain ⟨r,hr⟩ := exist
    have hr' := (isR _ hr).pos
    have lim (p : ℕ) (hp : p∈X) : p≤C.cap := (Nat.le_mul_of_pos_right _ hr').trans (bound _ hp _ hr)
    refine ⟨lim,Nat.size_le.mpr ?_⟩
    have cc := card_below X _ lim
    rw [extent] at cc
    exact cc.trans_lt (by simpa only [Nat.add_assoc] using powlt (h+2))
  obtain ⟨pind,pc⟩ := pool C.primeP C.primeR C.nonemptyR C.upper
  have rc := (pool C.primeR C.primeP C.nonemptyP (fun r hr p hp => Nat.mul_comm p r ▸ C.upper p hp r hr)).2
  have capSize : C.cap.size=h+3 := by rw [extent,Nat.size_pow]
  have primary : C.P.sup Nat.size ≤ h+3 := Finset.sup_le fun p hp => (Nat.size_le_size (pind _ hp)).trans_eq capSize
  have a := address_bound l r d m D d hh (t i) hl hD le_rfl
  have least : C.addressSize ≤ C.addressSize*2^h := Nat.le_mul_of_pos_right _ (by positivity)
  have upper : C.addressSize ≤ addrCoeff m D*2^d*2^m := by
    dsimp only [addrCoeff]
    apply least.trans
    change (ConcreteDictionary.make l r d hh (t i)).addressSize * 2^l.length ≤ _
    simpa only [sizes,addressLoss] using a
  have d' : d≤m := hh.trans hl
  have extra : C.addressSize ≤ 2^(addrCoeff m D+2*m) := by
    rw [show addrCoeff m D+2*m=addrCoeff m D+m+m by omega,pow_add,pow_add]
    exact upper.trans (Nat.mul_le_mul_right _ (Nat.mul_le_mul Nat.lt_two_pow_self.le
      (Nat.pow_le_pow_right (by decide) d')))
  have ads := (Nat.size_le_size extra).trans_eq Nat.size_pow
  change 1+C.P.card.size+C.R.card.size+C.P.sup Nat.size+C.cap.size+C.addressSize.size≤widthCoeff m D
  unfold widthCoeff
  omega

theorem all_widths (n : ℕ) (ws : List ℕ) (t : Tested n ws) :
    width n ws t ≤ widthCoeff ws.length ws.sum.size+ws.length+3 := by
  have mx := Finset.sup_le (s:=Finset.univ) (f:=fun i : Tag n ws => armWidth (params n ws t i))
    (fun i _ => kernel_width n ws t i)
  have hh : block n ws.length ≤ ws.length := min_le_left ..
  have bit : (block n ws.length+1).size ≤ block n ws.length+1 := Nat.size_le.mpr Nat.lt_two_pow_self
  unfold width; omega

def sampleCoeff (n m D : ℕ) :=
  4*80*32000*(ConcreteDense.width m D)^2*bucketCap m D*(m+1)*(64*(2*n+1)^2)
def callCoeff (n m D : ℕ) :=
  (2*(100*(1+hashLoss m D)*(m+1)))*
    (2*(sampleCoeff n m D+1)+4000*ConcreteDense.width m D+4)

theorem original_depth (n : ℕ) (ws : List ℕ) :
    (program n ws).1 ≤ callCoeff n ws.length ws.sum.size * 2^budgetBits n := by
  change repeatDepth (slotBudget n ws+1) (repetitions n ws)≤_
  unfold slotBudget
  -- the slot budget is independent of the short-relation test
  have pos : 1≤2^budgetBits n := Nat.one_le_pow _ _ (by decide)
  let m := ws.length
  let D := ws.sum.size
  let S := 2^budgetBits n
  let U := ConcreteDense.width m D
  have dc : draws n ws ≤ (sampleCoeff n m D+1)*S := by
    have h := IntegerHeadlineDense.draw_cap n m D
    change _ ≤ sampleCoeff n m D*S+1 at h
    exact h.trans (by rw [Nat.add_mul,one_mul]; omega)
  have hu : 4000*U+4 ≤ (4000*U+4)*S := by simpa using Nat.mul_le_mul_left (4000*U+4) pos
  have depth : 2*draws n ws+4000*U+3+1 ≤ (2*(sampleCoeff n m D+1)+4000*U+4)*S := by
    calc
      _ ≤ 2*((sampleCoeff n m D+1)*S)+(4000*U+4) := by omega
      _ ≤ 2*((sampleCoeff n m D+1)*S)+(4000*U+4)*S := Nat.add_le_add_left hu _
      _ = _ := by ring
  have hh : block n m≤m := min_le_left ..
  have reps : repetitions n ws ≤ 2*(100*(1+hashLoss m D)*(m+1)) := by
    dsimp only [repetitions]
    gcongr
  rw [repeat_count,Nat.mul_comm]
  exact (Nat.mul_le_mul reps depth).trans_eq (by simp only [callCoeff,m,D,S,U,Nat.mul_assoc])

theorem original_width (n : ℕ) (ws : List ℕ) :
    programWidth n ws ≤ widthCoeff ws.length ws.sum.size+ws.length+3 := by
  unfold programWidth
  split
  next => omega
  next => exact all_widths .. 

def bitCoefficient (n m D : ℕ) :=
  let c := callCoeff n m D
  2*c*(4*(c+n+8)*(widthCoeff m D+m+3))

theorem reservation_bound (n : ℕ) (ws : List ℕ) :
    let p := program n ws
    2*p.1*(rejectionCap p.1*programWidth n ws) ≤ bitCoefficient n ws.length ws.sum.size*2^budgetBits n := by
  let d := (program n ws).1
  let w := programWidth n ws
  let m := ws.length
  let D := ws.sum.size
  let c := callCoeff n m D
  let S := 2^budgetBits n
  have hd : d≤c*S := original_depth n ws
  have hw : w≤widthCoeff m D+m+3 := original_width n ws
  have hk : budgetBits n ≤n := by unfold budgetBits; omega
  have lim : d+1<2^(c+n+3) := by
    have hc : c≤2^c := Nat.lt_two_pow_self.le
    have hn : S≤2^n := Nat.pow_le_pow_right (by decide) hk
    have := hd.trans (Nat.mul_le_mul hc hn)
    rw [pow_add,pow_add]
    have hn' : 0<2^n := by positivity
    have hc' : 0<2^c := by positivity
    nlinarith
  have ht : rejectionCap d ≤ 4*(c+n+8) := by
    have bits := Nat.size_le.mpr lim
    unfold rejectionCap
    omega
  change 2*d*(rejectionCap d*w) ≤ bitCoefficient n m D*S
  apply (Nat.mul_le_mul (Nat.mul_le_mul_left 2 hd) (Nat.mul_le_mul ht hw)).trans_eq
  unfold bitCoefficient
  dsimp only [c]
  ring

theorem polynomial_bits (n : ℕ) (ws : List ℕ) :
    let p := program n ws
    2*bitCap p.1 p.2 ≤ bitCoefficient n ws.length ws.sum.size*2^budgetBits n :=
  (full_bits n ws).trans (reservation_bound n ws)

theorem coefficient_mono (n m D u v : ℕ) (hm : m≤u) (hD : D≤v) :
    bitCoefficient n m D ≤ bitCoefficient n u v := by
  dsimp only [bitCoefficient,callCoeff,sampleCoeff,hashLoss,widthCoeff,addrCoeff,bucketCap,ConcreteDense.width]
  gcongr

def bitExpression {R : Type*} [CommSemiring R] (n m D : R) : R :=
  let w := 1000*(1+3*(m+1)*D)
  let bc := 1+1000*(16*w)*(3*(m+1))*D
  let h := 18*(m+1)^2*D^2
  let s := 4*80*32000*w^2*bc*(m+1)*(64*(2*n+1)^2)
  let c := (2*(100*(1+h)*(m+1)))*(2*(s+1)+4000*w+4)
  let W := 32000*w^2*bc+7*m+25
  2*c*(4*(c+n+8)*(W+m+3))

theorem expression_eq (n m D : ℕ) : bitExpression n m D = bitCoefficient n m D := rfl

end
end PESS.IntegerDenseFairRun
