import Analysis.CarryDeficit

/-! Counted linear scans on the two visible parameters of the small-distance
integer reduction. Ties in the minimum carry keep the earliest suffix index. -/
namespace PESS.IntegerSmallSelections
open CarryDeficit
structure Scale where
  power : ℤ
  first : Option ℕ
  cost : ℕ

def scale (A : ℤ) : ℕ → Scale
  | 0 => ⟨1,if 8*A≤1 then some 0 else none,4⟩
  | i+1 =>
    let p := scale A i
    let v := 2*p.power
    ⟨v,p.first.orElse (fun _ => if 8*A≤v then some (i+1) else none),p.cost+6⟩

theorem scale_power (A : ℤ) (i : ℕ) : (scale A i).power=2^i := by
  induction i with
  | zero => rfl
  | succ i ih => simp [scale,ih,pow_succ,mul_comm]

theorem scale_cost (A : ℤ) (i : ℕ) : (scale A i).cost=6*i+4 := by
  induction i with
  | zero => rfl
  | succ i ih => simp only [scale,ih]; omega

private theorem not_reached (A : ℤ) (i : ℕ) (h : (2:ℤ)^i<8*A) : (scale A i).first=none := by
  induction i with
  | zero => simp [scale,show ¬8*A≤1 by simpa using not_le.mpr h]
  | succ i ih =>
    have hi := (pow_le_pow_right₀ (by decide : (1:ℤ)≤2) (Nat.le_succ i)).trans_lt h
    simp only [scale,scale_power,ih hi,Option.orElse_none]
    exact ite_eq_right (by simpa only [←pow_succ'] using not_le.mpr h)

theorem scale_select (A : ℤ) (i : ℕ) (h : 8*A≤(2:ℤ)^i) :
    (scale A i).first=some (Nat.find (show ∃ j : ℕ,8*A≤(2:ℤ)^j from ⟨i,h⟩)) := by
  induction i with
  | zero =>
    simp only [pow_zero] at h
    have hf : Nat.find (show ∃ j : ℕ, 8*A ≤ (2:ℤ)^j from ⟨0,by simpa using h⟩) ≤ 0 :=
      Nat.find_min' _ (by simpa using h)
    simp [scale,h,Nat.eq_zero_of_le_zero hf]
  | succ i ih =>
    by_cases old : 8*A≤(2:ℤ)^i
    · simp only [scale,ih old,Option.orElse_some]
    · have past := not_reached A i (lt_of_not_ge old)
      simp only [scale,scale_power,past,Option.orElse_none]
      rw [ite_eq_left (by simpa only [pow_succ'] using h)]
      apply congrArg some
      symm
      apply (Nat.find_eq_iff _).mpr
      refine ⟨h,fun j hj hit => old (hit.trans ?_)⟩
      exact pow_le_pow_right₀ (by decide) (by omega)

structure Minimum where
  prefixSum : ℤ
  value : ℤ
  atIndex : ℕ
  cost : ℕ

def minimum (w : ℕ → ℕ) : ℕ → Minimum
  | 0 => ⟨0,0,0,2⟩
  | i+1 =>
    let p := minimum w i
    let x : ℤ := w i
    let v := x-p.prefixSum
    let better := i=0 ∨ v<p.value
    ⟨p.prefixSum+x, if better then v else p.value,
      if better then i else p.atIndex, p.cost+9⟩

theorem minimum_cost (w : ℕ → ℕ) (k : ℕ) : (minimum w k).cost=9*k+2 := by
  induction k with
  | zero => rfl
  | succ k ih => dsimp only [minimum]; rw [ih]; omega

theorem minimum_sum (w : ℕ → ℕ) (k : ℕ) : (minimum w k).prefixSum=partialWeight w k := by
  induction k with
  | zero => simp [minimum,partialWeight]
  | succ k ih => simp only [minimum,ih,partialWeight,Finset.sum_range_succ]

private theorem earliest (w : ℕ → ℕ) (k : ℕ) (hk : 0<k) :
    let r := minimum w k
    r.atIndex<k ∧ carry w r.atIndex=r.value ∧ ∀ j<k, r.value ≤ carry w j ∧
      (carry w j=r.value → r.atIndex≤j) := by
  induction k with
  | zero => omega
  | succ i ih =>
    dsimp only
    by_cases zero : i=0
    · subst i
      have hv : carry w 0 = w 0 := by simp [carry,partialWeight]
      simp only [minimum,sub_zero,true_or,ite_true]
      refine ⟨by decide,hv,?_⟩
      intro j hj
      have e : j=0 := by omega
      simp [e,hv]
    · obtain ⟨idx,chosen,prior⟩ := ih (Nat.pos_of_ne_zero zero)
      dsimp only [minimum]
      rw [minimum_sum]
      change (if i=0 ∨ carry w i<(minimum w i).value then i else (minimum w i).atIndex)<i+1 ∧ _
      by_cases improve : carry w i < (minimum w i).value
      · simp only [←show carry w i=(w i:ℤ)-partialWeight w i from rfl,improve,or_true,ite_true]
        refine ⟨by omega,trivial,?_⟩
        intro j hj
        by_cases eq : j=i
        · simp [eq]
        · have h := (prior j (by omega)).1
          exact ⟨improve.le.trans h,fun e => by omega⟩
      · simp only [←show carry w i=(w i:ℤ)-partialWeight w i from rfl,zero,improve,false_or,ite_false]
        refine ⟨by omega,chosen,?_⟩
        intro j hj
        by_cases eq : j=i
        · subst j; exact ⟨le_of_not_gt improve,fun _ => idx.le⟩
        · exact prior j (by omega)

theorem minimum_select (w : ℕ → ℕ) (k : ℕ) (hk : 0<k) :
    (minimum w k).value=minCarry w k hk ∧
    (minimum w k).atIndex=Nat.find (minCarry_spec w k hk).1 := by
  obtain ⟨bound,achieved,low⟩ := earliest w k hk
  obtain ⟨⟨j,hj,eq⟩,best⟩ := minCarry_spec w k hk
  have hmin := (low j hj).1
  have my := best _ bound
  have deq : (minimum w k).value=minCarry w k hk := by omega
  refine ⟨deq,le_antisymm ?_ (Nat.find_min' _ ⟨bound,achieved.trans deq⟩)⟩
  have q := Nat.find_spec (minCarry_spec w k hk).1
  exact (low _ q.1).2 (q.2.trans deq.symm)

end PESS.IntegerSmallSelections
