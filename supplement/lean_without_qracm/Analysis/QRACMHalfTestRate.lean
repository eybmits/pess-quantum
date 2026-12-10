import Analysis.QRACMHalfTestExecution
import Analysis.FiniteAbelianPolynomial
import Mathlib.Analysis.SpecialFunctions.Pow.Real

/-! The two reached half tests, including their padded witnesses, satisfy
the requested exponent at the actual modulus of the shortest prefix. -/
namespace PESS.QRACMHalfTestRate
open WindowCappedHalfTest WindowCappedTestBudget WindowCappedRelation WindowCappedThirds
open QRACMHalfTestExecution HybridExecution FiniteAbelianPolynomial
noncomputable section

def common (n : ℕ) := 30*(n+1)+(n+1)*armFactor n n+memoryFactor n+bitFactor n n+1

theorem poly : Bounded common := by
  let V := variable_bound
  have W : Bounded (fun n => width n n) := bound_of% 43*V+4*V+120
  have Q : Bounded (fun n => queryFactor n n) :=
    bound_of% 2*(2*V+6)+2*(2*V+3)+52*W+(150*(2*V+4)+30)+524288*W^3+104*W
  have T : Bounded (fun n => timeFactor n n) :=
    bound_of% 200*(V+1)^2*(2*V+1)+64*Q+(10*(V+1)^2+50*(V+1)*(2*V+1)+1)
  have A : Bounded (fun n => armFactor n n) := bound_of% T+18*V+10
  have C : Bounded (fun n => cellFactor n) := bound_of% 2*((2*V+2)+1)+1+2*V+16*(V+1)+20*(V+1)+1
  have M : Bounded memoryFactor := bound_of% C+8*V+1
  have B : Bounded (fun n => bitFactor n n) := bound_of% 2*V+6+(16*(2*V+4)+4)+32768*W^3
  exact bound_of% 30*(V+1)+(V+1)*A+M+B+1

private theorem scale_rate {h ell q : ℕ} (balanced : 2*h≤ell+1) (shortest : 2^ell≤2*q) :
    (scale h:ℝ)≤(4*3^20:ℝ)*(q:ℝ)^((11:ℝ)/40) := by
  have e : 40*(11*h/20)≤11*(ell+1) := by omega
  have er : (40:ℝ)*(↑(11*h/20:ℕ):ℝ)≤11*((ell:ℝ)+1) := by exact_mod_cast e
  have p : (2:ℝ)^(ell+1)≤4*(q:ℝ) := by
    exact_mod_cast (show (2:ℕ)^(ell+1)≤4*q by rw [pow_succ]; omega)
  have step : (2:ℝ)^(11*h/20:ℕ)≤4*(q:ℝ)^((11:ℝ)/40) := calc
    _ = (2:ℝ)^((↑(11*h/20:ℕ)):ℝ) := (Real.rpow_natCast ..).symm
    _ ≤ (2:ℝ)^(11*((ell:ℝ)+1)/40) := Real.rpow_le_rpow_of_exponent_le (by norm_num) (by linarith)
    _ = ((2:ℝ)^(ell+1))^((11:ℝ)/40) := by
      rw [←Real.rpow_natCast (2:ℝ) (ell+1),←Real.rpow_mul (by norm_num)]; push_cast; ring_nf
    _ ≤ (4*(q:ℝ))^((11:ℝ)/40) := Real.rpow_le_rpow (by positivity) p (by norm_num)
    _ ≤ _ := by
      rw [Real.mul_rpow (by norm_num : (0:ℝ)≤4) (by positivity)]
      gcongr
      calc (4:ℝ)^((11:ℝ)/40) ≤ (4:ℝ)^(1:ℝ) := Real.rpow_le_rpow_of_exponent_le (by norm_num) (by norm_num)
           _ = _ := Real.rpow_one 4
  have dy : (scale h:ℝ) ≤ 3^20*(2:ℝ)^(11*h/20:ℕ) := by exact_mod_cast dyadic_scale h
  exact dy.trans ((mul_le_mul_of_nonneg_left step (by positivity)).trans_eq (by ring))

private theorem factors {h b ell : ℕ} (size : h≤ell) (modulus : b≤ell) :
    armFactor h b≤armFactor ell ell ∧ bitFactor h b≤bitFactor ell ell ∧ memoryFactor h≤memoryFactor ell := by
  unfold armFactor timeFactor queryFactor width bitFactor memoryFactor cellFactor
  dsimp only
  constructor
  · gcongr
  constructor
  · unfold width; gcongr
  · gcongr

private theorem component (s : List ℕ) {ell q : ℕ} (len : s.length≤ell) (modulus : q.size≤ell) :
    time s q+(4*ell+1)≤common ell*scale s.length ∧
    cells s ≤common ell*scale s.length ∧ bitFactor s.length q.size≤common ell := by
  have ⟨A,B,M⟩ := factors len modulus
  have S : 1≤scale s.length := Nat.one_le_pow _ _ (by decide)
  have term := Nat.mul_le_mul_right (scale s.length) (Nat.mul_le_mul len A)
  have pad := Nat.mul_le_mul_left (30*(ell+1)) S
  have mem := Nat.mul_le_mul_right (scale s.length) M
  unfold common cells WindowCappedHalfTest.time
  constructor
  · nlinarith only [term,pad,len,Nat.zero_le (memoryFactor ell*scale s.length),Nat.zero_le (bitFactor ell ell*scale s.length),Nat.zero_le (armFactor ell ell*scale s.length),S]
  exact ⟨max_le (by nlinarith only [mem,Nat.zero_le ((30*(ell+1)+(ell+1)*armFactor ell ell+bitFactor ell ell+1)*scale s.length)])
      (by nlinarith only [pad,len,Nat.zero_le (((ell+1)*armFactor ell ell+memoryFactor ell+bitFactor ell ell+1)*scale s.length)]),by omega⟩

/-- On each history of the two tests and their conditional stop, both time
and live cells have the modular rate. Live qubits are polynomial. -/
theorem balanced (l r : List ℕ) (q : ℕ) [NeZero q] (left : l.length≤r.length)
    (right : r.length≤l.length+1) (small : q<2^(l.length+r.length))
    (shortest : 2^(l.length+r.length)≤2*q) (h : (QRACMHalfTestExecution.run l r q).History) :
    let ell := l.length+r.length
    let u := (QRACMHalfTestExecution.run l r q).usage h
    (u.work:ℝ)≤(8*3^20*(common ell:ℝ))*(q:ℝ)^((11:ℝ)/40) ∧
      (u.retainedRecords:ℝ)≤(4*3^20*(common ell:ℝ))*(q:ℝ)^((11:ℝ)/40) ∧
      u.activeBits≤common ell := by
  intro ell u
  have mod : q.size≤ell := Nat.size_le.mpr small
  have L := component l (Nat.le_add_right ..) mod
  have R := component r (Nat.le_add_left ..) mod
  have qL := scale_rate (h:=l.length) (by omega) shortest
  have qR := scale_rate (h:=r.length) (by omega) shortest
  have ws := QRACMHalfTestExecution.work l r q h
  have sp := QRACMHalfTestExecution.space l r q h
  let U := (4*3^20*(common ell:ℝ))*(q:ℝ)^((11:ℝ)/40)
  have mul {m : ℕ} (b : (scale m:ℝ)≤(4*3^20:ℝ)*(q:ℝ)^((11:ℝ)/40)) :
      ((common ell*scale m:ℕ):ℝ)≤U := by
    push_cast; unfold U; exact (mul_le_mul_of_nonneg_left b (by positivity)).trans_eq (by ring)
  have cL := mul qL; have cR := mul qR
  change _ ≤ (time l q:ℝ)+((4*ell+1:ℕ):ℝ)+((time r q:ℝ)+((4*ell+1:ℕ):ℝ)) at ws
  have tl : ((time l q+(4*ell+1):ℕ):ℝ)≤U := (Nat.cast_le.mpr L.1).trans cL
  have tr : ((time r q+(4*ell+1):ℕ):ℝ)≤U := (Nat.cast_le.mpr R.1).trans cR
  simp only [Nat.cast_add] at tl tr
  have cellsL := (Nat.cast_le.mpr L.2.1).trans cL
  have cellsR := (Nat.cast_le.mpr R.2.1).trans cR
  have scratchL : ((4*ell+1:ℕ):ℝ)≤U := (Nat.cast_le.mpr ((Nat.le_add_left ..).trans L.1)).trans cL
  have mem := sp.2
  change u.retainedRecords ≤ max (max (cells l) (cells r)) (4*ell+1) at mem
  have bound : ((max (max (cells l) (cells r)) (4*ell+1):ℕ):ℝ)≤U := by
    simp only [Nat.cast_max]; exact max_le (max_le cellsL cellsR) scratchL
  refine ⟨?_,(Nat.cast_le.mpr mem).trans bound,sp.1.trans (max_le L.2.2 R.2.2)⟩
  change (u.work:ℝ)≤_ at ws
  simp only [Nat.cast_add] at ws
  exact (ws.trans (add_le_add tl tr)).trans_eq (by unfold U; ring)

end
end PESS.QRACMHalfTestRate
