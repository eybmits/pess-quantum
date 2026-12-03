import Historical.IntegerKernelRun

/-! The already costed cubic-root modular solver handles every small-distance
kernel when A ≤ 2^(21 n/32), including nonnegative span error. The resource
statement concerns the modular call on the certified key. -/
namespace PESS.IntegerQRACMSmallModulus
open IntegerStructure IntegerPermutation IntegerKey HybridExecution IntegerKernelRun
open DenseBin DenseAlgorithmLaw PaperModular
set_option maxRecDepth 7000
set_option maxHeartbeats 800000

private theorem divide (n l : ℕ) (width : 32*l≤21*n+128) :
    (l+2)/3 ≤ 7*n/32+3 := by omega

private theorem root (q l : ℕ) (fits : q<2^l) : (q:ℝ)^(1/3:ℝ) ≤ (2:ℝ)^((l+2)/3) := by
  have pow : (q:ℝ) ≤ ((2:ℝ)^((l+2)/3))^3 := by
    rw [←pow_mul]
    exact_mod_cast fits.le.trans (Nat.pow_le_pow_right (by decide) (show l≤(l+2)/3*3 by omega))
  have eq : ((q:ℝ)^(1/3:ℝ))^3=q := by
    rw [←Real.rpow_mul_natCast (by positivity),show (1/3:ℝ)*(3:ℕ)=1 by norm_num,Real.rpow_one]
  exact (pow_le_pow_iff_left₀ (Real.rpow_nonneg (by positivity) _) (by positivity) (by decide : 3≠0)).mp
    (eq.trans_le pow)

def recordFactor (m : ℕ) := m+64*(m+2)+1152921504606846976*2*(PaperWindowDense.W m)^6+
  PaperWindowDense.setup m+6

private theorem records (m S V : ℕ) (hS : S≤V) (hV : 1≤V) :
    m+PaperWindowModular.records m S ≤ recordFactor m*V := by
  let s := 64*(m+2)
  let d := 1152921504606846976*2*(PaperWindowDense.W m)^6
  let u := PaperWindowDense.setup m
  have scale (x : ℕ) : x≤x*V := Nat.le_mul_of_pos_right _ hV
  have a : PaperWindowSmall.records m S≤s*V := by
    unfold PaperWindowSmall.records
    calc
      64*S*(m+2) = s*S := by dsimp [s]; ring
      _ ≤ _ := Nat.mul_le_mul_left _ hS
  have b : PaperWindowDense.records m S≤d*V+u*V := by
    unfold PaperWindowDense.records
    apply Nat.add_le_add _ (scale _)
    calc
      _ = d*S := by dsimp [d]; ring
      _ ≤ _ := Nat.mul_le_mul_left _ hS
  have maxB : max (PaperWindowSmall.records m S) (PaperWindowDense.records m S) ≤ s*V+d*V+u*V := by omega
  change m+(max (PaperWindowSmall.records m S) (PaperWindowDense.records m S)+6) ≤ (m+s+d+u+6)*V
  calc
    _ ≤ m*V+((s*V+d*V+u*V)+6*V) := Nat.add_le_add (scale _) (Nat.add_le_add maxB (scale _))
    _ = _ := by ring

/-- Resource bound of the QRACM modular call, with the collision event
on the original integer indices, for the actual kernel extracted from input. -/
theorem from_input {n : ℕ} (a : Fin n → ℕ) (hp : total a+1<2^n)
    (small : 8*distance (weights (sorted a) n) ≤ (2:ℤ)^n)
    (medium : distance (weights (sorted a) n)^32 ≤ (2:ℤ)^(21*n)) :
    ∃ l≤n, ∃ q : ℕ, 0<q ∧ q<2^l ∧ (2:ℤ)^l<16*distance (weights (sorted a) n) ∧
      let m := prefixLength q
      ∃ output : Pair m → Finset (Fin n) × Finset (Fin n), ∃ E : Execution (Option (Pair m)),
        event a output E ∧ (2:ℝ)/3 ≤ success E.output ∧
        E.WorkBound ((PaperWindowModular.polynomial m:ℝ)*48*(2:ℝ)^(7*n/32)) ∧
        E.SpaceBound (PaperWindowModular.bits m) (recordFactor m*(8*2^(7*n/32))) := by
  obtain ⟨l,hl,q,hq,fit,size,f,_,E,_,_,_,_,_,ev,win,work,mem⟩ := IntegerKernelRun.small_distance a hp small
  have wide : (2:ℤ)^(32*l) ≤ (2:ℤ)^(21*n+128) := calc
    _ = ((2:ℤ)^l)^32 := by rw [←pow_mul,Nat.mul_comm]
    _ ≤ (16*distance (weights (sorted a) n))^32 := pow_le_pow_left₀ (by positivity) size.le _
    _ ≤ (16:ℤ)^32*(2:ℤ)^(21*n) := by rw [mul_pow]; gcongr
    _ = _ := by rw [show (16:ℤ)=2^4 by decide,←pow_mul,show 4*32=128 by decide,←pow_add,Nat.add_comm]
  have width := (pow_le_pow_iff_right₀ (by decide : (1:ℤ)<2)).mp wide
  let m := prefixLength q
  have hm : m≤l := (prefix_bounds hq fit).1
  have hden : 2^((l+2)/3) ≤ 8*2^(7*n/32) := by
    rw [show (8:ℕ)=2^3 by decide,←pow_add,show 3+7*n/32=7*n/32+3 by omega]
    exact Nat.pow_le_pow_right (by decide) (divide n l width)
  have hroot := (root q l fit).trans (by exact_mod_cast hden : (2:ℝ)^((l+2)/3) ≤ 8*(2:ℝ)^(7*n/32))
  have S : PaperWindowModular.budget m≤8*2^(7*n/32) :=
    (Nat.pow_le_pow_right (by decide) (show m/3≤(l+2)/3 by omega)).trans hden
  refine ⟨l,hl,q,hq,fit,size,f,E,ev,win,Execution.workBound_mono E work ?_,?sh⟩
  · calc
      _ ≤ (PaperWindowModular.polynomial m:ℝ)*(6*(8*(2:ℝ)^(7*n/32))) := by gcongr
      _ = _ := by ring
  case sh =>
    have vpos : 1≤8*2^(7*n/32) := Nat.mul_pos (by decide : 0<8) (Nat.pow_pos (by decide : 0<2))
    exact Execution.space_mono E mem le_rfl (records m _ _ S vpos)

end PESS.IntegerQRACMSmallModulus
