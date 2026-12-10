import Analysis.QRACMConcreteSurplusDraw

/-! Caps actually supplied to the measured searches of the concrete draw.
These bounds count amplification rounds. The deterministic work to prepare
the tables and the gate decomposition of their readers are separate. -/
namespace PESS.QRACMConcreteSearchCaps

open QRACMDraw QRACMConcreteTable QRACMConcreteDraw QRACMConcretePolynomialDraw
open PESSProof.Dictionary SearchBudget

noncomputable section

def partnerCap (B T M P Δ : ℕ) := rationalCap B (T*Δ) (4096*P^2*M)

theorem partnerCap_bound (M B K T Δ R P : ℕ) (hK : 0<K) (hT : 0<T) (hΔ : 0<Δ)
    (hB : (B:ℝ)≤P*R*M/K) :
    (partnerCap B T M P Δ:ℝ) ≤
      256*Real.sqrt ((P:ℝ)^3*R)*M/Real.sqrt ((K:ℝ)*T*Δ)+4 := by
  have Kpos : (0:ℝ)<K := by exact_mod_cast hK
  have Tpos : (0:ℝ)<T := by exact_mod_cast hT
  have Δpos : (0:ℝ)<Δ := by exact_mod_cast hΔ
  have h := rationalCap_upper B (T*Δ) (4096*P^2*M) (by positivity)
  simp only [Nat.cast_mul,Nat.cast_ofNat,Nat.cast_pow] at h
  have prod := (le_div_iff₀ Kpos).mp hB
  have inside :
      (B:ℝ)*(4096*(P:ℝ)^2*M)/((T:ℝ)*Δ) ≤
        (4096*(P:ℝ)^3*R*(M:ℝ)^2)/((K:ℝ)*T*Δ) := by
    apply (div_le_div_iff₀ (by positivity) (by positivity)).2
    have mul := mul_le_mul_of_nonneg_right prod
      (show (0:ℝ)≤4096*(P:ℝ)^2*M*T*Δ by positivity)
    convert mul using 1 <;> ring
  have root : Real.sqrt (4096*(P:ℝ)^3*R*(M:ℝ)^2) =
      64*Real.sqrt ((P:ℝ)^3*R)*M := by
    rw [show (4096:ℝ)*(P:ℝ)^3*R*(M:ℝ)^2 = 4096*(((P:ℝ)^3*R)*(M:ℝ)^2) by ring]
    rw [Real.sqrt_mul (by positivity),Real.sqrt_mul (by positivity),Real.sqrt_sq_eq_abs,
      abs_of_nonneg (by positivity)]
    norm_num
    ring
  have scale := Real.sqrt_le_sqrt inside
  rw [Real.sqrt_div (x := 4096*(P:ℝ)^3*R*(M:ℝ)^2) (by positivity),root] at scale
  change _ ≤ _ at h
  rw [partnerCap]
  apply h.trans
  calc
    _ ≤ 4*(64*Real.sqrt ((P:ℝ)^3*R)*M/Real.sqrt ((K:ℝ)*T*Δ))+4 :=
      add_le_add (mul_le_mul_of_nonneg_left scale (by norm_num : (0:ℝ)≤4)) (le_refl _)
    _ = _ := by ring

variable (ws os : List ℕ) (d : ℕ) (hd : d≤ws.length) (ok : balancedTest ws d=none)

private theorem full_address_bound :
    ((concrete ws os d hd ok).addressSize:ℝ) ≤
      (overhead ws os:ℝ)*(2:ℝ)^d*Population ws os/BlockSize ws := by
  have addr := ConcreteDense.address_bound ws os d (inputWidth ws os) (bitWidth ws os) d
    hd ok (Nat.le_add_right ..) (Nat.size_le_size (Nat.le_add_right ..)) le_rfl
  have loss : ConcreteDense.addressLoss (inputWidth ws os) (bitWidth ws os) d ≤
      overhead ws os * 2^d := by
    unfold ConcreteDense.addressLoss
    apply Nat.mul_le_mul_right
    dsimp [overhead]
    omega
  apply (le_div_iff₀ (by unfold BlockSize; positivity)).2
  exact_mod_cast addr.trans (Nat.mul_le_mul_right _ loss)

/-- Explicit reference caps for direct search, all short draws, and the final
partner search, in terms of the concrete table's input dimensions. -/
theorem cap_bounds (T Δ : ℕ) (hT : 0<T) (hΔ : 0<Δ) :
    let M := Population ws os
    let B := (concrete ws os d hd ok).addressSize
    let K := BlockSize ws
    let P := overhead ws os
    let R : ℕ := 2^d
    (directCap M B K Δ:ℝ) ≤ 4*Real.sqrt (8*(P:ℝ)*R)*M/Δ+4 ∧
    (T*shortDrawCap R:ℕ) ≤ 4*Real.sqrt R*T ∧
    (partnerCap B T M P Δ:ℝ) ≤ 256*Real.sqrt ((P:ℝ)^3*R)*M/
      Real.sqrt ((K:ℝ)*T*Δ)+4 := by
  dsimp only
  have hK : 0<BlockSize ws := by unfold BlockSize; positivity
  have hB := full_address_bound ws os d hd ok
  have hBR : ((concrete ws os d hd ok).addressSize:ℝ) ≤
      (overhead ws os:ℝ)*((2^d:ℕ):ℝ)*Population ws os/BlockSize ws := by
    simpa only [Nat.cast_pow,Nat.cast_ofNat] using hB
  refine ⟨directCap_table _ _ _ _ _ _ (by positivity) hK hΔ hBR,?_ ,
    partnerCap_bound _ _ _ _ _ _ _ hK hT hΔ hBR⟩
  have lower : (1:ℝ)≤Real.sqrt ((2^d:ℕ):ℝ) := by
    rw [← Real.sqrt_one]
    apply Real.sqrt_le_sqrt
    exact_mod_cast (Nat.one_le_pow d 2 (by decide))
  push_cast
  push_cast at lower
  have hc := shortDrawCap_le (2^d)
  push_cast at hc
  have hi : (shortDrawCap (2^d):ℝ) ≤ 4*Real.sqrt ((2:ℝ)^d) := by linarith
  calc
    _ ≤ (T:ℝ)*(4*Real.sqrt ((2:ℝ)^d)) := mul_le_mul_of_nonneg_left hi (by positivity)
    _ = _ := by ring

end
end PESS.QRACMConcreteSearchCaps
