import Analysis.QRACMConcreteSearchCaps
import Analysis.QRACMFarBudget

/-! The two measured far-branch queries use the same (11n/50) exponential
factor as their tenth-radius table preparation. These are round counts. -/
namespace PESS.QRACMFarSearchWork

open QRACMConcreteSearchCaps QRACMConcreteDraw QRACMConcreteTable QRACMConcretePolynomialDraw
open QRACMDraw PESSProof.Dictionary QRACMFarBudget

noncomputable section

private theorem sqrt_radius (h : ℕ) :
    Real.sqrt ((2:ℝ)^(h/10:ℕ)) ≤ (2:ℝ)^((h:ℝ)/20) := by
  have rounding : ((h/10:ℕ):ℝ)*10≤h := by exact_mod_cast Nat.div_mul_le_self h 10
  rw [Real.sqrt_eq_rpow, ← Real.rpow_natCast, ← Real.rpow_mul (by norm_num : (0:ℝ)≤2)]
  apply Real.rpow_le_rpow_of_exponent_le (by norm_num)
  linarith

private theorem sqrt_le_self_of_one {x : ℝ} (one : 1≤x) : Real.sqrt x≤x := by
  have z : 0≤x := by linarith
  calc
    _ ≤ Real.sqrt (x*x) := Real.sqrt_le_sqrt (by nlinarith only [one,z])
    _ = _ := by rw [Real.sqrt_mul_self z]

/-- At the far parameters, the sum of the actual direct, aggregate short
and final partner round caps has explicit polynomial overhead. -/
theorem round_exponent (ws os : List ℕ) (n ζ Δ : ℕ)
    (len : ws.length=block n)
    (ok : balancedTest ws (ws.length/10)=none)
    (population : 2^(4*(n/5))≤Population ws os)
    (surplus : (Population ws os)^2≤Δ*(ζ*2^n))
    (cutoff : 32*(4096*(overhead ws os)^2)*ζ≤2^(n/5)) :
    let M := Population ws os
    let B := (concrete ws os (ws.length/10) (Nat.div_le_self _ _) ok).addressSize
    let K := BlockSize ws
    let P := overhead ws os
    let χ := 4096*P^2
    let T := draws χ ζ n
    (directCap M B K Δ + T*shortDrawCap (2^(ws.length/10)) + partnerCap B T M P Δ : ℕ) ≤
      ((32*(P:ℝ)+4)*(16*χ*ζ)+256*(P:ℝ)^3+8)*2^(11*(n:ℝ)/50) := by
  dsimp only
  let M := Population ws os
  let B := (concrete ws os (ws.length/10) (Nat.div_le_self _ _) ok).addressSize
  let K := BlockSize ws
  let P := overhead ws os
  let χ := 4096*P^2
  let T := draws χ ζ n
  let R : ℕ := 2^(ws.length/10)
  let E := (2:ℝ)^(11*(n:ℝ)/50)
  have hP : (0:ℕ)<P := by dsimp [P,overhead]; positivity
  have hχ : (0:ℕ)<χ := by dsimp [χ]; positivity
  have hM : (0:ℕ)<M := by dsimp [M,Population]; positivity
  have pos : 0<Δ*(ζ*2^n) := lt_of_lt_of_le (by positivity) surplus
  have hΔ : 0<Δ := by by_contra! h; simp [show Δ=0 by omega] at pos
  have hζ : 0<ζ := by by_contra! h; simp [show ζ=0 by omega] at pos
  have hT : 0<T := by dsimp [T,draws]; positivity
  obtain ⟨direct,short,partner⟩ := cap_bounds ws os _ (Nat.div_le_self _ _) ok T Δ hT hΔ
  change (directCap M B K Δ:ℝ)≤4*Real.sqrt (8*(P:ℝ)*R)*M/Δ+4 at direct
  change ((T*shortDrawCap R:ℕ):ℝ)≤4*Real.sqrt R*T at short
  change (partnerCap B T M P Δ:ℝ)≤256*Real.sqrt ((P:ℝ)^3*R)*M/
    Real.sqrt ((K:ℝ)*T*Δ)+4 at partner
  have sizes := draw_bounds hχ hM population surplus cutoff
  have hdirect : (M:ℝ)/Δ≤T := by
    refine (div_le_iff₀ (by exact_mod_cast hΔ)).2 ?_
    have one : 1≤χ := hχ
    have mul := (Nat.mul_le_mul_right M one).trans sizes.1
    norm_num only [one_mul] at mul
    exact_mod_cast mul
  have hsqrt : Real.sqrt (R:ℝ)≤2^((block n:ℝ)/20) := by
    dsimp [R]
    push_cast
    rw [← len]
    exact sqrt_radius _
  have exponent := exponent_bounds χ ζ n
  have hdraw : Real.sqrt R*T≤(16*χ*ζ:ℝ)*E :=
    (mul_le_mul_of_nonneg_right hsqrt (by positivity)).trans exponent.2.1
  have Kval : K=2^block n := by dsimp [K,BlockSize]; rw [len]
  have hpartner : Real.sqrt R * ((M:ℝ)/Real.sqrt ((K:ℝ)*T*Δ))≤E := by
    refine (mul_le_mul_of_nonneg_right hsqrt (by positivity)).trans ?_
    rw [show (K:ℝ) = (2:ℝ)^block n by exact_mod_cast Kval]
    exact partner_exponent hχ hM population surplus cutoff
  have hPreal : (1:ℝ)≤P := by exact_mod_cast hP
  have hroot₁ : Real.sqrt (8*(P:ℝ)*R)≤8*P*Real.sqrt R := by
    rw [Real.sqrt_mul (by positivity)]
    exact mul_le_mul_of_nonneg_right (sqrt_le_self_of_one (by linarith)) (by positivity)
  have hroot₃ : Real.sqrt ((P:ℝ)^3*R)≤(P:ℝ)^3*Real.sqrt R := by
    rw [Real.sqrt_mul (by positivity)]
    exact mul_le_mul_of_nonneg_right (sqrt_le_self_of_one (one_le_pow₀ hPreal)) (by positivity)
  have ds : 4*Real.sqrt (8*(P:ℝ)*R)*(M/Δ)≤32*P*((16*χ*ζ:ℝ)*E) := calc
    _ ≤ 4*(8*P*Real.sqrt R)*T := by gcongr
    _ = 32*P*(Real.sqrt R*T) := by ring
    _ ≤ _ := by gcongr
  have ss : 4*Real.sqrt R*T≤4*((16*χ*ζ:ℝ)*E) := by linarith only [hdraw]
  have ps : 256*Real.sqrt ((P:ℝ)^3*R)*M/Real.sqrt ((K:ℝ)*T*Δ)≤256*(P:ℝ)^3*E := calc
    _ = 256*Real.sqrt ((P:ℝ)^3*R)*((M:ℝ)/Real.sqrt ((K:ℝ)*T*Δ)) := by ring
    _ ≤ 256*((P:ℝ)^3*Real.sqrt R)*((M:ℝ)/Real.sqrt ((K:ℝ)*T*Δ)) := by gcongr
    _ = 256*(P:ℝ)^3*(Real.sqrt R*((M:ℝ)/Real.sqrt ((K:ℝ)*T*Δ))) := by ring
    _ ≤ _ := by gcongr
  have one : 1≤E := Real.one_le_rpow (by norm_num) (by positivity)
  change ((directCap M B K Δ + T*shortDrawCap R + partnerCap B T M P Δ : ℕ):ℝ)≤
    ((32*(P:ℝ)+4)*(16*χ*ζ)+256*(P:ℝ)^3+8)*E
  push_cast only [Nat.cast_add]
  have fixdirect : 4*Real.sqrt (8*(P:ℝ)*R)*(M/Δ)+4 =
    4*Real.sqrt (8*(P:ℝ)*R)*M/Δ+4 := by ring
  rw [← fixdirect] at direct
  nlinarith only [direct,short,partner,ds,ss,ps,one]

end
end PESS.QRACMFarSearchWork
