import Analysis.FiniteAbelianSubmission

/-! Polynomiality of the explicit native gate and register bounds and the
statement for a public real scale, using its integer part. -/
namespace PESS.FiniteAbelianSubmission
open scoped BigOperators
open FiniteAbelianCoefficients FiniteAbelianPolynomial FiniteAbelianResourceSize FiniteAbelianCircuitWidths
open FiniteAbelianLoaderCost FiniteAbelianCircuitSampler
noncomputable section
set_option maxHeartbeats 3000000
set_option maxRecDepth 8192

private theorem loader_polynomials : Bounded FiniteAbelianLoaderCost.events ∧ Bounded FiniteAbelianLoaderCost.qubits := by
  have t : Bounded (fun n => timeParameter (n+25) n) := by exact bound_of% (variable_bound+25+5*variable_bound+70)
  have r : Bounded (fun n => rootWidth n (timeParameter (n+25) n)) := by exact bound_of% (3*variable_bound+6+32*(13*t^2+variable_bound+6)*t^3+1)
  have p : Bounded (fun n => prodWidth n (timeParameter (n+25) n)) := by exact bound_of% (variable_bound*(r+t+3)+3)
  have a : Bounded (fun n => avgWidth n (timeParameter (n+25) n)) := by exact bound_of% (variable_bound+3+variable_bound*(p+1)+3)
  have c : Bounded (fun n => coefficientWidth n (timeParameter (n+25) n)) := by exact bound_of% (variable_bound+2+variable_bound*(a+t+3)+3)
  have e : Bounded entryBits := by exact bound_of% (c+3*variable_bound+20)
  have aw : Bounded (fun n => NumericSafeTrace.angleWidth (n+25) (entryBits n)) := by
    exact bound_of% (2*e+2*(variable_bound+25)+4+((e+2*(variable_bound+25)+2)*(variable_bound+25)^2+3+(variable_bound+25)+2))
  have nw : Bounded nativeWidth := by exact bound_of% (6*variable_bound+40+2*e+aw+(variable_bound+25)+6)
  have i : Bounded instructions := by exact bound_of% (4*variable_bound+8+20*variable_bound+variable_bound*(variable_bound*(16+300*(variable_bound+25+5*variable_bound+70)^2)+3+12)+2*(variable_bound+25)^2+32*(variable_bound+25)+100)
  have g : Bounded graphSize := by exact bound_of% (nw+1+559*(nw+1)^2*i)
  constructor
  · exact bound_of% (12*g+2*(variable_bound+30))
  · exact bound_of% (nw+3*g+(variable_bound+30))

theorem polynomial_resources : Bounded gatePolynomial ∧ Bounded qubitPolynomial := by
  obtain ⟨levents,lbits⟩ := loader_polynomials
  have t : Bounded common := by exact bound_of% (3*variable_bound+35)
  have node : Bounded (fun L => nodes (common L)) := by exact bound_of% ((t+1)*t+1+559*(t+1)^2*(3*t+5))
  have rg : Bounded (fun L => radixGateBound (common L)) := by exact bound_of% ((t+1)*(12*node+2*t))
  have rb : Bounded (fun L => radixBitBound (common L)) := by exact bound_of% ((t+1)*((t+1)*t+3*node+t)+(t+1)*t)
  have ug : Bounded (fun L => FiniteAbelianUniformExecution.gateBound (common L)) := by exact bound_of% (3*(t+2*(12*((t+1)+1+86*((t+1)+1)^2)+2)+8)+120*(t+1)+30)
  have ub : Bounded (fun L => FiniteAbelianUniformExecution.bitBound (common L)) := by exact bound_of% ((t+1)+3*((t+1)+1+86*((t+1)+1)^2)+2+(t+1)+16*(t+1)+4)
  have mg : Bounded (fun L => FiniteAbelianReadout.gateBound (common L) (common L)) := by exact bound_of% (t*(6009*(t+1)^3)+t*(12*((t+t+2)+1+344*((t+t+2)+1)^2)+2*t)+t*t)
  have mb : Bounded (fun L => FiniteAbelianReadout.bitBound (common L) (common L)) := by exact bound_of% (t*(2*t)+t*(4*(t+t+2)+3+1032*((t+t+2)+1)^2+t)+t*t)
  have sg : Bounded sourceGateBound := by exact bound_of% (ug+6*levents+3*(8*(t+5)+1)+120*(t+2)+30)
  have sb : Bounded sourceBitBound := by exact bound_of% (ub+2*lbits+16*(t+2)+4+t+4)
  have oh : Bounded overhead := by exact bound_of% (2*t+2+rg+mg)
  constructor
  · exact bound_of% (128*sg+oh)
  · exact bound_of% (t+sb+rb+mb+2)

variable {k m : ℕ} (q : Fin k → ℕ) [∀ i,NeZero (q i)] (d : Fin m → ℕ) (a : ∀ i,Fin (d i) → Group q)

/-- Theorem 2.2. The deterministic bound holds on every random branch for
any guess in the stated interval. The output law is normalized by construction. -/
theorem excess_sampler (Γ : ℝ) (h1 : 1≤Γ) (hMax : Γ≤2*(∏ i,d i:ℕ))
    (hM : Fintype.card (Group q)≤∏ i,d i) :
    let B := ⌊Γ⌋₊
    Bounded gatePolynomial ∧ Bounded qubitPolynomial ∧
    (∀ j : Fin (2^drawBits B), (events q d a B j.val:ℝ)≤gatePolynomial (length q d)*Real.sqrt Γ ∧
      qubits q d a B≤qubitPolynomial (length q d)) ∧
    ((FiniteAbelianSampler.surplus d a:ℝ)≤Γ → Γ<2*(FiniteAbelianSampler.surplus d a:ℝ) →
      (1:ℝ)/10≤∑ x, if 2≤FiniteAbelianSampler.counts d a x then
        (FiniteAbelianCircuitSampler.sampler q d a B).weight x else 0) := by
  let B := ⌊Γ⌋₊
  have low : 1≤B := Nat.le_floor (by exact_mod_cast h1)
  have br : (B:ℝ)≤Γ := Nat.floor_le (by linarith)
  have high : B≤2*∏ i,d i := by exact_mod_cast br.trans hMax
  obtain ⟨res,ok⟩ := sampler q d a B low high hM
  refine ⟨polynomial_resources.1,polynomial_resources.2,fun j => ⟨(res j).1.trans ?_,(res j).2⟩,fun hF h2F => ok (Nat.le_floor hF) ?_⟩
  · exact mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt br) (Nat.cast_nonneg _)
  · exact_mod_cast (br.trans h2F.le)

end
end PESS.FiniteAbelianSubmission
