import Analysis.QRACMPhysicalMarkerBudget

/-! A scale-independent polynomial bound for the complete spectral
counter on the selected binary precisions, including both directions. -/
namespace PESS.QRACMPhysicalBudget
open QRACMPrepared FiniteAbelianPolynomial NumericSafeTrace QuantumAngleEncoding
noncomputable section
set_option maxHeartbeats 2500000
set_option maxRecDepth 6000

def paramBound (n : ℕ) := 25*n+110
def numerator (n : ℕ) := 30000*(paramBound n+1)^6+(factorPrecision n+2)+3
def factorCost (n : ℕ) :=
  12*(1*numerator n+1+559*(numerator n+1)^2*(500*(n+1)*(paramBound n)^2))+4*numerator n
def scaling (n : ℕ) := n+25+(n+3)
def amplitude (n : ℕ) :=
  scaling n+2+(factorPrecision n+2+n+n+numerator n+numerator n+3)
def angle (n : ℕ) := 2*amplitude n+7+anglePairWidth (n+25) (amplitude n)
def selector (n : ℕ) := n+2*(numerator n+numerator n)+1
def spectral (n : ℕ) :=
  let w := angle n
  let v := selector n
  let r := n+25
  FiniteAbelianUniformExecution.gateBound n + forwardPhaseEventBound n (3*(n+2)) +
    2*(factorCost n+factorCost n+(12*(5*v+1+516*(v+1)^2)+2)+(12*(w*7+1+473*(w+1)^2)+8*w)) +
    (6*(12*(4*w+1+559*(w+1)^2*(2*r^2+32*r+55))+2*width r)+24*(r+5)+3)

theorem spectral_polynomials : Bounded spectral ∧ Bounded angle ∧ Bounded numerator ∧ Bounded selector := by
  let V := variable_bound
  have P : Bounded paramBound := bound_of% 25*V+110
  have N : Bounded numerator := bound_of% 30000*(P+1)^6+(3*(V+1)+2)+3
  have F : Bounded factorCost := bound_of% 12*(1*N+1+559*(N+1)^2*(500*(V+1)*P^2))+4*N
  have R : Bounded (fun n => n+25) := bound_of% V+25
  have A : Bounded amplitude := bound_of% R+(V+3)+2+(3*(V+1)+2+V+V+N+N+3)
  have D : Bounded (fun n => RawNumericBounds.rawAngleBits (n+25) (amplitude n)) :=
    bound_of% (A+2*R+2)*R^2+3
  have W : Bounded angle := bound_of% 2*A+7+(2*A+2*R+4+(D+R+2)+(R+5))
  have S : Bounded selector := bound_of% V+2*(N+N)+1
  have G : Bounded FiniteAbelianUniformExecution.gateBound :=
    bound_of% 3*(V+2*(12*((V+1)+1+86*((V+1)+1)^2)+2)+8)+120*(V+1)+30
  have M : Bounded (fun n => coherentTimeBits n (3*(n+2))) := bound_of% 4*V+2*(3*(V+2))+1
  have Q : Bounded (fun n => forwardPhaseEventBound n (3*(n+2))) :=
    bound_of% 12018*(M+1)^3+(12*(M+V+2+1+344*(M+V+2+1)^2)+2*V)+5*V^2
  refine ⟨?_,W,N,S⟩
  exact bound_of% G+Q+2*(F+F+(12*(5*S+1+516*(S+1)^2)+2)+(12*(W*7+1+473*(W+1)^2)+8*W))+
    (6*(12*(4*W+1+559*(W+1)^2*(2*R^2+32*R+55))+2*(R+5))+24*(R+5)+3)

variable (q : ℕ) [NeZero q]
omit [NeZero q] in
theorem parameters (n m : ℕ) (hm : m≤n) (small : q<2^n) :
    let d := fun _ : Fin m => (2 : ℕ)
    let p := PaperWindowFactors.bits (factorPrecision n)
    LoaderWidthBound.parameter (q:=q) p 1 q d ≤ paramBound n ∧
      RawCoefficientCost.parameter p d ≤ paramBound n := by
  have hq := QRACMConcreteWidthWork.log2_le_size q |>.trans (Nat.size_le.mpr small)
  have round : GeometricEvaluation.rounds 2 = 2 := by
    rw [GeometricEvaluation.rounds_eq_log2_add_one (by decide : 0<2)]
    rfl
  simp only [LoaderWidthBound.parameter,RawCoefficientCost.parameter,RawCoefficientCost.roundsTotal,
    Finset.prod_const,show (1:ℕ).log2=0 by rfl,Fintype.card_fin,Nat.log2_two_pow,round,Finset.sum_const,Finset.card_univ,
    smul_eq_mul,PaperWindowFactors.bits,factorPrecision,paramBound]
  constructor <;> omega

omit [NeZero q] in
theorem factors (ws : List ℕ) (n : ℕ) (h : ws.length≤n) (small : q<2^n) :
    let p := factorPrecision n
    numeratorWidth (q:=q) p ws ≤ numerator n ∧
      12*PaperWindowFactorsNative.sizeBound (q:=q) p (fun _ : Fin ws.length => 2) +
        4*numeratorWidth (q:=q) p ws ≤ factorCost n := by
  intro p
  obtain ⟨a,b⟩ := parameters q n ws.length h small
  have nw : numeratorWidth (q:=q) p ws ≤ numerator n := by
    unfold numeratorWidth PaperWindowFactorsNative.width numerator
    exact Nat.add_le_add_right (Nat.add_le_add_right (Nat.mul_le_mul_left _
      (Nat.pow_le_pow_left (Nat.succ_le_succ a) 6)) _) _
  refine ⟨nw,?_⟩
  unfold PaperWindowFactorsNative.sizeBound factorCost
  dsimp only
  unfold numeratorWidth at nw ⊢
  gcongr

variable (l r : List ℕ)
local notation "n₀" => (l.length+r.length)
local notation "p₀" => factorPrecision n₀

theorem spectral_bound (small : q<2^n₀) (B : ℕ) (inv : Bool) :
    spectralStageEvents l r n₀ (3*(n₀+2)) p₀ (scaling n₀) B (n₀+25) small.le inv ≤ spectral n₀ := by
  obtain ⟨nl,fl⟩ := factors q l n₀ (Nat.le_add_right ..) small
  obtain ⟨nr,fr⟩ := factors q r n₀ (Nat.le_add_left ..) small
  have log := (QRACMConcreteWidthWork.log2_le_size q).trans (Nat.size_le.mpr small)
  have amp : preparedAmplitudeBits q p₀ (scaling n₀) l r ≤ amplitude n₀ := by
    unfold preparedAmplitudeBits preparedFactorBits amplitude PaperWindowFactors.bits
    omega
  have word : coefficientAngleWidth q p₀ (scaling n₀) (n₀+25) l r ≤ angle n₀ := by
    unfold coefficientAngleWidth preparedCoefficientWidth angle anglePairWidth angleWidth RawNumericBounds.rawAngleBits
    gcongr
  have sel : wordSelectorWidth (q:=q) n₀ p₀ l r ≤ selector n₀ := by
    unfold wordSelectorWidth selector
    gcongr
  apply (spectralStageEvents_bound ..).trans
  unfold spectralStageEventBound spectral
  dsimp only
  gcongr

end
end PESS.QRACMPhysicalBudget
