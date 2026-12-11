import Analysis.QRACMPhysicalWordBits

/-! Simultaneous allocation bound for the uniform phase estimation,
the two factor graphs, the selector, the mux and both angle graphs. -/
namespace PESS.QRACMPhysicalBudget
open QRACMPrepared WordArithmeticProgram QuantumAlg FiniteAbelianPolynomial
open WindowCappedPivot WindowCappedTables SearchExecution PaperWindowTickets
open NumericSamplerResources PivotAccess QuantumSourceCircuit
noncomputable section
set_option maxHeartbeats 2300000
set_option maxRecDepth 8000

open NumericSafeTrace QuantumAngleEncoding QuantumPaddedExecution

def phaseSpace (n : ℕ) :=
  let m := coherentTimeBits n (3*(n+2))
  let w := phaseDecoderWidth m n
  3*n+2*m+4*w+3+1032*(w+1)^2 + FiniteAbelianUniformExecution.bitBound n

def spectralSpace (n : ℕ) :=
  let w := angle n
  let v := selector n
  let r := n+25
  phaseSpace n + (factorCost n+factorCost n+(20*v+4+1548*(v+1)^2)+(12*(w*7+1+473*(w+1)^2)+8*w))+
    2*(12*(4*w+1+559*(w+1)^2*(2*r^2+32*r+55))+2*width r)

theorem uniform_space_poly {f : ℕ → ℕ} (X : Bounded f) :
    Bounded (fun n => FiniteAbelianUniformExecution.bitBound (f n)) := by
  exact bound_of% (X+1)+3*((X+1)+1+86*((X+1)+1)^2)+2+(X+1)+16*(X+1)+4

theorem spectral_space_poly : Bounded spectralSpace := by
  let V := variable_bound
  obtain ⟨_,W,N,S⟩ := spectral_polynomials
  have P : Bounded paramBound := bound_of% 25*V+110
  have F : Bounded factorCost := bound_of% 12*(1*N+1+559*(N+1)^2*(500*(V+1)*P^2))+4*N
  have R : Bounded (fun n => n+25) := bound_of% V+25
  have M : Bounded (fun n => coherentTimeBits n (3*(n+2))) := bound_of% 4*V+2*(3*(V+2))+1
  have D : Bounded (fun n => phaseDecoderWidth (coherentTimeBits n (3*(n+2))) n) := bound_of% M+V+2
  let U := uniform_space_poly V
  have H : Bounded phaseSpace := bound_of% 3*V+2*M+4*D+3+1032*(D+1)^2+U
  exact bound_of% H+(F+F+(20*S+4+1548*(S+1)^2)+(12*(W*7+1+473*(W+1)^2)+8*W))+
    2*(12*(4*W+1+559*(W+1)^2*(2*R^2+32*R+55))+2*(R+5))

variable (q : ℕ) [NeZero q]
def factorBits (p : ℕ) (ws : List ℕ) :=
  PaperWindowFactorsNative.total p (fun _ : Fin ws.length => 2) (residueWeights (q:=q) ws)

omit [NeZero q] in
theorem factor_bits (n : ℕ) (ws : List ℕ) (len : ws.length ≤ n) (small : q<2^n) :
    factorBits q (factorPrecision n) ws ≤ factorCost n := by
  have h := (PaperWindowFactorsNative.resources (factorPrecision n)
    (fun _ : Fin ws.length => 2) (residueWeights (q:=q) ws)).2
  have k := (factors q ws n len small).2
  unfold numeratorWidth at k
  exact h.trans (by omega)

variable (l r : List ℕ)
local notation "n₀" => (l.length+r.length)
local notation "p₀" => factorPrecision n₀
local notation "r₀" => (n₀+25)
local notation "w₀" => coefficientAngleWidth q p₀ (scaling n₀) r₀ l r

def angleBits (B : ℕ) (b : Bool) :=
  wordBits (RawWordNative.lowered w₀
    (coefficientAngleBuild (rawReciprocalScale (scaling n₀) B) r₀ b).code).code (width r₀)

def spectralBits (B : ℕ) :=
  let m := coherentTimeBits n₀ (3*(n₀+2))
  let forward := (n₀+n₀) + QuantumNativeShift.interfaceWidth m + phaseDecoderPhysicalBits q m n₀ +
    FiniteAbelianUniformExecution.bits q
  forward + (factorBits q p₀ l+factorBits q p₀ r+selectorPhysicalBits (wordSelectorWidth (q:=q) n₀ p₀ l r)+
    wordBits (preparedFactorMux w₀ q p₀ l r) (4*w₀)) + (angleBits q l r B false+angleBits q l r B true)

theorem spectral_bits (small : q<2^n₀) (B : ℕ) : spectralBits q l r B ≤ spectralSpace n₀ := by
  have nl := (factors q l n₀ (Nat.le_add_right ..) small).1
  have nr := (factors q r n₀ (Nat.le_add_left ..) small).1
  have log := (QRACMConcreteWidthWork.log2_le_size q).trans (Nat.size_le.mpr small)
  have amp : preparedAmplitudeBits q p₀ (scaling n₀) l r ≤ amplitude n₀ := by
    unfold preparedAmplitudeBits preparedFactorBits amplitude PaperWindowFactors.bits
    omega
  have word : w₀ ≤ angle n₀ := by
    unfold coefficientAngleWidth preparedCoefficientWidth angle anglePairWidth angleWidth RawNumericBounds.rawAngleBits
    gcongr
  have sel : wordSelectorWidth (q:=q) n₀ p₀ l r ≤ selector n₀ := by
    unfold wordSelectorWidth selector
    gcongr
  have ang (b : Bool) : angleBits q l r B b ≤
      12*(4*angle n₀+1+559*(angle n₀+1)^2*(2*r₀^2+32*r₀+55))+2*width r₀ :=
    (angle_bits _ _ _ _).trans (by gcongr)
  unfold spectralBits spectralSpace
  dsimp only
  apply Nat.add_le_add
  · apply Nat.add_le_add (forwardWithUniform_physical_bits q n₀ (3*(n₀+2)) small.le)
    apply Nat.add_le_add
    · exact Nat.add_le_add (Nat.add_le_add (factor_bits q n₀ l (Nat.le_add_right ..) small)
        (factor_bits q n₀ r (Nat.le_add_left ..) small))
        ((selectorPhysicalBits_bound _).trans (by gcongr))
    · exact (mux_bits ..).trans (by gcongr)
  · rw [two_mul]
    exact Nat.add_le_add (ang false) (ang true)

end
end PESS.QRACMPhysicalBudget
