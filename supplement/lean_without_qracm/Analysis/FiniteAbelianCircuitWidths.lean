import Analysis.FiniteAbelianSourceGates
import Analysis.FiniteAbelianRadixNative
import Analysis.FiniteAbelianReadout

/-! Common binary width and per-call polynomial bounds, including wrong
surplus guesses. All bounds below use the original explicit input. -/
namespace PESS.FiniteAbelianCircuitWidths
open scoped BigOperators
open QuantumPaddedExecution QuantumSourceCircuit FiniteAbelianCoefficients FiniteAbelianRankedSource
open FiniteAbelianResourceSize FiniteAbelianRadixPrograms FiniteAbelianSourceGates
noncomputable section
set_option maxHeartbeats 1500000
variable {k m : ℕ} (q : Fin k → ℕ) [∀ i,NeZero (q i)] (d : Fin m → ℕ) (a : ∀ i,Fin (d i) → Group q)

def common (L : ℕ) := 3*L+35

theorem limits (B : ℕ) (hB : B≤2*∏ i,d i) :
    let L := length q d
    let T := common L
    indexBits (order q)≤T ∧ FiniteAbelianImplementation.bits q≤T ∧
    FiniteAbelianNumericSource.precision B≤T ∧ w q≤T ∧ k≤T := by
  let L := length q d
  have H := sizes q d
  have hq : order q≤2^L := H.1
  have hQ := NumericSamplerResources.indexBits_le _ _ (NeZero.pos _) hq
  have hr := (sourceDimension_bounds (order q)).2
  have hr' : R q<2^(L+1) := by rw [pow_succ]; change sourceDimension (order q)<_; omega
  have hsize := Nat.size_le.mpr hr'
  have sq : (order q).size≤L+1 := Nat.size_le.mpr (hq.trans_lt (by
    rw [pow_succ]
    have hp : 0<2^L := by positivity
    omega))
  have hb : B≤2^(L+1) := by rw [pow_succ]; have hm : (∏ i,d i)≤2^L := H.2; omega
  have hp := NumericSamplerResources.precision_of_power_bound B (L+1) hb
  have hk : k≤L := by unfold L length; omega
  have hdim : 256*(k+1)*(order q)^2 ≤ 2^(8+(k+1)+2*L) := by
    rw [pow_add,pow_add,show 2*L=L*2 by omega,pow_mul]
    exact Nat.mul_le_mul (Nat.mul_le_mul (by decide : 256≤2^8) (Nat.lt_two_pow_self (n:=k+1)).le)
      (Nat.pow_le_pow_left hq 2)
  have he := NumericSamplerResources.indexBits_le _ _ (by have := NeZero.pos (order q); positivity) hdim
  change _ ∧ indexBits _≤_ ∧ _ ∧ _ ∧ _
  unfold FiniteAbelianNumericSource.precision w FiniteAbelianDigitProgram.rangeBits common
  simp only [order] at *
  dsimp only [L] at *
  omega

def sourceGateBound (L : ℕ) :=
  FiniteAbelianUniformExecution.gateBound (common L)+6*FiniteAbelianLoaderCost.events L+
  3*(8*(common L+5)+1)+120*(common L+2)+30

def sourceBits (p B : ℕ) :=
  FiniteAbelianUniformExecution.bits (order q) +
  FiniteAbelianNativeAngles.physicalBits q d a p B (R q) false+
  FiniteAbelianNativeAngles.physicalBits q d a p B (R q) true+
  NativeZeroReflection.physicalBits (indexBits (order q)+1)+indexBits (order q)+4

def sourceBitBound (L : ℕ) := FiniteAbelianUniformExecution.bitBound (common L)+
  2*FiniteAbelianLoaderCost.qubits L+16*(common L+2)+4+common L+4

theorem source_bounds (B : ℕ) (hB : B≤2*∏ i,d i) :
    let L := length q d
    let p := FiniteAbelianNumericSource.precision B
    (∀ op,stepCost q d a p B op ≤ sourceGateBound L) ∧ sourceBits q d a p B≤sourceBitBound L := by
  let L := length q d
  let p := FiniteAbelianNumericSource.precision B
  let r := indexBits (order q)
  have H := limits q d B hB
  have fa := FiniteAbelianLoaderCost.native_bounds q d a B hB false
  have fb := FiniteAbelianLoaderCost.native_bounds q d a B hB true
  have ug (inv : Bool) : FiniteAbelianUniformExecution.cost (order q) inv≤FiniteAbelianUniformExecution.gateBound (common L) := by
    apply (FiniteAbelianUniformExecution.costs (order q) inv).1.trans
    unfold FiniteAbelianUniformExecution.gateBound; gcongr <;> exact H.1
  have um : FiniteAbelianUniformExecution.bits (order q)≤FiniteAbelianUniformExecution.bitBound (common L) := by
    apply (FiniteAbelianUniformExecution.costs (order q) false).2.trans
    unfold FiniteAbelianUniformExecution.bitBound; gcongr <;> exact H.1
  have zero := NativeZeroReflection.circuit_event_bound (r+1)
  have mem := NativeZeroReflection.physicalBits_bound (r+1)
  have rot (inv axis : Bool) : rotationEvents p inv axis = 8*(p+5)+1 := by
    cases inv <;> simp [rotationEvents,QuantumAngleEncoding.angleCode_length,AngleCircuitInverse.inverseCode_length]
  have ticket (inv : Bool) : sourceCost q d a p B inv ≤ sourceGateBound L := by
    unfold sourceCost sourceGateBound angleEvents
    rw [rot,rot]
    have hu := ug inv
    have ha := fa.1
    have hb := fb.1
    have hp := H.2.2.1
    dsimp only [L,p] at *
    omega
  constructor
  · intro op; cases op with
    | prepare => exact ticket false
    | inversePrepare => exact ticket true
    | zeroPhase =>
      change (NativeZeroReflection.circuit (r+1)).eventCost.card ≤ sourceGateBound L
      unfold sourceGateBound; dsimp only [r,L] at *; have := H.1; omega
    | markPhase => simp [stepCost,NativeZeroReflection.flagCircuit_events,sourceGateBound]
  · have ha := fa.2; have hb := fb.2; have hi := H.1
    unfold sourceBits sourceBitBound; dsimp only [L,p,r,R,Q,order] at *; omega

def radixEvents := (∑ i,FiniteAbelianRadixNative.events (w q) (unrank q i))+
  FiniteAbelianRadixNative.events (w q) (rank q)
def radixBits := (∑ i,FiniteAbelianRadixNative.qubits (w q) (unrank q i))+
  FiniteAbelianRadixNative.qubits (w q) (rank q)+(k+1)*w q

def nodes (T : ℕ) := (T+1)*T+1+559*(T+1)^2*(3*T+5)
def radixGateBound (T : ℕ) := (T+1)*(12*nodes T+2*T)
def radixBitBound (T : ℕ) := (T+1)*((T+1)*T+3*nodes T+T)+(T+1)*T

theorem radix_bounds (T : ℕ) (hk : k≤T) (hw : w q≤T) :
    radixEvents q≤radixGateBound T ∧ radixBits q≤radixBitBound T := by
  have per {n : ℕ} (prog : RawProgram.Build n Fin) (hn : n≤T+1) (hs : prog.code.steps≤3*T+5) :
      FiniteAbelianRadixNative.events (w q) prog≤12*nodes T+2*T ∧
      FiniteAbelianRadixNative.qubits (w q) prog≤(T+1)*T+3*nodes T+T := by
    have H := FiniteAbelianRadixNative.costs (w q) prog
    have node : n*w q+1+559*(w q+1)^2*prog.code.steps≤nodes T := by unfold nodes; gcongr
    exact ⟨H.1.trans (by gcongr),H.2.trans (by gcongr)⟩
  have us (i : Fin k) := per (unrank q i) (by omega) (by rw [(steps q i).1]; omega)
  have countRank : (rank q).code.steps=3*k+1 := by
    by_cases h : k=0
    · subst k; rfl
    · exact (steps q (⟨0,by omega⟩ : Fin k)).2
  have rs := per (rank q) (by omega) (by rw [countRank]; omega)
  have e := Finset.sum_le_sum (s:=Finset.univ) (fun i _ => (us i).1)
  have f := Finset.sum_le_sum (s:=Finset.univ) (fun i _ => (us i).2)
  simp only [Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul] at e f
  simp only [Nat.cast_id] at e f
  have e' := Nat.mul_le_mul_right (12*nodes T+2*T) hk
  have f' := Nat.mul_le_mul_right ((T+1)*T+3*nodes T+T) hk
  have spill := Nat.mul_le_mul (Nat.add_le_add_right hk 1) hw
  simp only [radixEvents,radixBits,radixGateBound,radixBitBound,Nat.add_mul,one_mul] at *
  omega

end
end PESS.FiniteAbelianCircuitWidths
