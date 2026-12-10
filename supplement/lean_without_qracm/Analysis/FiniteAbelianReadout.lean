import Analysis.FiniteAbelianRankedMeasurement
import Analysis.QRACMPreparedPhaseDecoder

/-! Every measured coordinate is decoded by the rounded eight-operation
binary word program. Phase estimation and decoding use polynomially many
binary wires even when the product group has exponentially many elements. -/
namespace PESS.FiniteAbelianReadout
open scoped BigOperators
open QuantumAmplification QuantumPaddedExecution QuantumSourceCircuit FiniteAbelianCoefficients
open FiniteAbelianRankedSource FiniteAbelianImplementation QRACMPrepared NumericSamplerResources
noncomputable section
set_option maxHeartbeats 1500000
variable {k m : ℕ} (q : Fin k → ℕ) [∀ i,NeZero (q i)]

theorem fits (i : Fin k) : q i≤2^bits q := by
  obtain ⟨_,h,_⟩ := FiniteAbelianImplementation.round_and_measurement_bounds q 1 (by decide)
  exact h i

def digit (i : Fin k) (y : ZMod (2^bits q)) : ZMod (q i) :=
  (((phaseDecoderProgram (q i) (bits q) (bits q)).eval (phaseDecoderInput (bits q) (bits q) y) 8).toNat : ℕ)

theorem digit_correct (i : Fin k) (y : ZMod (2^bits q)) : digit q i y=QuantumPhaseBounds.decode y := by
  unfold digit
  rw [phaseDecoderProgram_correct _ _ _ (fits q i)]
  have hw : q i ≤ 2^phaseDecoderWidth (bits q) (bits q) := (fits q i).trans
    (Nat.pow_le_pow_right (by decide) (by unfold phaseDecoderWidth; omega))
  simp only [BitVec.toNat_ofNat,Nat.mod_eq_of_lt ((QuantumPhaseBounds.decode (q:=q i) y).val_lt.trans_le hw),
    ZMod.natCast_zmod_val]

def evaluate (u : State (Group q)) (x : Group q) :=
  (∑ y : Fin k → ZMod (2^bits q), if (fun i => digit q i (y i))=x then
    mass (FiniteAbelianNativeMeasurement.registers q (bits q) y (List.finRange k) u) else 0)+
  if x=0 then 1-mass u else 0

private theorem reindex {N : ℕ} (h : 2^bits q=N) [NeZero N] (u : State (Group q)) (x : Group q) :
    (∑ y : Fin k → ZMod N, if FiniteAbelianMeasurement.decoded q y=x then
      mass (FiniteAbelianImplementation.measure q h y u) else 0)=
    ∑ y : Fin k → ZMod (2^bits q), if FiniteAbelianMeasurement.decoded q y=x then
      mass (FiniteAbelianNativeMeasurement.registers q (bits q) y (List.finRange k) u) else 0 := by
  subst N
  rfl

variable (d : Fin m → ℕ) (a : ∀ i,Fin (d i) → Group q)

theorem evaluate_correct (B j : ℕ) (x : Group q) :
    evaluate q (slice q d a B j) x = measured q d a B j x := by
  unfold evaluate measured
  simp only [digit_correct]
  congr 1
  symm
  exact reindex q (bits_dimension q) _ _

def decoderEvents (i : Fin k) := (phaseDecoderCircuit (q i) (bits q) (bits q)).eventCost.card
def events := FiniteAbelianNativeMeasurement.events q (bits q) (fits q)+(∑ i, decoderEvents q i)+k*bits q
def qubits := k*(2*bits q)+(∑ i,phaseDecoderPhysicalBits (q i) (bits q) (bits q))+k*bits q

def gateBound (k b : ℕ) := k*(6009*(b+1)^3)+k*(12*((b+b+2)+1+344*((b+b+2)+1)^2)+2*b)+k*b
def bitBound (k b : ℕ) := k*(2*b)+k*(4*(b+b+2)+3+1032*((b+b+2)+1)^2+b)+k*b

theorem costs : events q≤gateBound k (bits q) ∧ qubits q≤bitBound k (bits q) := by
  have he (i : Fin k) : decoderEvents q i ≤ 12*(phaseDecoderWidth (bits q) (bits q)+1+
      344*(phaseDecoderWidth (bits q) (bits q)+1)^2)+2*bits q := by
    have H := WordArithmeticNative.native_event_bound (phaseDecoderProgram (q i) (bits q) (bits q)) (phaseDecoderOutputs (bits q) (bits q))
    have S : (phaseDecoderProgram (q i) (bits q) (bits q)).steps=8 := rfl
    unfold decoderEvents phaseDecoderCircuit
    rw [S] at H
    nlinarith
  have e := Finset.sum_le_sum (s:=Finset.univ) (fun i _ => he i)
  have f := Finset.sum_le_sum (s:=Finset.univ) (fun i _ => phaseDecoderPhysicalBits_bound (q i) (bits q) (bits q))
  have g := FiniteAbelianNativeMeasurement.events_bound q (bits q) (fits q)
  simp only [Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul,phaseDecoderWidth] at e f
  simp only [events,qubits,gateBound,bitBound]
  constructor
  · exact Nat.add_le_add_right (Nat.add_le_add g e) _
  · exact Nat.add_le_add_right (Nat.add_le_add_left f _) _

end
end PESS.FiniteAbelianReadout
