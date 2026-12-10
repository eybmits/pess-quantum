import Analysis.QRACMPreparedUniformExecution
import Analysis.QRACMPreparedForwardNormalization

/-! Full padded input space for the prepared forward Fourier transform. -/
namespace PESS.QRACMPrepared

open QuantumAmplification QuantumPreparation QuantumCleanCircuit
open QuantumPaddedExecution QuantumSourceCircuit QuantumHadamard
open PaperWindowRecovery PaperWindowErasure QuantumShiftCircuit
open scoped BigOperators

noncomputable section

set_option maxHeartbeats 1500000

private local instance paddedFourierBitVec (n : ℕ) : Fintype (BitVec n) :=
  Fintype.ofEquiv (Fin (2^n)) ⟨BitVec.ofFin,BitVec.toFin,fun _ => rfl,fun _ => rfl⟩

variable {q : ℕ} [NeZero q]

abbrev FullFourierFrame (q m n : ℕ) := (BitVec n × ZMod (2^m)) × FiniteAbelianUniform.Register q

/-- The uniform word and its literal inverse act even with arbitrary data,
label, time and flag inputs. -/
def paddedUniform (m n : ℕ) (inverse : Bool) (v : State (FullFourierFrame q m n)) :
    State (FullFourierFrame q m n) := fun x =>
  FiniteAbelianUniformExecution.run q inverse (fun reg => v (x.1,reg)) x.2

private theorem paddedUniform_cancel (m n : ℕ) (inverse : Bool) (v : State (FullFourierFrame q m n)) :
    paddedUniform m n (!inverse) (paddedUniform m n inverse v) = v := by
  funext x
  cases inverse
  · simp only [paddedUniform,Bool.not_false,FiniteAbelianUniformExecution.run_inverse,
      FiniteAbelianUniformExecution.run_apply,Unitary.inverse_apply]
  · simp only [paddedUniform,Bool.not_true,FiniteAbelianUniformExecution.run_inverse,
      FiniteAbelianUniformExecution.run_apply,Unitary.apply_inverse]

theorem nativePublicAmplitude_norm (n r x : ℕ) : ‖nativePublicAmplitude q n r x‖=1 := by
  rw [nativePublicAmplitude_eq,publicPhaseProgram]
  induction publicPhasePairs n with
  | nil => simp
  | cons i rest ih => simp [phaseDigit_norm,ih]

/-- The product of native public phase matrices acts diagonally on all
binary label/data words, including unused padded basis words. -/
def paddedPublicPhase (m n : ℕ) (inverse : Bool) (v : State (FullFourierFrame q m n)) :
    State (FullFourierFrame q m n) := fun x =>
  let phase := nativePublicAmplitude q n x.1.1.toNat x.2.1.val
  (if inverse then star phase else phase) * v x

private theorem paddedPublicPhase_cancel (m n : ℕ) (inverse : Bool) (v : State (FullFourierFrame q m n)) :
    paddedPublicPhase m n (!inverse) (paddedPublicPhase m n inverse v) = v := by
  funext x
  let phase := nativePublicAmplitude q n x.1.1.toNat x.2.1.val
  have hn : Complex.normSq phase=1 := by rw [Complex.normSq_eq_norm_sq,nativePublicAmplitude_norm]; norm_num
  have hp : phase * star phase = 1 := by
    change phase * (starRingEnd ℂ) phase = 1
    rw [Complex.mul_conj,hn,Complex.ofReal_one]
  cases inverse
  · change star phase * (phase * v x) = v x
    rw [←mul_assoc,mul_comm (star phase) phase,hp,one_mul]
  · change phase * (star phase * v x) = v x
    rw [←mul_assoc,hp,one_mul]

def fullFourierPrefix (m n : ℕ) (keep : Bool) (u : State (FullFourierFrame q m n)) :
    State (FourierWorkspace q m n) := fun x =>
  u ((x.2,x.1.2),(prefixIndex (sourceDimension_bounds q).1 x.1.1,keep))

/-- Apply the exact phase-estimation, decoder-XOR and uncomputation on the
occupied residue range. Keep the invalid padded columns and the uniform
preparation flag as explicit spectators. -/
def paddedFourierErase (m n : ℕ) (u : State (FullFourierFrame q m n)) :
    State (FullFourierFrame q m n) := fun x =>
  if x.2.1.val<q then eraseFourierLabel m n (fullFourierPrefix m n x.2.2 u)
    ((x.2.1.val,x.1.2),x.1.1) else u x

theorem fullFourierPrefix_erase (m n : ℕ) (keep : Bool) (u : State (FullFourierFrame q m n)) :
    fullFourierPrefix m n keep (paddedFourierErase m n u) = eraseFourierLabel m n (fullFourierPrefix m n keep u) := by
  funext x
  simp [fullFourierPrefix,paddedFourierErase,prefixIndex,x.1.1.val_lt]

private theorem eraseFourierLabel_twice_full (m n : ℕ) (u : State (FourierWorkspace q m n)) :
    eraseFourierLabel m n (eraseFourierLabel m n u)=u := by
  let U := liftLeft (Y:=BitVec n) (phaseUnitary (q:=q) m)
  let C := permutation (copyWord (eraseName (q:=q) m n))
  have he (v : State (FourierWorkspace q m n)) : C (C v)=v := by
    funext x
    change v (x.1,(x.2 ^^^ eraseName m n x.1) ^^^ eraseName m n x.1) = v x
    simp [BitVec.xor_assoc]
  change U.inverse (C (U (U.inverse (C (U u))))) = u
  rw [U.apply_inverse,he,U.inverse_apply]

private theorem paddedFourierErase_twice (m n : ℕ) (u : State (FullFourierFrame q m n)) :
    paddedFourierErase m n (paddedFourierErase m n u)=u := by
  funext x
  by_cases h : x.2.1.val<q
  · simp only [paddedFourierErase,h,ite_true]
    rw [fullFourierPrefix_erase,eraseFourierLabel_twice_full]
    change u ((x.1.1,x.1.2),(prefixIndex (sourceDimension_bounds q).1 (x.2.1.val:ZMod q),x.2.2)) = u x
    have hi : prefixIndex (sourceDimension_bounds q).1 (x.2.1.val:ZMod q) = x.2.1 := by
      apply Fin.ext
      exact ZMod.val_natCast_of_lt h
    rw [hi]
  · simp [paddedFourierErase,h]

/-- Execute the same three parts of full padded Fourier preparation forward
or in reverse. Each direction accepts arbitrary garbage registers. -/
def paddedFourierRun (m n : ℕ) (inverse : Bool) (u : State (FullFourierFrame q m n)) :
    State (FullFourierFrame q m n) :=
  if inverse then paddedUniform m n true (paddedPublicPhase m n true (paddedFourierErase m n u))
  else paddedFourierErase m n (paddedPublicPhase m n false (paddedUniform m n false u))

theorem paddedFourierRun_inverse (m n : ℕ) (inverse : Bool) (u : State (FullFourierFrame q m n)) :
    paddedFourierRun m n (!inverse) (paddedFourierRun m n inverse u)=u := by
  cases inverse
  · have hp (v : State (FullFourierFrame q m n)) :
        paddedPublicPhase m n true (paddedPublicPhase m n false v)=v := paddedPublicPhase_cancel m n false v
    have hu (v : State (FullFourierFrame q m n)) :
        paddedUniform m n true (paddedUniform m n false v)=v := paddedUniform_cancel m n false v
    simp only [paddedFourierRun,Bool.not_false,Bool.false_eq_true,ite_true,ite_false]
    rw [paddedFourierErase_twice,hp,hu]
  · have hp (v : State (FullFourierFrame q m n)) :
        paddedPublicPhase m n false (paddedPublicPhase m n true v)=v := paddedPublicPhase_cancel m n true v
    have hu (v : State (FullFourierFrame q m n)) :
        paddedUniform m n false (paddedUniform m n true v)=v := paddedUniform_cancel m n true v
    simp only [paddedFourierRun,Bool.not_true,Bool.false_eq_true,ite_true,ite_false]
    rw [hu,hp,paddedFourierErase_twice]

/-- The input label occupies its binary residue word, with the data, time
and uniform-preparation flag at their native initial values. -/
def paddedFourierInput (m n : ℕ) (v : State (ZMod q)) : State (FullFourierFrame q m n) := fun x =>
  if x.1.2=0 ∧ x.2=FiniteAbelianUniform.init q then
    ∑ r : ZMod q, if x.1.1=residueName n r then v r else 0
  else 0

def paddedFourierRead (m n : ℕ) (v : State (ZMod q)) : State (FourierWorkspace q m n) :=
  fullFourierPrefix m n true (paddedFourierRun m n false (paddedFourierInput m n v))

private theorem paddedFourierInput_spectral (m n : ℕ) (hq : q≤2^n) (v : State (ZMod q)) :
    fullFourierPrefix m n true (paddedPublicPhase m n false (paddedUniform m n false (paddedFourierInput m n v))) =
      nativeUniformLabeledState q m n v := by
  funext x
  let init := FiniteAbelianUniform.init q
  let h := prefixIndex (sourceDimension_bounds q).1 x.1.1
  let a := fun r : ZMod q => if x.2=residueName n r then v r else 0
  let weight := if x.1.2=0 then (∑ r : ZMod q, a r) else 0
  have hw : (fun reg => paddedFourierInput m n v ((x.2,x.1.2),reg)) = weight • ket init := by
    funext reg
    by_cases hT : x.1.2=0 <;> by_cases hR : reg=init <;> simp [paddedFourierInput,weight,a,init,ket,hT,hR]
  change nativePublicAmplitude q n x.2.toNat h.val *
    FiniteAbelianUniformExecution.run q false (fun reg => paddedFourierInput m n v ((x.2,x.1.2),reg)) (h,true) = _
  rw [hw,FiniteAbelianUniformExecution.run_apply,(FiniteAbelianUniform.initialization q).toLinearEquiv.map_smul]
  have normLabel (r : ZMod q) (e : x.2=residueName n r) : x.2.toNat=r.val := by
    rw [e,residueName,BitVec.toNat_ofNat,Nat.mod_eq_of_lt (r.val_lt.trans_le hq)]
  simp only [nativeUniformLabeledState,Finset.sum_apply,Pi.smul_apply,smul_eq_mul,withWord,initialTime]
  by_cases ht : x.1.2=0
  · simp only [weight,ht,ite_true,Finset.sum_mul,Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro r _
    by_cases he : x.2=residueName n r
    · rw [normLabel r he]
      simp [a,he,h,init,prefixIndex,FiniteAbelianUniformExecution.run_apply,mul_left_comm]
    · simp [a,he]
  · simp [weight,ht]

/-- The full padded forward word has exactly the numerical proof's
coherent frequency, time and original-label amplitudes on its input. -/
theorem paddedFourierRead_eq (m n : ℕ) (hq : q≤2^n) (v : State (ZMod q)) :
    paddedFourierRead m n v = eraseFourierLabel m n (publicLabeledState q m n v) := by
  unfold paddedFourierRead
  change fullFourierPrefix m n true (paddedFourierErase m n
    (paddedPublicPhase m n false (paddedUniform m n false (paddedFourierInput m n v)))) = _
  rw [fullFourierPrefix_erase,paddedFourierInput_spectral m n hq,nativeUniformLabeledState_eq]

variable {W : Type}
open WindowCappedHalves

/-- Apply the padded source word coherently in each label and spectator arm. -/
def paddedNativeForward (n p : ℕ) (u : State (Half q × W)) : State (Half q × (ForwardScratch n p × W)) :=
  (fun z : (Bool × FourierWorkspace q (coherentTimeBits n p) n) × W =>
    paddedFourierRead (coherentTimeBits n p) n (fun x => u ((z.1.1,x),z.2)) z.1.2) ∘ forwardLayout n p

theorem paddedNativeForward_eq (n p : ℕ) (hq : q≤2^n) (u : State (Half q × W)) :
    paddedNativeForward n p u = forwardPrepared n p u := by
  funext x
  simp [paddedNativeForward,forwardPrepared,forwardOnResidue,paddedFourierRead_eq _ _ hq]

end
end PESS.QRACMPrepared
