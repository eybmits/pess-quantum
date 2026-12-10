import Analysis.QRACMPreparedPaddedFourier

/-! The padded Fourier word is unitary on the entire physical layout. -/
namespace PESS.QRACMPrepared

open QuantumAmplification QuantumPreparation QuantumQFT QuantumHadamard
open QuantumPaddedExecution
open scoped BigOperators

noncomputable section

set_option maxHeartbeats 1500000

private local instance paddedFourierUnitaryBitVec (n : ℕ) : Fintype (BitVec n) :=
  Fintype.ofEquiv (Fin (2^n)) ⟨BitVec.ofFin,BitVec.toFin,fun _ => rfl,fun _ => rfl⟩

variable {q : ℕ} [NeZero q]

private def fullFourierValid (m n : ℕ) :
    FourierWorkspace q m n × Bool ≃ {x : FullFourierFrame q m n // x.2.1.val<q} where
  toFun x := ⟨((x.1.2,x.1.1.2),(prefixIndex (sourceDimension_bounds q).1 x.1.1.1,x.2)),x.1.1.1.val_lt⟩
  invFun x := ((((x.val.2.1.val:ZMod q),x.val.1.2),x.val.1.1),x.val.2.2)
  left_inv := by
    rintro ⟨⟨⟨r,time⟩,name⟩,flag⟩
    simp [prefixIndex]
  right_inv := by
    rintro ⟨⟨⟨name,time⟩,index,flag⟩,h⟩
    apply Subtype.ext
    have hi : prefixIndex (sourceDimension_bounds q).1 (index.val:ZMod q) = index := by
      apply Fin.ext
      exact ZMod.val_natCast_of_lt h
    change ((name,time),(prefixIndex (sourceDimension_bounds q).1 (index.val:ZMod q),flag)) = _
    rw [hi]

private theorem paddedErase_mass (m n : ℕ) (v : State (FullFourierFrame q m n)) :
    mass (paddedFourierErase m n v)=mass v := by
  let valid := fullFourierValid (q:=q) m n
  let predicate := fun x : FullFourierFrame q m n => x.2.1.val<q
  let e := (Equiv.sumCongr valid (Equiv.refl {x : FullFourierFrame q m n // ¬predicate x})).trans
    (Equiv.sumCompl predicate)
  unfold mass
  rw [←e.sum_comp (fun x => Complex.normSq (paddedFourierErase m n v x)),
    ←e.sum_comp (fun x => Complex.normSq (v x))]
  simp only [Fintype.sum_sum_type]
  congr 1
  · change (∑ x : FourierWorkspace q m n × Bool, Complex.normSq (fullFourierPrefix m n x.2
      (paddedFourierErase m n v) x.1)) =
      ∑ x : FourierWorkspace q m n × Bool, Complex.normSq (fullFourierPrefix m n x.2 v x.1)
    simp_rw [fullFourierPrefix_erase]
    rw [Fintype.sum_prod_type (f:=fun x : FourierWorkspace q m n × Bool =>
      Complex.normSq (eraseFourierLabel m n (fullFourierPrefix m n x.2 v) x.1)),
      Fintype.sum_prod_type (f:=fun x : FourierWorkspace q m n × Bool => Complex.normSq (fullFourierPrefix m n x.2 v x.1)),
      Finset.sum_comm (f:=fun x keep => Complex.normSq (eraseFourierLabel m n (fullFourierPrefix m n keep v) x)),
      Finset.sum_comm (f:=fun x keep => Complex.normSq (fullFourierPrefix m n keep v x))]
    exact Finset.sum_congr rfl fun keep _ => (eraseFourierLabel m n).mass_preserved (fullFourierPrefix m n keep v)
  · apply Finset.sum_congr rfl
    intro x _
    change Complex.normSq (paddedFourierErase m n v x.val) = Complex.normSq (v x.val)
    simp [paddedFourierErase,predicate, x.property]

private theorem paddedUniform_eq (m n : ℕ) (v : State (FullFourierFrame q m n)) :
    paddedUniform m n false v = liftRight (FiniteAbelianUniform.initialization q) v := by
  funext x
  rw [paddedUniform,FiniteAbelianUniformExecution.run_apply,liftRight_apply]

private theorem paddedPhase_mass (m n : ℕ) (v : State (FullFourierFrame q m n)) :
    mass (paddedPublicPhase m n false v)=mass v := by
  unfold mass
  apply Finset.sum_congr rfl
  intro x _
  simp [paddedPublicPhase,Complex.normSq_eq_norm_sq,nativePublicAmplitude_norm]

private theorem paddedFourierRun_mass (m n : ℕ) (v : State (FullFourierFrame q m n)) :
    mass (paddedFourierRun m n false v)=mass v := by
  simp [paddedFourierRun,paddedErase_mass,paddedPhase_mass,paddedUniform_eq,Unitary.mass_preserved]

private theorem paddedErase_add (m n : ℕ) (u v : State (FullFourierFrame q m n)) :
    paddedFourierErase m n (u+v)=paddedFourierErase m n u+paddedFourierErase m n v := by
  funext x
  by_cases hx : x.2.1.val<q
  · simp only [paddedFourierErase,hx,ite_true,Pi.add_apply]
    change (eraseFourierLabel m n).toLinearEquiv
      (fullFourierPrefix m n x.2.2 u + fullFourierPrefix m n x.2.2 v) _ = _
    rw [map_add,Pi.add_apply]
  · simp [paddedFourierErase,hx]

private theorem paddedErase_smul (m n : ℕ) (c : ℂ) (u : State (FullFourierFrame q m n)) :
    paddedFourierErase m n (c • u)=c • paddedFourierErase m n u := by
  funext x
  by_cases hx : x.2.1.val<q
  · simp only [paddedFourierErase,hx,ite_true,Pi.smul_apply]
    change (eraseFourierLabel m n).toLinearEquiv (c • fullFourierPrefix m n x.2.2 u) _ = _
    rw [map_smul,Pi.smul_apply]
  · simp [paddedFourierErase,hx]

omit [NeZero q] in
private theorem paddedPhase_add (m n : ℕ) (u v : State (FullFourierFrame q m n)) :
    paddedPublicPhase m n false (u+v)=paddedPublicPhase m n false u+paddedPublicPhase m n false v := by
  funext x
  simp [paddedPublicPhase,mul_add]

omit [NeZero q] in
private theorem paddedPhase_smul (m n : ℕ) (c : ℂ) (u : State (FullFourierFrame q m n)) :
    paddedPublicPhase m n false (c • u)=c • paddedPublicPhase m n false u := by
  funext x
  simp [paddedPublicPhase,mul_left_comm]

/-- The forward and inverse padded words are a unitary on the full frame. -/
def paddedFourierUnitary (m n : ℕ) : Unitary (FullFourierFrame q m n) :=
  ofMassPreservingEquiv {
    toFun := paddedFourierRun m n false
    invFun := paddedFourierRun m n true
    left_inv := paddedFourierRun_inverse m n false
    right_inv := paddedFourierRun_inverse m n true
    map_add' := by
      intro u v
      simp only [paddedFourierRun,Bool.false_eq_true,ite_false,paddedUniform_eq]
      rw [(liftRight (FiniteAbelianUniform.initialization q)).toLinearEquiv.map_add,
        paddedPhase_add,paddedErase_add]
    map_smul' := by
      intro c u
      simp only [paddedFourierRun,Bool.false_eq_true,ite_false,paddedUniform_eq,RingHom.id_apply]
      rw [(liftRight (FiniteAbelianUniform.initialization q)).toLinearEquiv.map_smul,
        paddedPhase_smul,paddedErase_smul]
  } (paddedFourierRun_mass m n)

/-- The padded implementation gives the exact reflection about its prepared
state for any basis anchor and arbitrary Fourier garbage. -/
theorem paddedFourier_reflection (m n : ℕ) (z : FullFourierFrame q m n) (u : State (FullFourierFrame q m n)) :
    paddedFourierRun m n false (zeroPhase z (paddedFourierRun m n true u)) =
      sourceReflect (paddedFourierRun m n false (ket z)) u :=
  reflection_from_preparation (paddedFourierUnitary m n) z u

end
end PESS.QRACMPrepared
