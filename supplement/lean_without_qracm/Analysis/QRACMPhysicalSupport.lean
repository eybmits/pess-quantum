import Analysis.QRACMPhysicalErasure

/-! Full-state refinement, including all invalid and non-initial spectator columns. -/
namespace PESS.QRACMPrepared
open QuantumAmplification QuantumPreparation QuantumCleanCircuit QuantumAngleCircuit
open WindowCappedPivot WindowCappedHalves WindowCappedTables DenseAlgorithmTape
open PaperWindowSearchCircuit PaperWindowTickets PaperWindowRecovery PaperWindowErasure PaperWindowValidated
noncomputable section
set_option maxHeartbeats 2000000
set_option maxRecDepth 6000

private local instance supportBitVec (n : ℕ) : Fintype (BitVec n) :=
  Fintype.ofEquiv (Fin (2^n)) ⟨BitVec.ofFin,BitVec.toFin,fun _ => rfl,fun _ => rfl⟩

/-- Agreement on an injective layout that already carries all the mass
also determines every amplitude outside the layout. -/
theorem eq_embed_of_mass {X Y : Type} [Fintype X] [Fintype Y]
    (e : X → Y) (he : Function.Injective e) (u : State X) (v : State Y)
    (agree : ∀ x, v (e x) = u x) (eq : mass v = mass u) :
    v = embedState e u := by
  classical
  let d (y : Y) := Complex.normSq (v y) - Complex.normSq (embedState e u y)
  have nn (y : Y) : 0 ≤ d y := by
    unfold d
    by_cases h : ∃ x, e x = y
    · obtain ⟨x,rfl⟩ := h
      rw [agree,embedState_apply e he,sub_self]
    · rw [embedState_outside e u y (not_exists.mp h),Complex.normSq_zero,sub_zero]
      exact Complex.normSq_nonneg _
  have total : ∑ y, d y = 0 := by
    unfold d
    rw [Finset.sum_sub_distrib]
    exact sub_eq_zero.mpr (eq.trans (embedState_mass e he u).symm)
  funext y
  by_cases h : ∃ x, e x = y
  · obtain ⟨x,rfl⟩ := h
    rw [agree,embedState_apply e he]
  · have le := Finset.single_le_sum (f:=d) (fun i _ => nn i) (Finset.mem_univ y)
    rw [total] at le
    have hz := le_antisymm le (nn y)
    unfold d at hz
    rw [embedState_outside e u y (not_exists.mp h),Complex.normSq_zero,sub_zero] at hz
    rw [embedState_outside e u y (not_exists.mp h)]
    exact Complex.normSq_eq_zero.mp hz

variable {q : ℕ} [NeZero q]
variable (left right : List ℕ) (dl dr t ell m n r : ℕ) (hq : q ≤ 2^n)
variable [Nonempty (TapeAddress (q:=q) left right dl dr t)]
local notation "Addr" => TapeAddress (q:=q) left right dl dr t
local notation "bits₀" => (left.length+right.length)
local notation "copies₀" => (20*(ell+1))
local notation "frame₀" => JointPreparedLayout (q:=q) left right dl dr t copies₀ bits₀ m n r

def cleanRecoveryColumn (x : Half q × RecoveryWorkspace Addr ell bits₀) : frame₀ :=
  (jointRecoveryLayout (q:=q) left right dl dr t copies₀ bits₀ m n r hq
    (((x.1,x.2.1),x.2.2.toFin),((0,FiniteAbelianUniform.init q),(0,false)))).val

omit [Nonempty (TapeAddress (q:=q) left right dl dr t)] in
theorem cleanRecoveryColumn_injective :
    Function.Injective (cleanRecoveryColumn left right dl dr t ell m n r hq) := by
  intro x y he
  let L := jointRecoveryLayout (q:=q) left right dl dr t copies₀ bits₀ m n r hq
  have hh : ((x.1,x.2.1),x.2.2.toFin) = ((y.1,y.2.1),y.2.2.toFin) :=
    congrArg Prod.fst (L.injective (a₁:=(((x.1,x.2.1),x.2.2.toFin),((0,FiniteAbelianUniform.init q),(0,false))))
      (a₂:=(((y.1,y.2.1),y.2.2.toFin),((0,FiniteAbelianUniform.init q),(0,false)))) (Subtype.ext he))
  simp only [Prod.mk.injEq] at hh
  exact Prod.ext hh.1.1 (Prod.ext hh.1.2 (congrArg BitVec.ofFin hh.2))

theorem jointNativeCleanSource_eq_embed :
    jointNativeCleanSource (q:=q) left right dl dr t m n r ell =
      embedState (cleanRecoveryColumn left right dl dr t ell m n r hq)
        (QRACMTotalPreparation.initialWord (key left q) (key right q) (wordName bits₀) (wordName bits₀) ell) := by
  classical
  let e := cleanRecoveryColumn left right dl dr t ell m n r hq
  funext y
  by_cases h : ∃ x, e x = y
  · obtain ⟨x,rfl⟩ := h
    rw [embedState_apply _ (cleanRecoveryColumn_injective left right dl dr t ell m n r hq)]
    exact jointNativeCleanSource_initialWord left right dl dr t m n r ell hq x
  · rw [embedState_outside e _ y (not_exists.mp h)]
    unfold jointNativeCleanSource
    dsimp only
    split
    · rename_i clean
      exfalso
      apply h
      refine ⟨((y.1.1.1,(y.1.1.2.1.1.toNat : ZMod q)),y.2.1,BitVec.ofFin y.2.2),?_⟩
      let L := jointRecoveryLayout (q:=q) left right dl dr t copies₀ bits₀ m n r hq
      have hy := congrArg Subtype.val (L.apply_symm_apply ⟨y,clean.1⟩)
      change (((y.1.1.1,((residueName n (y.1.1.2.1.1.toNat : ZMod q),y.1.1.2.1.2),y.1.1.2.2)),y.1.2),y.2) = y at hy
      rw [clean.2.1,clean.2.2.1,clean.2.2.2] at hy
      exact hy
    · rfl

variable [NeZero (left.length+right.length)]

/-- No postselection. Recovery on the entire padded frame is exactly the
embedding of the state used by the coherent error calculation, for every tape. -/
theorem jointBeforeSpectral_eq_embed (seeds : Tape (Seeds left right dl dr) t)
    (hl : dl ≤ left.length) (hr : dr ≤ right.length) :
    jointBeforeSpectral left right dl dr t copies₀ bits₀ m n r seeds hl hr hq
        (jointNativeCleanSource left right dl dr t m n r ell) =
      embedState (cleanRecoveryColumn left right dl dr t ell m n r hq)
        (physicalBefore left right dl dr t seeds hl hr ell m n r hq) := by
  apply eq_embed_of_mass _ (cleanRecoveryColumn_injective left right dl dr t ell m n r hq)
  · intro x
    rfl
  · rw [physicalBefore_mass]
    unfold jointBeforeSpectral
    dsimp only
    rw [Unitary.mass_preserved,Unitary.mass_preserved,Unitary.mass_preserved,
      jointNativeCleanSource_eq_embed left right dl dr t ell m n r hq,
      embedState_mass _ (cleanRecoveryColumn_injective left right dl dr t ell m n r hq)]
    exact QRACMTotalPreparation.initialWord_mass _ _ _ _
      (wordName_injective left bits₀ (by omega)) (wordName_injective right bits₀ (by omega)) ell

end
end PESS.QRACMPrepared
