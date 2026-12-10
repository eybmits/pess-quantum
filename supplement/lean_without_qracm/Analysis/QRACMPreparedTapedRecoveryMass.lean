import Analysis.QRACMPreparedTapedRecovery

/-! Born mass is preserved on the full prepared recovery space, without
restricting the initial trial, sector or old-word registers. -/
namespace PESS.QRACMPrepared

open QuantumAmplification WindowCappedHalves WindowCappedTables DenseAlgorithmTape
open SearchExecution SearchReindex PaperWindowTickets QuantumAngleCircuit QuantumAngleWorkspace
open scoped BigOperators

noncomputable section

set_option maxHeartbeats 1500000

private theorem mass_reindex {A B : Type} [Fintype A] [Fintype B] (e : A ≃ B) (v : State B) :
    mass (v ∘ e) = mass v := e.sum_comp (fun b => Complex.normSq (v b))

variable {q : ℕ} [NeZero q]
variable (left right : List ℕ) (dl dr t : ℕ)

/-- The measured search-stage normalization also holds for arbitrary
coherent mixtures of tickets and input sectors. -/
theorem paddedTapeStage_mass [Nonempty (TapeAddress (q:=q) left right dl dr t)]
    (rank : TapeRank (q:=q) left right dl dr t) (seeds : Tape (Seeds left right dl dr) t)
    (hl : dl≤left.length) (hr : dr≤right.length) (k : ℕ) (v : State (TapeSearch (q:=q) left right dl dr t)) :
    mass (paddedTapeStage left right dl dr t rank seeds k v) = mass v := by
  unfold mass
  rw [Fintype.sum_prod_type (f:=fun a => Complex.normSq (paddedTapeStage left right dl dr t rank seeds k v a)),
    Fintype.sum_prod_type (f:=fun a => Complex.normSq (v a))]
  apply Finset.sum_congr rfl
  intro h _
  rw [Fintype.sum_prod_type (f:=fun a => Complex.normSq (paddedTapeStage left right dl dr t rank seeds k v (h,a))),
    Fintype.sum_prod_type (f:=fun a => Complex.normSq (v (h,a)))]
  apply Finset.sum_congr rfl
  intro j _
  have he (a : SearchBasis (TapeAddress (q:=q) left right dl dr t)) :=
    paddedTapeStage_correct left right dl dr t rank seeds k hl hr (wordName 1) (wordName 1) v (h,j,a)
  simp_rw [he]
  by_cases hk : k<j.val
  · simp only [hk,ite_true]
    change mass (step uniformSource (markWith rank (fun a =>
      (tapedCheck left right dl dr t seeds (wordName 1) (wordName 1) (h,a)).isSome))
      (fun a => v (h,j,a))) = mass (fun a => v (h,j,a))
    rw [step,sourceReflect_mass _ _ uniformSource_mass,phaseFlip_mass]
  · simp [hk]

theorem nativeTapeStages_mass [Nonempty (TapeAddress (q:=q) left right dl dr t)]
    (rank : TapeRank (q:=q) left right dl dr t) (seeds : Tape (Seeds left right dl dr) t)
    (hl : dl≤left.length) (hr : dr≤right.length)
    (k : ℕ) (hk : k≤searchCap (TapeAddress (q:=q) left right dl dr t))
    (v : State (TapeSearch (q:=q) left right dl dr t)) :
    mass (nativeTapeStages left right dl dr t rank seeds k v) = mass v := by
  rw [nativeTapeStages_correct left right dl dr t rank seeds k hk]
  clear hk
  induction k with
  | zero => rfl
  | succ k ih =>
    rw [paddedTapeStages,paddedTapeStage_mass left right dl dr t rank seeds hl hr,ih]

theorem nativeTapeUndo_mass [Nonempty (TapeAddress (q:=q) left right dl dr t)]
    (rank : TapeRank (q:=q) left right dl dr t) (seeds : Tape (Seeds left right dl dr) t)
    (hl : dl≤left.length) (hr : dr≤right.length)
    (k : ℕ) (hk : k≤searchCap (TapeAddress (q:=q) left right dl dr t))
    (v : State (TapeSearch (q:=q) left right dl dr t)) :
    mass (nativeTapeUndo left right dl dr t rank seeds k v) = mass v := by
  have h := nativeTapeStages_mass left right dl dr t rank seeds hl hr k hk
    (nativeTapeUndo left right dl dr t rank seeds k v)
  rw [nativeTapeStages_correct left right dl dr t rank seeds k hk,
    nativeTapeUndo_correct left right dl dr t rank seeds k hk,
    (paddedTapeUndoStages_inverse left right dl dr t rank seeds hl hr k).2 v] at h
  rw [nativeTapeUndo_correct left right dl dr t rank seeds k hk]
  exact h.symm

private abbrev TrialSpectator {copies : ℕ} (i : Fin copies) (b : ℕ) :=
  ({j : Fin copies // j≠i} → TicketSpace (RecoveryAddress (q:=q) left right dl dr t)) × Word b

private def splitTrial {copies b : ℕ} (i : Fin copies) :
    TapedRecoveryShape (q:=q) left right dl dr t copies b ≃
      TapeSearch (q:=q) left right dl dr t × TrialSpectator (q:=q) left right dl dr t i b where
  toFun x := ((x.1.1,x.1.2 i),(fun j => x.1.2 j.val,x.2))
  invFun x := ((x.1.1,(fun j => if h : j=i then x.1.2 else x.2.1 ⟨j,h⟩)),x.2.2)
  left_inv := by
    rintro ⟨⟨a,tickets⟩,mask⟩
    have he : (fun j => if j=i then tickets i else tickets j) = tickets := by
      funext j
      by_cases h : j=i <;> simp [h]
    exact congrArg (fun u => ((a,u),mask)) he
  right_inv := by
    rintro ⟨⟨a,choice⟩,other,mask⟩
    change ((a,(if h : i=i then choice else other ⟨i,h⟩)),
      (fun j : {j : Fin copies // j≠i} => if h : j.val=i then choice else other ⟨j.val,h⟩),mask) =
      ((a,choice),other,mask)
    rw [dite_eq_left rfl]
    congr 2
    funext j
    simp [j.property]

private theorem tapedRecoveryTrial_mass {copies b : ℕ} (i : Fin copies)
    (op : State (TapeSearch (q:=q) left right dl dr t) → State (TapeSearch (q:=q) left right dl dr t))
    (normalized : ∀ s, mass (op s)=mass s) (v : State (TapedRecoveryShape (q:=q) left right dl dr t copies b)) :
    mass (tapedRecoveryTrial left right dl dr t i op v)=mass v := by
  let e := splitTrial (q:=q) (b:=b) left right dl dr t i
  rw [← mass_reindex e.symm,← mass_reindex e.symm (v:=v)]
  unfold mass
  simp only [Function.comp_apply]
  rw [Fintype.sum_prod_type (f:=fun x => Complex.normSq (tapedRecoveryTrial left right dl dr t i op v (e.symm x))),
    Fintype.sum_prod_type (f:=fun x => Complex.normSq (v (e.symm x))),
    Finset.sum_comm (f:=fun a tail => Complex.normSq (tapedRecoveryTrial left right dl dr t i op v (e.symm (a,tail)))),
    Finset.sum_comm (f:=fun a tail => Complex.normSq (v (e.symm (a,tail))))]
  apply Finset.sum_congr rfl
  intro tail _
  have he (a : TapeSearch (q:=q) left right dl dr t) :
      tapedRecoveryTrial left right dl dr t i op v (e.symm (a,tail)) = op (fun x => v (e.symm (x,tail))) a := by
    unfold tapedRecoveryTrial
    have h : (e.symm (a,tail)).1.2 i = a.2 := by simp [e,splitTrial]
    rw [h]
    congr 1
    funext x
    congr 2
    apply Prod.ext
    · rfl
    · funext j
      by_cases h : j=i <;> simp [e,splitTrial,h]
  simp only [he]
  exact normalized (fun a => v (e.symm (a,tail)))

private theorem nativeTrialXor_mass {X : Type} [Fintype X] {copies b : ℕ} [NeZero b]
    (candidates : X → Fin copies → Option (BitVec b)) (v : State (X × Word b)) :
    mass (nativeTrialXor candidates v)=mass v := by
  let f : X × Word b → X × Word b := fun x => (x.1,wordXor x.2 (firstWord (List.ofFn (candidates x.1))).toFin)
  have hinv : Function.Involutive f := fun x => by simp [f,wordXor_cancel]
  let e : (X × Word b) ≃ (X × Word b) := ⟨f,f,hinv,hinv⟩
  rw [nativeTrialXor_correct]
  exact mass_reindex e v

private theorem mass_foldl {X I : Type} [Fintype X] (is : List I) (f : I → State X → State X)
    (h : ∀ i v, mass (f i v)=mass v) (v : State X) : mass (is.foldl (fun u i => f i u) v)=mass v := by
  induction is generalizing v with
  | nil => rfl
  | cons i rest ih => rw [List.foldl_cons,ih,h]

private theorem mass_foldr {X I : Type} [Fintype X] (is : List I) (f : I → State X → State X)
    (h : ∀ i v, mass (f i v)=mass v) (v : State X) : mass (is.foldr f v)=mass v := by
  induction is with
  | nil => rfl
  | cons i rest ih => rw [List.foldr_cons,h,ih]

/-- Full search/copy/reverse retains all Born mass, including in sectors
where the supplied table tape returns no checked word. -/
theorem nativeTapedRecovery_mass [Nonempty (RecoveryAddress (q:=q) left right dl dr t)]
    (copies b : ℕ) [NeZero b] (seeds : Tape (Seeds left right dl dr) t)
    (hl : dl≤left.length) (hr : dr≤right.length)
    (v : State (TapedRecoveryShape (q:=q) left right dl dr t copies b)) :
    mass (nativeTapedRecovery left right dl dr t copies b seeds v)=mass v := by
  let rank := tapeAddressOrder (q:=q) left right dl dr t
  let k := searchCap (RecoveryAddress (q:=q) left right dl dr t)
  have f := nativeTapeStages_mass left right dl dr t rank seeds hl hr k (Nat.le_refl _)
  have r := nativeTapeUndo_mass left right dl dr t rank seeds hl hr k (Nat.le_refl _)
  unfold nativeTapedRecovery
  dsimp only
  rw [mass_foldr _ _ (fun i => tapedRecoveryTrial_mass left right dl dr t i _ r),nativeTrialXor_mass,
    mass_foldl _ _ (fun i => tapedRecoveryTrial_mass left right dl dr t i _ f)]

end
end PESS.QRACMPrepared
