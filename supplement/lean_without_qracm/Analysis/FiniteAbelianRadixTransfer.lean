import Analysis.FiniteAbelianRadixNative
import Analysis.FiniteAbelianLoaderExecution

/-! Move the amplified rank into separate binary coordinate wires. Each
coordinate is computed by native division and remainder. A native weighted
sum erases the old rank, preserving interference for coordinate readout. -/
namespace PESS.FiniteAbelianRadixTransfer
open scoped BigOperators
open QuantumAmplification QuantumAngleCircuit QuantumAngleWorkspace QuantumPaddedExecution
open FiniteAbelianRadixPrograms FiniteAbelianRadixNative FiniteAbelianCoefficients FiniteAbelianUniform
noncomputable section
open Classical
set_option maxHeartbeats 1500000
variable {k m : ℕ} (q : Fin k → ℕ) [∀ i,NeZero (q i)]

abbrev row := Fin k → Word (w q)
def names (s : Group q) : row q := fun i => number (w q) (s i).val
def extract (j : Fin (R q)) : row q := fun i => number (w q) (FiniteAbelianDigitProgram.digit q j.val i)

def atIndex (i : Fin k) (v : State (Fin (R q) × row q)) : State (Fin (R q) × row q) := fun x =>
  copyDigit q i (fun (t : Fin (R q) × (Word (w q) × Unit)) => v (t.1,Function.update x.2 i t.2.1))
    (x.1,x.2 i,())

theorem atIndex_eq (i : Fin k) (v : State (Fin (R q) × row q)) (x : Fin (R q) × row q) :
    atIndex q i v x=v (x.1,Function.update x.2 i (wordXor (x.2 i) (extract q x.1 i))) := by
  simp only [atIndex,copyDigit_correct,extract]

def scatter : List (Fin k) → State (Fin (R q) × row q) → State (Fin (R q) × row q)
  | [],v => v
  | i::is,v => scatter is (atIndex q i v)

theorem scatter_eq (is : List (Fin k)) (hn : is.Nodup) (v : State (Fin (R q) × row q)) (x : Fin (R q) × row q) :
    scatter q is v x = v (x.1,fun j => if j∈is then wordXor (x.2 j) (extract q x.1 j) else x.2 j) := by
  induction is generalizing v with
  | nil => simp [scatter]
  | cons i is ih =>
    rw [scatter,ih (List.nodup_cons.mp hn).2,atIndex_eq]
    apply congrArg v
    refine Prod.ext ?_ ?_
    · rfl
    funext j
    by_cases h : j=i
    · subst j; simp [(List.nodup_cons.mp hn).1]
    · simp [h]

omit [∀ i,NeZero (q i)] in
private theorem xor_zero (x y : Word (w q)) : wordXor x y=0 ↔ x=y := by
  constructor
  · intro h
    have := wordXor_cancel x y
    rwa [h,wordXor_zero_left,eq_comm] at this
  · rintro rfl
    exact Fin.ext (by simp [wordXor])

def blank (v : State (Fin (R q))) : State (Fin (R q) × row q) := fun x => if x.2=0 then v x.1 else 0

def rows (v : State (Fin (R q))) := scatter q (List.finRange k) (blank q v)

theorem rows_correct (v : State (Fin (R q))) (r : Fin (R q)) (s : row q) :
    rows q v (r,s) = if s=extract q r then v r else 0 := by
  rw [rows,scatter_eq _ _ (List.nodup_finRange _)]
  simp only [List.mem_finRange,ite_true,blank]
  have h : (fun i => wordXor (s i) (extract q r i))=0 ↔ s=extract q r := by
    constructor
    · intro he; funext i; exact (xor_zero q _ _).mp (congrFun he i)
    · rintro rfl; funext i; exact (xor_zero q _ _).mpr rfl
  simp only [h]

omit [∀ i,NeZero (q i)] in
private theorem fullRange : R q<2^w q :=
  (Nat.lt_size_self _).trans_le (Nat.pow_le_pow_right (by decide)
    (by unfold w FiniteAbelianDigitProgram.rangeBits; omega))

private theorem names_inj : Function.Injective (names q) := by
  intro s t h
  funext i
  apply ZMod.val_injective
  have he := congrArg Fin.val (congrFun h i)
  simpa only [names,number,BitVec.val_toFin,BitVec.toNat_ofNat,
    Nat.mod_eq_of_lt (digit_fit q s i),Nat.mod_eq_of_lt (digit_fit q t i)] using he

def addr (s : Group q) : Fin (R q) :=
  ⟨((digits q).symm s).val,((digits q).symm s).isLt.trans_le (sourceDimension_bounds _).1⟩

private theorem named (r : Fin (R q)) (h : r.val<Q q) : extract q r=names q (digits q ⟨r.val,h⟩) := by
  funext i
  simp only [extract,names,FiniteAbelianDigitProgram.digits_val]

theorem valid_wires (v : State (Fin (R q))) (hv : ∀j,Q q≤j.val → v j=0)
    (r : Fin (R q)) (s : row q) (hs : ∀ x,s≠names q x) : rows q v (r,s)=0 := by
  rw [rows_correct]
  by_cases h : r.val<Q q
  · rw [named q r h,ite_eq_right (hs _)]
  · simp [hv r (by omega)]

def beforeErase (v : State (Fin (R q))) : State (Group q × (Word (w q) × Unit)) := fun x =>
  if h : x.2.1.val<R q then rows q v (⟨x.2.1.val,h⟩,names q x.1) else 0

private theorem before_eq (v : State (Fin (R q))) (hv : ∀j,Q q≤j.val → v j=0)
    (s : Group q) (r : Word (w q)) :
    beforeErase q v (s,r,())=if r=number (w q) (addr q s).val then v (addr q s) else 0 := by
  let j := addr q s
  have read : (number (w q) j.val).val=j.val := Nat.mod_eq_of_lt (j.isLt.trans (fullRange q))
  by_cases h : r=number (w q) j.val
  · subst r
    simp only [beforeErase,read,j.isLt,dite_eq_left,rows_correct]
    have hq : j.val<Q q := ((digits q).symm s).isLt
    have H := named q j hq
    have hx : digits q ⟨j.val,hq⟩=s := (digits q).apply_symm_apply s
    rw [hx] at H
    simp [j,H]
  · rw [ite_eq_right h]
    unfold beforeErase
    split
    next ht =>
      rw [rows_correct]
      split
      next he =>
        by_contra hn
        have hq : r.val<Q q := by by_contra! hbad; exact hn (hv _ hbad)
        have eq := (names_inj q) (he.trans (named q ⟨r.val,ht⟩ hq))
        have hr : r.val = j.val := by
          have hr' := congrArg (fun z => ((digits q).symm z).val) eq
          simpa [j,addr] using hr'.symm
        exact h (Fin.ext (hr.trans read.symm))
      next => rfl
    next => rfl

def moved (v : State (Fin (R q))) := copyRank q (beforeErase q v)

theorem moved_clean (v : State (Fin (R q))) (hv : ∀ j,Q q≤j.val → v j=0) (s : Group q) (r : Word (w q)) :
    moved q v (s,r,()) = if r=0 then v (addr q s) else 0 := by
  rw [moved,copyRank_correct]
  dsimp only
  rw [before_eq q v hv]
  let t := number (w q) (addr q s).val
  have h : wordXor r t=t ↔ r=0 := by
    constructor
    · intro eq
      have hh := wordXor_cancel r t
      rw [eq,(xor_zero q t t).mpr rfl] at hh
      exact hh.symm
    · rintro rfl; exact wordXor_zero_left t
  change (if wordXor r t=t then _ else _) = _
  simp only [h]

end
end PESS.FiniteAbelianRadixTransfer
