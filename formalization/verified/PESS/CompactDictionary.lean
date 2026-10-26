module

public import PESS.SortedDictionary
public import PESS.SearchExecution
public import Mathlib.Data.Fintype.EquivFin

@[expose] public section

/-!
# Compact witness access through an actual fixed dictionary

A split domain has a literal partial decoder and a unique decomposition.
The prepared left array performs binary lookup; invalid boundary pairs
are rejected by the decoder. Target fibers are in bijection with marked
right tuples. Direct pair-search positions are in bijection with ordered
collision pairs, including multiplicities.
-/

namespace PESS.CompactDictionary

open scoped BigOperators

structure Split (X L R K : Type*) [AddGroup K] where
  encode : X → L × R
  decode : L × R → Option X
  decode_encode : ∀ x, decode (encode x) = some x
  encode_decode : ∀ l r x, decode (l, r) = some x → encode x = (l, r)
  value : X → K
  leftKey : L → K
  rightKey : R → K
  additive : ∀ x, value x = leftKey (encode x).1 + rightKey (encode x).2

variable {X L R K : Type*} [AddGroup K]

namespace Split

theorem encode_injective (D : Split X L R K) : Function.Injective D.encode := by
  intro x y hxy
  have h := congrArg D.decode hxy
  simpa only [D.decode_encode, Option.some.injEq] using h

end Split

variable (D : Split X L R K) (code : K → ℤ) (hcode : Function.Injective code)
  (leftInputs : List L) (hcomplete : ∀ l, l ∈ leftInputs)

def prepared : SortedDictionary.Prepared L := SortedDictionary.prepare (fun l => code (D.leftKey l)) leftInputs

def recover (target : K) (r : R) : Option X :=
  (SortedDictionary.lookup (fun l => code (D.leftKey l)) (prepared D code leftInputs)
    (code (target - D.rightKey r))).bind (fun l => D.decode (l, r))

include hcode hcomplete

theorem recover_iff (hclean : (prepared D code leftInputs).collision = none)
    (target : K) (r : R) (x : X) :
    recover D code leftInputs target r = some x ↔
      (D.encode x).2 = r ∧ D.value x = target := by
  unfold recover
  rw [Option.bind_eq_some_iff]
  constructor
  · rintro ⟨l, hl, hx⟩
    have hk := (SortedDictionary.lookup_correct (fun l => code (D.leftKey l)) leftInputs
      hclean (code (target - D.rightKey r)) l).mp hl
    have he := D.encode_decode l r x hx
    refine ⟨by rw [he], ?_⟩
    rw [D.additive, he]
    exact (congrArg (fun k => k + D.rightKey r) (hcode hk.2)).trans
      (sub_add_cancel target (D.rightKey r))
  · rintro ⟨hr, hx⟩
    refine ⟨(D.encode x).1, ?_, ?_⟩
    · apply (SortedDictionary.lookup_correct (fun l => code (D.leftKey l)) leftInputs
        hclean _ _).mpr
      refine ⟨hcomplete _, ?_⟩
      apply congrArg code
      rw [← hx, D.additive, hr, add_sub_cancel_right]
    · have he : ((D.encode x).1, r) = D.encode x := by rw [← hr]
      rw [he, D.decode_encode]

theorem recover_injective_on_output
    (hclean : (prepared D code leftInputs).collision = none)
    (target : K) (r s : R) (x : X)
    (hr : recover D code leftInputs target r = some x)
    (hs : recover D code leftInputs target s = some x) : r = s := by
  have h1 := (recover_iff D code hcode leftInputs hcomplete hclean target r x).mp hr
  have h2 := (recover_iff D code hcode leftInputs hcomplete hclean target s x).mp hs
  exact h1.1.symm.trans h2.1

/-- Two target preimages require two different right tuples if the left array is unique. -/
theorem two_right_witnesses (hclean : (prepared D code leftInputs).collision = none)
    (target : K) (x y : X) (hne : x ≠ y) (hx : D.value x = target) (hy : D.value y = target) :
    (D.encode x).2 ≠ (D.encode y).2 ∧
      recover D code leftInputs target (D.encode x).2 = some x ∧
      recover D code leftInputs target (D.encode y).2 = some y := by
  have hxr := (recover_iff D code hcode leftInputs hcomplete hclean target _ x).mpr ⟨rfl, hx⟩
  have hyr := (recover_iff D code hcode leftInputs hcomplete hclean target _ y).mpr ⟨rfl, hy⟩
  refine ⟨?_, hxr, hyr⟩
  intro heq
  rw [heq, hyr] at hxr
  exact hne (Option.some.inj hxr).symm

omit hcomplete in
/-- A fixed right-zero embedding turns every internal dictionary collision into a full collision. -/
theorem internal_collision_lifts (zeroRight : R) (embed : L → X)
    (hembed : ∀ l, D.encode (embed l) = (l, zeroRight))
    (hn : leftInputs.Nodup) (l r : L)
    (h : (prepared D code leftInputs).collision = some (l, r)) :
    embed l ≠ embed r ∧ D.value (embed l) = D.value (embed r) := by
  have hs := SortedDictionary.prepare_sound (fun l => code (D.leftKey l)) leftInputs hn l r h
  constructor
  · intro heq
    have he := congrArg D.encode heq
    rw [hembed, hembed] at he
    exact hs.2.2.1 (congrArg Prod.fst he)
  · rw [D.additive, D.additive, hembed, hembed, hcode hs.2.2.2]

section Finite

variable [DecidableEq X]

/-- Marks in the actual pair-search domain `X × R`. -/
def pairMarked (u : X × R) : Bool :=
  match recover D code leftInputs (D.value u.1) u.2 with
  | none => false
  | some y => decide (u.1 ≠ y)

/-- The unique search position belonging to an ordered collision pair. -/
def pairPosition (xy : X × X) : X × R := (xy.1, (D.encode xy.2).2)

theorem pairPosition_marked (hclean : (prepared D code leftInputs).collision = none)
    (x y : X) (hne : x ≠ y) (heq : D.value x = D.value y) :
    pairMarked D code leftInputs (pairPosition D (x, y)) = true := by
  have hrec := (recover_iff D code hcode leftInputs hcomplete hclean (D.value x)
    (D.encode y).2 y).mpr ⟨rfl, heq.symm⟩
  simp [pairMarked, pairPosition, hrec, hne]

theorem pairMarked_iff (hclean : (prepared D code leftInputs).collision = none)
    (u : X × R) : pairMarked D code leftInputs u = true ↔
      ∃ y, u.1 ≠ y ∧ D.value u.1 = D.value y ∧ (D.encode y).2 = u.2 := by
  unfold pairMarked
  cases hr : recover D code leftInputs (D.value u.1) u.2 with
  | none =>
    simp only [Bool.false_eq_true, false_iff, not_exists, not_and]
    intro y hne heq hright
    have hy := (recover_iff D code hcode leftInputs hcomplete hclean (D.value u.1) u.2 y).mpr
      ⟨hright, heq.symm⟩
    simp [hr] at hy
  | some y =>
    have hy := (recover_iff D code hcode leftInputs hcomplete hclean (D.value u.1) u.2 y).mp hr
    simp only [decide_eq_true_eq]
    constructor
    · intro hne
      exact ⟨y, hne, hy.2.symm, hy.1⟩
    · rintro ⟨z, hne, heq, hz⟩
      have hzrec := (recover_iff D code hcode leftInputs hcomplete hclean (D.value u.1) u.2 z).mpr
        ⟨hz, heq.symm⟩
      rw [hr] at hzrec
      exact (Option.some.inj hzrec) ▸ hne


section Counting

variable [Fintype X] [Fintype R] [DecidableEq K]

omit [Fintype X] [Fintype R] [DecidableEq K] in
/-- Exactly one marked right-search position per ordered collision pair. -/
theorem pairPosition_bijective
    (hclean : (prepared D code leftInputs).collision = none) :
    Function.Bijective (fun xy : {xy : X × X // xy.1 ≠ xy.2 ∧ D.value xy.1 = D.value xy.2} =>
      (⟨pairPosition D xy.val, pairPosition_marked D code hcode leftInputs hcomplete hclean
        xy.val.1 xy.val.2 xy.property.1 xy.property.2⟩ :
          {u : X × R // pairMarked D code leftInputs u = true})) := by
  constructor
  · intro x y hxy
    have hv := congrArg Subtype.val hxy
    have hx := congrArg (fun u : X × R => u.1) hv
    have hr := congrArg (fun u : X × R => u.2) hv
    change x.val.1 = y.val.1 at hx
    change (D.encode x.val.2).2 = (D.encode y.val.2).2 at hr
    have h1 := (recover_iff D code hcode leftInputs hcomplete hclean (D.value x.val.1)
      (D.encode x.val.2).2 x.val.2).mpr ⟨rfl, x.property.2.symm⟩
    have h2 := (recover_iff D code hcode leftInputs hcomplete hclean (D.value x.val.1)
      (D.encode y.val.2).2 y.val.2).mpr ⟨rfl, by rw [hx]; exact y.property.2.symm⟩
    rw [hr, h2] at h1
    apply Subtype.ext
    exact Prod.ext hx (Option.some.inj h1).symm
  · intro u
    obtain ⟨y, hne, heq, hr⟩ :=
      (pairMarked_iff D code hcode leftInputs hcomplete hclean u.val).mp u.property
    refine ⟨⟨(u.val.1, y), hne, heq⟩, ?_⟩
    apply Subtype.ext
    exact Prod.ext rfl hr

theorem ordered_collision_count
    (hclean : (prepared D code leftInputs).collision = none) :
    Fintype.card {u : X × R // pairMarked D code leftInputs u = true} =
      Fintype.card {xy : X × X // xy.1 ≠ xy.2 ∧ D.value xy.1 = D.value xy.2} := by
  symm
  exact Fintype.card_congr (Equiv.ofBijective _
    (pairPosition_bijective D code hcode leftInputs hcomplete hclean))

end Counting

section QuantumWitnesses

variable [Fintype R] [Nonempty R] [DecidableEq R]

def found (target : K) (r : R) : Bool := (recover D code leftInputs target r).isSome

/-- The two compact searches use precisely the already verified quantum search. -/
noncomputable def compactPairWeight (target : K) (r s : R) : ℝ :=
  SearchExecution.pairWeight (found D code leftInputs target) true r s

omit [DecidableEq X] in
theorem compactPairWeight_valid
    (hclean : (prepared D code leftInputs).collision = none) (target : K) (r s : R)
    (h : compactPairWeight D code leftInputs target r s ≠ 0) :
    ∃ x y, recover D code leftInputs target r = some x ∧
      recover D code leftInputs target s = some y ∧
      x ≠ y ∧ D.value x = target ∧ D.value y = target := by
  obtain ⟨hr, hs, hrs⟩ := SearchExecution.pairWeight_valid
    (found D code leftInputs target) true r s h
  obtain ⟨x, hx⟩ := Option.isSome_iff_exists.mp hr
  obtain ⟨y, hy⟩ := Option.isSome_iff_exists.mp hs
  have hxt := (recover_iff D code hcode leftInputs hcomplete hclean target r x).mp hx
  have hyt := (recover_iff D code hcode leftInputs hcomplete hclean target s y).mp hy
  refine ⟨x, y, hx, hy, ?_, hxt.2, hyt.2⟩
  intro heq
  subst y
  exact hrs (hxt.1.symm.trans hyt.1)

omit [DecidableEq X] in
theorem compactPairWeight_success
    (hclean : (prepared D code leftInputs).collision = none) (target : K)
    (htwo : ∃ x y, x ≠ y ∧ D.value x = target ∧ D.value y = target) :
    (1 : ℝ) / 16 ≤ ∑ r, ∑ s, compactPairWeight D code leftInputs target r s := by
  obtain ⟨x, y, hne, hx, hy⟩ := htwo
  obtain ⟨hr, hxrec, hyrec⟩ :=
    two_right_witnesses D code hcode leftInputs hcomplete hclean target x y hne hx hy
  apply SearchExecution.pairWeight_success
  exact ⟨(D.encode x).2, (D.encode y).2, hr,
    by simp [found, hxrec], by simp [found, hyrec]⟩

end QuantumWitnesses

end Finite

end PESS.CompactDictionary
