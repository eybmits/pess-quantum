module

public import PESS.CorePartitionChain

@[expose] public section

open scoped BigOperators

namespace PESS.CorePartition

open PESS.CarryCore PESS.MixedRadix PESS.MixedRadixCarry PESS.KernelStructure
open PESS.KernelDomain PESS.KernelLifting PESS.StabilityFourier PESS.StabilityProfile

variable {m : ℕ}

def widen {d : Fin m → ℕ} {i : Fin m} {v w : ℕ} (hvw : v ≤ w)
    (x : LowDigits d i v) : LowDigits d i w :=
  ⟨x.val, x.property.1, lt_of_lt_of_le x.property.2.1 hvw, x.property.2.2⟩

theorem widen_injective {d : Fin m → ℕ} {i : Fin m} {v w : ℕ} (hvw : v ≤ w) :
    Function.Injective (widen (d := d) (i := i) hvw) := by
  intro x y h
  exact Subtype.ext (congrArg (fun z : LowDigits d i w => z.val) h)

abbrev EdgeInput (d : Fin m → ℕ) (i : Fin m) (b : Scale d i) (q r : MacroBox d i b) :=
  LowDigits d i (width d i b q) ⊕ LowDigits d i (width d i b r)

def edgeLift (d : Fin m → ℕ) (i : Fin m) (b : Scale d i) (q r : MacroBox d i b) :
    EdgeInput d i b q r → DigitBox d
  | .inl u => embed d i b q u
  | .inr v => embed d i b r v

theorem embed_injective (d : Fin m → ℕ) (i : Fin m) (b : Scale d i) (q : MacroBox d i b) :
    Function.Injective (embed d i b q) := by
  intro x y heq
  apply Subtype.ext
  funext h
  have hc := congrArg (fun z : DigitBox d => z.val h) heq
  change x.val h + base d i b q h = y.val h + base d i b q h at hc
  omega

theorem edgeLift_injective (d : Fin m → ℕ) (i : Fin m) (b : Scale d i)
    (q r : MacroBox d i b) (hne : q ≠ r) : Function.Injective (edgeLift d i b q r) := by
  intro x y heq
  cases x with
  | inl u =>
      cases y with
      | inl v => exact congrArg Sum.inl (embed_injective d i b q heq)
      | inr v =>
          have hmem := embed_mem d i b q u
          change embed d i b q u = embed d i b r v at heq
          rw [heq] at hmem
          exact False.elim (hne (block_address_unique d i b q r _ hmem (embed_mem d i b r v)))
  | inr u =>
      cases y with
      | inl v =>
          have hmem := embed_mem d i b r u
          change embed d i b r u = embed d i b q v at heq
          rw [heq] at hmem
          exact False.elim (hne (block_address_unique d i b q r _ (embed_mem d i b q v) hmem))
      | inr v => exact congrArg Sum.inr (embed_injective d i b r heq)

theorem edgeLift_image (d : Fin m → ℕ) (i : Fin m) (b : Scale d i) (q r : MacroBox d i b) :
    Finset.univ.image (edgeLift d i b q r) = block d i b q ∪ block d i b r := by
  ext x
  simp only [Finset.mem_image, Finset.mem_univ, true_and, Finset.mem_union]
  constructor
  · rintro ⟨u, hu⟩
    cases u with
    | inl u => exact Or.inl (hu ▸ embed_mem d i b q u)
    | inr v => exact Or.inr (hu ▸ embed_mem d i b r v)
  · intro hx
    rcases hx with hq | hr
    · exact ⟨.inl (decode d i b q x hq), embed_decode d i b q x hq⟩
    · exact ⟨.inr (decode d i b r x hr), embed_decode d i b r x hr⟩

def edgeKey (d : Fin m → ℕ) (a : Fin m → ℤ) (i : Fin m) (b : Scale d i)
    (q r : MacroBox d i b) (u : EdgeInput d i b q r) : ℤ :=
  weightedSum a (edgeLift d i b q r u).val

theorem edgeExcess (d : Fin m → ℕ) (a : Fin m → ℤ) (i : Fin m) (b : Scale d i)
    (q r : MacroBox d i b) (hne : q ≠ r) :
    totalExcess (edgeKey d a i b q r) =
      excess (fun x : DigitBox d => weightedSum a x.val) (block d i b q ∪ block d i b r) := by
  have h := excess_image_of_commuting (f := edgeKey d a i b q r)
    (g := fun x : DigitBox d => weightedSum a x.val)
    (φ := edgeLift d i b q r) (τ := id) Finset.univ
    (edgeLift_injective d i b q r hne) Function.injective_id (fun _ => rfl)
  rw [edgeLift_image] at h
  exact h.symm

theorem width_le_s (d : Fin m → ℕ) (i : Fin m) (b : Scale d i) (q : MacroBox d i b) :
    width d i b q ≤ b.s := by
  unfold width
  split_ifs
  · exact (scale_sizes b).2.1
  · exact le_rfl

/-- Canonical two-layer encoding of an arbitrary adjacent carry edge. -/
def carryEdgeMap (d : Fin m → ℕ) (i : Fin m) (b : Scale d i) (q r : MacroBox d i b) :
    EdgeInput d i b q r → LowDigits d i b.s × Bool
  | .inl u => (widen (width_le_s d i b q) u, false)
  | .inr v => (widen (width_le_s d i b r) v, true)

theorem carryEdgeMap_injective (d : Fin m → ℕ) (i : Fin m) (b : Scale d i)
    (q r : MacroBox d i b) : Function.Injective (carryEdgeMap d i b q r) := by
  intro x y h
  cases x <;> cases y
  · apply congrArg Sum.inl
    exact widen_injective (width_le_s d i b q) (congrArg Prod.fst h)
  · have hc := congrArg Prod.snd h; contradiction
  · have hc := congrArg Prod.snd h; contradiction
  · apply congrArg Sum.inr
    exact widen_injective (width_le_s d i b r) (congrArg Prod.fst h)

/-- The same signed-core translation holds for every actual carry edge,
including arbitrary higher digits and the ragged last block. -/
theorem carryEdge_translation (d : Fin m → ℕ) (a : Fin m → ℤ)
    (i j : Fin m) (b : Scale d i) (q r : MacroBox d i b) (hij : i < j)
    (hmax : ∀h, h < j → q.val h = macroRadix d i b.k h - 1)
    (hr : r.val = incrementCoords q.val j) (u : EdgeInput d i b q r) :
    edgeKey d a i b q r u = weightedSum a (base d i b q) +
      coreKey a d i j b.s (carryEdgeMap d i b q r u) := by
  have hb := congrArg (weightedSum a) (base_carry_identity d i j b q r hij hmax hr)
  simp only [weightedSum_add, weightedSum_afterOffset] at hb
  cases u with
  | inl u =>
      change weightedSum a (embed d i b q u).val = _
      rw [embed_translation]
      simp [carryEdgeMap, coreKey, widen, add_comm]
  | inr v =>
      change weightedSum a (embed d i b r v).val = _
      rw [embed_translation]
      simp only [carryEdgeMap, coreKey, widen, ite_true]
      linarith

/-- A canonical carry core dominates every edge of its carry type. -/
theorem carryEdge_dominates (d : Fin m → ℕ) (a : Fin m → ℤ)
    (i j : Fin m) (b : Scale d i) (q r : MacroBox d i b) (hne : q ≠ r) (hij : i < j)
    (hmax : ∀h, h < j → q.val h = macroRadix d i b.k h - 1)
    (hr : r.val = incrementCoords q.val j) :
    excess (fun x : DigitBox d => weightedSum a x.val) (block d i b q ∪ block d i b r) ≤
      totalExcess (coreKey a d i j b.s) := by
  rw [← edgeExcess d a i b q r hne]
  apply totalExcess_embedding (φ := carryEdgeMap d i b q r)
    (τ := fun z : ℤ => z - weightedSum a (base d i b q))
    (carryEdgeMap_injective d i b q r)
  · intro x y heq; dsimp only at heq; omega
  · intro x
    have h := carryEdge_translation d a i j b q r hij hmax hr x
    omega


/-- Shift the crossing digit by one regular-block width. -/
def shiftLow {d : Fin m → ℕ} {i : Fin m} {v s : ℕ} (t : ℕ) (hvs : v ≤ s)
    (x : LowDigits d i v) : LowDigits d i (t + s) := by
  refine ⟨fun h => x.val h + if h = i then t else 0, ?_, ?_, ?_⟩
  · intro h hlo
    have hne : h ≠ i := ne_of_lt hlo
    simpa only [ite_eq_right hne, Nat.add_zero] using x.property.1 h hlo
  · simp only [ite_true]
    have hx := x.property.2.1
    omega
  · intro h hhi
    have hne : h ≠ i := ne_of_gt hhi
    simp only [ite_eq_right hne, Nat.add_zero, x.property.2.2 h hhi]

theorem shiftLow_injective {d : Fin m → ℕ} {i : Fin m} {v s : ℕ}
    (t : ℕ) (hvs : v ≤ s) : Function.Injective (shiftLow (d := d) (i := i) t hvs) := by
  intro x y heq
  apply Subtype.ext
  funext h
  have hh := congrArg (fun z : LowDigits d i (t + s) => z.val h) heq
  change x.val h + _ = y.val h + _ at hh
  omega

theorem shiftLow_sum (d : Fin m → ℕ) (a : Fin m → ℤ) (i : Fin m) {v s : ℕ}
    (t : ℕ) (hvs : v ≤ s) (x : LowDigits d i v) :
    weightedSum a (shiftLow t hvs x).val = weightedSum a x.val + (t : ℤ) * a i := by
  change weightedSum a (fun h => x.val h + if h = i then t else 0) = _
  rw [weightedSum_add]
  simp [weightedSum, mul_ite, mul_comm]

def internalEdgeMap (d : Fin m → ℕ) (i : Fin m) (b : Scale d i)
    (q r : MacroBox d i b) : EdgeInput d i b q r → LowDigits d i (b.t + b.s)
  | .inl u => widen (le_trans (width_le_s d i b q) (Nat.le_add_left _ _)) u
  | .inr v => shiftLow b.t (width_le_s d i b r) v

theorem internalEdgeMap_injective (d : Fin m → ℕ) (i : Fin m) (b : Scale d i)
    (q r : MacroBox d i b) (hq : width d i b q = b.t) :
    Function.Injective (internalEdgeMap d i b q r) := by
  intro x y heq
  cases x with
  | inl u =>
      cases y with
      | inl v =>
          apply congrArg Sum.inl
          exact widen_injective (le_trans (width_le_s d i b q) (Nat.le_add_left _ _)) heq
      | inr v =>
          have h := congrArg (fun z : LowDigits d i (b.t + b.s) => z.val i) heq
          change u.val i = v.val i + (if i = i then b.t else 0) at h
          simp only [ite_true] at h
          have hu := u.property.2.1
          omega
  | inr u =>
      cases y with
      | inl v =>
          have h := congrArg (fun z : LowDigits d i (b.t + b.s) => z.val i) heq
          change u.val i + (if i = i then b.t else 0) = v.val i at h
          simp only [ite_true] at h
          have hv := v.property.2.1
          omega
      | inr v =>
          apply congrArg Sum.inr
          exact shiftLow_injective b.t (width_le_s d i b r) heq

theorem base_internal_weighted (d : Fin m → ℕ) (a : Fin m → ℤ)
    (i : Fin m) (b : Scale d i) (q r : MacroBox d i b)
    (hr : r.val = incrementCoords q.val i) :
    weightedSum a (base d i b r) = weightedSum a (base d i b q) + (b.t : ℤ) * a i := by
  have heach : ∀h, a h * (base d i b r h : ℤ) - a h * (base d i b q h : ℤ) =
      if h = i then (b.t : ℤ) * a i else 0 := by
    intro h
    by_cases hlo : h < i
    · have hne : h ≠ i := ne_of_lt hlo
      simp [base, hlo, hne]
    · by_cases heq : h = i
      · subst h
        have hi := congrFun hr i
        simp only [incrementCoords, lt_self_iff_false, ite_false, ite_true] at hi
        simp only [base, lt_self_iff_false, ite_false, ite_true, hi]
        push_cast
        ring
      · have hh := congrFun hr h
        simp only [incrementCoords, ite_eq_right hlo, ite_eq_right heq] at hh
        simp [base, hlo, heq, hh]
  have hs : weightedSum a (base d i b r) - weightedSum a (base d i b q) = (b.t : ℤ) * a i := by
    unfold weightedSum
    rw [← Finset.sum_sub_distrib]
    simp_rw [heach]
    simp
  omega

theorem internalEdge_translation (d : Fin m → ℕ) (a : Fin m → ℤ)
    (i : Fin m) (b : Scale d i) (q r : MacroBox d i b)
    (hr : r.val = incrementCoords q.val i) (u : EdgeInput d i b q r) :
    edgeKey d a i b q r u = weightedSum a (base d i b q) +
      weightedSum a (internalEdgeMap d i b q r u).val := by
  have hb := base_internal_weighted d a i b q r hr
  cases u with
  | inl u =>
      change weightedSum a (embed d i b q u).val = _
      rw [embed_translation]
      simp [internalEdgeMap, widen, add_comm]
  | inr v =>
      change weightedSum a (embed d i b r v).val =
        weightedSum a (base d i b q) + weightedSum a (shiftLow b.t (width_le_s d i b r) v).val
      rw [embed_translation, shiftLow_sum]
      omega

theorem internalEdge_dominates (d : Fin m → ℕ) (a : Fin m → ℤ)
    (i : Fin m) (b : Scale d i) (q r : MacroBox d i b) (hne : q ≠ r)
    (hq : width d i b q = b.t) (hr : r.val = incrementCoords q.val i) :
    excess (fun x : DigitBox d => weightedSum a x.val) (block d i b q ∪ block d i b r) ≤
      totalExcess (fun u : LowDigits d i (b.t + b.s) => weightedSum a u.val) := by
  rw [← edgeExcess d a i b q r hne]
  apply totalExcess_embedding (φ := internalEdgeMap d i b q r)
    (τ := fun z : ℤ => z - weightedSum a (base d i b q))
    (internalEdgeMap_injective d i b q r hq)
  · intro x y heq; dsimp only at heq; omega
  · intro x
    have h := internalEdge_translation d a i b q r hr x
    omega

end PESS.CorePartition
