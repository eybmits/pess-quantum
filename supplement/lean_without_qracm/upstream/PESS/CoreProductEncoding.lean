module

public import PESS.StabilityDispatch
public import PESS.CompactBoxSplit

@[expose] public section

open scoped BigOperators

namespace PESS.CoreProductEncoding

open PESS.CarryCore PESS.KernelDomain PESS.KernelStructure PESS.KernelLifting
open PESS.CorePartition

variable {m : ℕ}

def lowRadix (d : Fin m → ℕ) (i : Fin m) (t : ℕ) (h : Fin m) : ℕ :=
  if h < i then d h else if h = i then t else 1

/-- Zero high coordinates are exact unit-radix digits. -/
def lowBoxEquiv (d : Fin m → ℕ) (i : Fin m) (t : ℕ) :
    LowDigits d i t ≃ DigitBox (lowRadix d i t) where
  toFun x := ⟨x.val, fun h => by
    by_cases hlo : h < i
    · simpa only [lowRadix, ite_eq_left hlo] using x.property.1 h hlo
    · by_cases heq : h = i
      · subst h; simpa only [lowRadix, lt_self_iff_false, ite_false, ite_true] using x.property.2.1
      · have hhi : i < h := by omega
        simp [lowRadix, hlo, heq, x.property.2.2 h hhi]⟩
  invFun x := ⟨x.val, (fun h hlo => by simpa only [lowRadix, ite_eq_left hlo] using x.property h),
    (by simpa only [lowRadix, lt_self_iff_false, ite_false, ite_true] using x.property i),
    (fun h hhi => by
      have hn : ¬h < i := by omega
      have he : h ≠ i := ne_of_gt hhi
      have hx := x.property h
      simp only [lowRadix, ite_eq_right hn, ite_eq_right he] at hx
      omega)⟩
  left_inv _ := rfl
  right_inv _ := rfl

theorem lowRadix_positive (d : Fin m → ℕ) (hd : ∀h, 1 ≤ d h)
    (i : Fin m) (t : ℕ) (ht : 1 ≤ t) : ∀h, 1 ≤ lowRadix d i t h := by
  intro h
  unfold lowRadix
  split_ifs <;> first | assumption | exact hd h | exact le_rfl

def appendBox (d : Fin m → ℕ) (t : ℕ) : DigitBox d × Fin t ≃ DigitBox (Fin.snoc d t) where
  toFun x := ⟨Fin.snoc x.1.val x.2.val, fun h => by
    refine Fin.lastCases ?_ (fun j => ?_) h
    · simpa only [Fin.snoc_last] using x.2.isLt
    · simpa only [Fin.snoc_castSucc] using x.1.property j⟩
  invFun x := (⟨fun h => x.val h.castSucc, fun h => by simpa only [Fin.snoc_castSucc] using x.property h.castSucc⟩,
    ⟨x.val (Fin.last m), by simpa only [Fin.snoc_last] using x.property (Fin.last m)⟩)
  left_inv x := by
    apply Prod.ext
    · apply Subtype.ext; funext h; simp
    · apply Fin.ext; simp
  right_inv x := by
    apply Subtype.ext
    funext h
    refine Fin.lastCases ?_ (fun j => ?_) h <;> simp

theorem appendBox_sum (d : Fin m → ℕ) (a : Fin m → ℤ) (t : ℕ) (c : ℤ)
    (x : DigitBox d × Fin t) :
    weightedSum (Fin.snoc a c) (appendBox d t x).val = weightedSum a x.1.val + c * (x.2.val : ℤ) := by
  change weightedSum (Fin.snoc a c) (Fin.snoc x.1.val x.2.val) = _
  unfold weightedSum
  rw [Fin.sum_univ_castSucc]
  simp only [Fin.snoc_castSucc, Fin.snoc_last]

theorem append_positive (d : Fin m → ℕ) (hd : ∀h, 1 ≤ d h) (t : ℕ) (ht : 1 ≤ t) :
    ∀h : Fin (m + 1), 1 ≤ Fin.snoc (α := fun _ : Fin (m + 1) => ℕ) d t h := by
  intro h
  refine Fin.lastCases ?_ (fun j => ?_) h
  · simpa only [Fin.snoc_last] using ht
  · simpa only [Fin.snoc_castSucc] using hd j

structure Description (X : Type*) (f : X → ℤ) where
  dimension : ℕ
  radix : Fin dimension → ℕ
  weight : Fin dimension → ℤ
  positive : ∀h, 1 ≤ radix h
  encode : X ≃ DigitBox radix
  key_eq : ∀x, weightedSum weight (encode x).val = f x

def fullDescription (d : Fin m → ℕ) (a : Fin m → ℤ) (hd : ∀h, 1 ≤ d h) :
    Description (DigitBox d) (fun x => weightedSum a x.val) where
  dimension := m
  radix := d
  weight := a
  positive := hd
  encode := Equiv.refl _
  key_eq _ := rfl

def lowDescription (d : Fin m → ℕ) (a : Fin m → ℤ) (hd : ∀h, 1 ≤ d h)
    (i : Fin m) (t : ℕ) (ht : 1 ≤ t) :
    Description (LowDigits d i t) (fun x => weightedSum a x.val) where
  dimension := m
  radix := lowRadix d i t
  weight := a
  positive := lowRadix_positive d hd i t ht
  encode := lowBoxEquiv d i t
  key_eq _ := rfl

def carryDescription (d : Fin m → ℕ) (a : Fin m → ℤ) (hd : ∀h, 1 ≤ d h)
    (i j : Fin m) (s : ℕ) (hs : 1 ≤ s) :
    Description (LowDigits d i s × Bool) (coreKey a d i j s) where
  dimension := m + 1
  radix := Fin.snoc (lowRadix d i s) 2
  weight := Fin.snoc a (selectorWeight a d i j s)
  positive := append_positive _ (lowRadix_positive d hd i s hs) 2 (by decide)
  encode := (Equiv.prodCongr (lowBoxEquiv d i s) finTwoEquiv.symm).trans (appendBox _ 2)
  key_eq x := by
    change weightedSum (Fin.snoc a (selectorWeight a d i j s))
      (appendBox (lowRadix d i s) 2 ((lowBoxEquiv d i s) x.1, finTwoEquiv.symm x.2)).val = _
    rw [appendBox_sum]
    cases h : x.2 <;> simp [coreKey, h, lowBoxEquiv, finTwoEquiv, selectorWeight]

/-- Product description for every actual uniform-family candidate. -/
def familyDescription (d a : Fin m → ℕ) (hd : ∀h, 1 ≤ d h)
    (p : PESS.CoreFamilyUniform.Plan d) (tag : PESS.CoreFamilyUniform.Tag p) :
    Description (PESS.CoreFamilyUniform.Input p tag) (PESS.CoreFamilyUniform.key d a p tag) := by
  cases p with
  | full => exact fullDescription d (fun h => (a h : ℤ)) hd
  | split i b =>
      have ht := b.t_pos
      have hs : 1 ≤ b.s := by have := (scale_sizes b).2.1; omega
      cases tag with
      | internal => exact lowDescription d (fun h => (a h : ℤ)) hd i (b.t + b.s) (by omega)
      | carry j => exact carryDescription d (fun h => (a h : ℤ)) hd i j b.s hs

/-- Product description for every actual certified modular kernel, including
the exact unit digit used in the negative-prefix case. -/
def kernelDescription (d a : Fin m → ℕ) (hd : ∀h, 1 ≤ d h)
    (k : PESS.KernelConstruction.Data d a) (hk : PESS.KernelConstruction.Valid d a k) :
    Description (PESS.KernelConstruction.Input d k.shape) (PESS.KernelConstruction.key d a k.shape) := by
  cases hs : k.shape with
  | full => exact fullDescription d (fun h => (a h : ℤ)) hd
  | low i t =>
      have hpop : 0 < PESS.KernelConstruction.population d k.shape := by
        have hq := hk.1.trans hk.2.1
        exact_mod_cast hq
      rw [hs] at hpop
      change 0 < place d i * t at hpop
      have ht : 1 ≤ t := by nlinarith
      exact lowDescription d (fun h => (a h : ℤ)) hd i t ht

end PESS.CoreProductEncoding
