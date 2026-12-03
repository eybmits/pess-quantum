module

public import PESS.MixedRadixCarry
public import PESS.CoreFamily

@[expose] public section

open scoped BigOperators

namespace PESS.CorePartition

open PESS.CarryCore PESS.MixedRadix PESS.MixedRadixCarry PESS.KernelStructure
open PESS.KernelDomain PESS.StabilityFourier PESS.StabilityProfile

variable {m : ℕ}

/-- Visible quotient/remainder data at the crossing digit. -/
structure Scale (d : Fin m → ℕ) (i : Fin m) where
  t : ℕ
  k : ℕ
  r : ℕ
  t_pos : 0 < t
  k_pos : 0 < k
  r_lt : r < t
  split : d i = k * t + r

def scale (d : Fin m → ℕ) (i : Fin m) (t : ℕ)
    (ht : 0 < t) (htd : t ≤ d i) : Scale d i where
  t := t
  k := d i / t
  r := d i % t
  t_pos := ht
  k_pos := Nat.div_pos htd ht
  r_lt := Nat.mod_lt _ ht
  split := by simpa only [Nat.mul_comm] using (Nat.div_add_mod (d i) t).symm

def Scale.s {d : Fin m → ℕ} {i : Fin m} (b : Scale d i) := b.t + b.r

theorem scale_sizes {d : Fin m → ℕ} {i : Fin m} (b : Scale d i) :
    0 < b.t ∧ b.t ≤ b.s ∧ b.s < 2 * b.t ∧ b.s ≤ d i := by
  have ht := b.t_pos
  have hk := b.k_pos
  have hr := b.r_lt
  have hs := b.split
  dsimp [Scale.s]
  refine ⟨ht, by omega, by omega, ?_⟩
  nlinarith

/-- The quotient digit indexes blocks; lower coordinates are singletons. -/
def macroRadix (d : Fin m → ℕ) (i : Fin m) (k : ℕ) (h : Fin m) : ℕ :=
  if h < i then 1 else if h = i then k else d h

theorem macro_positive (d : Fin m → ℕ) (hd : ∀ h, 1 ≤ d h)
    (i : Fin m) (b : Scale d i) : ∀ h, 1 ≤ macroRadix d i b.k h := by
  intro h
  have hk := b.k_pos
  unfold macroRadix
  split_ifs <;> first | omega | exact hd h

abbrev MacroBox (d : Fin m → ℕ) (i : Fin m) (b : Scale d i) :=
  DigitBox (macroRadix d i b.k)

theorem macro_below_zero (d : Fin m → ℕ) (i : Fin m) (b : Scale d i)
    (q : MacroBox d i b) (h : Fin m) (hh : h < i) : q.val h = 0 := by
  have hq := q.property h
  simp only [macroRadix, ite_eq_left hh] at hq
  omega

theorem macro_cross_lt (d : Fin m → ℕ) (i : Fin m) (b : Scale d i)
    (q : MacroBox d i b) : q.val i < b.k := by
  simpa only [macroRadix, lt_self_iff_false, ite_false, ite_true] using q.property i

theorem macro_above_lt (d : Fin m → ℕ) (i : Fin m) (b : Scale d i)
    (q : MacroBox d i b) (h : Fin m) (hh : i < h) : q.val h < d h := by
  have hn : ¬h < i := by omega
  have hne : h ≠ i := ne_of_gt hh
  simpa only [macroRadix, ite_eq_right hn, ite_eq_right hne] using q.property h

def width (d : Fin m → ℕ) (i : Fin m) (b : Scale d i) (q : MacroBox d i b) : ℕ :=
  if q.val i + 1 < b.k then b.t else b.s

theorem width_bounds (d : Fin m → ℕ) (i : Fin m) (b : Scale d i)
    (q : MacroBox d i b) : b.t ≤ width d i b q ∧ width d i b q < 2 * b.t := by
  have h := scale_sizes b
  unfold width
  split_ifs <;> omega

theorem interval_end_le (d : Fin m → ℕ) (i : Fin m) (b : Scale d i)
    (q : MacroBox d i b) : q.val i * b.t + width d i b q ≤ d i := by
  have hq := macro_cross_lt d i b q
  have hs := b.split
  unfold width Scale.s
  split_ifs with hlt
  · nlinarith
  · have hlast : q.val i + 1 = b.k := by omega
    nlinarith

/-- One actual product block of original digit vectors. -/
def block (d : Fin m → ℕ) (i : Fin m) (b : Scale d i) (q : MacroBox d i b) : Finset (DigitBox d) :=
  Finset.univ.filter (fun x => q.val i * b.t ≤ x.val i ∧
    x.val i < q.val i * b.t + width d i b q ∧
    ∀ h, i < h → x.val h = q.val h)

@[simp] theorem mem_block (d : Fin m → ℕ) (i : Fin m) (b : Scale d i)
    (q : MacroBox d i b) (x : DigitBox d) : x ∈ block d i b q ↔
    q.val i * b.t ≤ x.val i ∧ x.val i < q.val i * b.t + width d i b q ∧
    ∀ h, i < h → x.val h = q.val h := by
  simp only [block, Finset.mem_filter, Finset.mem_univ, true_and]

/-- The actual macro-block address of an original input. -/
def addressCoords (d : Fin m → ℕ) (i : Fin m) (b : Scale d i)
    (x : DigitBox d) (h : Fin m) : ℕ :=
  if h < i then 0 else if h = i then min (x.val i / b.t) (b.k - 1) else x.val h

def address (d : Fin m → ℕ) (i : Fin m) (b : Scale d i)
    (x : DigitBox d) : MacroBox d i b := by
  refine ⟨addressCoords d i b x, ?_⟩
  intro h
  unfold addressCoords macroRadix
  split_ifs with hlo heq
  · omega
  · have hk := b.k_pos
    have hmin := min_le_right (x.val i / b.t) (b.k - 1)
    omega
  · exact x.property h

/-- Quotient-with-clipping exactly partitions the crossing digit, including
the larger last interval. -/
theorem address_interval (d : Fin m → ℕ) (i : Fin m) (b : Scale d i)
    (x : DigitBox d) :
    (address d i b x).val i * b.t ≤ x.val i ∧
      x.val i < (address d i b x).val i * b.t + width d i b (address d i b x) := by
  have ht := b.t_pos
  have hk := b.k_pos
  have hx := x.property i
  have hsplit := b.split
  have hdiv := Nat.div_add_mod (x.val i) b.t
  have hrem := Nat.mod_lt (x.val i) ht
  simp only [width, address, addressCoords, lt_self_iff_false, ite_false, ite_true]
  by_cases hsmall : x.val i / b.t < b.k - 1
  · rw [min_eq_left (by omega), ite_eq_left (by omega)]
    constructor
    · exact Nat.div_mul_le_self _ _
    · nlinarith
  · rw [min_eq_right (by omega), ite_eq_right (by omega)]
    have hmul : (b.k - 1) * b.t ≤ (x.val i / b.t) * b.t :=
      Nat.mul_le_mul_right b.t (by omega)
    have hkm : b.k - 1 + 1 = b.k := by omega
    dsimp [Scale.s]
    constructor
    · exact le_trans hmul (Nat.div_mul_le_self _ _)
    · nlinarith

theorem address_mem (d : Fin m → ℕ) (i : Fin m) (b : Scale d i)
    (x : DigitBox d) : x ∈ block d i b (address d i b x) := by
  rw [mem_block]
  obtain ⟨hlo, hhi⟩ := address_interval d i b x
  refine ⟨hlo, hhi, ?_⟩
  intro h hh
  have hn : ¬h < i := by omega
  have hne : h ≠ i := ne_of_gt hh
  simp [address, addressCoords, hn, hne]

theorem block_address_unique (d : Fin m → ℕ) (i : Fin m) (b : Scale d i)
    (q r : MacroBox d i b) (x : DigitBox d)
    (hq : x ∈ block d i b q) (hr : x ∈ block d i b r) : q = r := by
  rw [mem_block] at hq hr
  have hqi := macro_cross_lt d i b q
  have hri := macro_cross_lt d i b r
  have hcross : q.val i = r.val i := by
    by_contra hne
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · have hqnotlast : q.val i + 1 < b.k := by omega
      have hwidth : width d i b q = b.t := by simp only [width, ite_eq_left hqnotlast]
      rw [hwidth] at hq
      have hmul := Nat.mul_le_mul_right b.t (show q.val i + 1 ≤ r.val i by omega)
      nlinarith [hq.2.1, hr.1]
    · have hrnotlast : r.val i + 1 < b.k := by omega
      have hwidth : width d i b r = b.t := by simp only [width, ite_eq_left hrnotlast]
      rw [hwidth] at hr
      have hmul := Nat.mul_le_mul_right b.t (show r.val i + 1 ≤ q.val i by omega)
      nlinarith [hr.2.1, hq.1]
  apply Subtype.ext
  funext h
  by_cases hlo : h < i
  · rw [macro_below_zero d i b q h hlo, macro_below_zero d i b r h hlo]
  · by_cases heq : h = i
    · subst h; exact hcross
    · have hhi : i < h := by omega
      exact (hq.2.2 h hhi).symm.trans (hr.2.2 h hhi)

theorem blocks_disjoint (d : Fin m → ℕ) (i : Fin m) (b : Scale d i)
    (q r : MacroBox d i b) (hne : q ≠ r) : Disjoint (block d i b q) (block d i b r) := by
  apply Finset.disjoint_left.mpr
  intro x hq hr
  exact hne (block_address_unique d i b q r x hq hr)


/-- The fixed high digits and the start of the crossing interval. -/
def base (d : Fin m → ℕ) (i : Fin m) (b : Scale d i)
    (q : MacroBox d i b) (h : Fin m) : ℕ :=
  if h < i then 0 else if h = i then q.val i * b.t else q.val h

def embed (d : Fin m → ℕ) (i : Fin m) (b : Scale d i)
    (q : MacroBox d i b) (u : LowDigits d i (width d i b q)) : DigitBox d := by
  refine ⟨fun h => u.val h + base d i b q h, ?_⟩
  intro h
  by_cases hlo : h < i
  · simpa only [base, ite_eq_left hlo, Nat.add_zero] using u.property.1 h hlo
  · by_cases heq : h = i
    · subst h
      have hx := u.property.2.1
      have he := interval_end_le d i b q
      simp only [base, lt_self_iff_false, ite_false, ite_true]
      omega
    · have hhi : i < h := by omega
      simp only [base, ite_eq_right hlo, ite_eq_right heq, u.property.2.2 h hhi, Nat.zero_add]
      exact macro_above_lt d i b q h hhi

theorem embed_mem (d : Fin m → ℕ) (i : Fin m) (b : Scale d i)
    (q : MacroBox d i b) (u : LowDigits d i (width d i b q)) :
    embed d i b q u ∈ block d i b q := by
  rw [mem_block]
  have hu := u.property.2.1
  simp only [embed, base, lt_self_iff_false, ite_false, ite_true]
  refine ⟨by omega, by omega, ?_⟩
  intro h hh
  have hn : ¬ h < i := by omega
  have hne : h ≠ i := ne_of_gt hh
  simp [hn, hne, u.property.2.2 h hh]

def decode (d : Fin m → ℕ) (i : Fin m) (b : Scale d i)
    (q : MacroBox d i b) (x : DigitBox d) (hx : x ∈ block d i b q) :
    LowDigits d i (width d i b q) := by
  refine ⟨fun h => x.val h - base d i b q h, ?_, ?_, ?_⟩
  · intro h hlo
    simpa only [base, ite_eq_left hlo, Nat.sub_zero] using x.property h
  · have hm := (mem_block d i b q x).mp hx
    simp only [base, lt_self_iff_false, ite_false, ite_true]
    omega
  · intro h hhi
    have hn : ¬h < i := by omega
    have hne : h ≠ i := ne_of_gt hhi
    have he := ((mem_block d i b q x).mp hx).2.2 h hhi
    simp [base, hn, hne, he]

theorem decode_embed (d : Fin m → ℕ) (i : Fin m) (b : Scale d i)
    (q : MacroBox d i b) (u : LowDigits d i (width d i b q)) :
    decode d i b q (embed d i b q u) (embed_mem d i b q u) = u := by
  apply Subtype.ext
  funext h
  simp only [decode, embed, Nat.add_sub_cancel]

theorem embed_decode (d : Fin m → ℕ) (i : Fin m) (b : Scale d i)
    (q : MacroBox d i b) (x : DigitBox d) (hx : x ∈ block d i b q) :
    embed d i b q (decode d i b q x hx) = x := by
  apply Subtype.ext
  funext h
  change x.val h - base d i b q h + base d i b q h = x.val h
  apply Nat.sub_add_cancel
  by_cases hlo : h < i
  · simp only [base, ite_eq_left hlo, Nat.zero_le]
  · by_cases heq : h = i
    · subst h
      simpa only [base, lt_self_iff_false, ite_false, ite_true] using
        ((mem_block d i b q x).mp hx).1
    · have hhi : i < h := by omega
      have he := ((mem_block d i b q x).mp hx).2.2 h hhi
      simp only [base, ite_eq_right hlo, ite_eq_right heq, he, le_refl]

/-- Each block is exactly a genuine lower product with its specified width. -/
def blockEquiv (d : Fin m → ℕ) (i : Fin m) (b : Scale d i) (q : MacroBox d i b) :
    LowDigits d i (width d i b q) ≃ {x // x ∈ block d i b q} where
  toFun u := ⟨embed d i b q u, embed_mem d i b q u⟩
  invFun x := decode d i b q x.val x.property
  left_inv := decode_embed d i b q
  right_inv x := by apply Subtype.ext; exact embed_decode d i b q x.val x.property

theorem block_card (d : Fin m → ℕ) (i : Fin m) (b : Scale d i) (q : MacroBox d i b) :
    (block d i b q).card = place d i * width d i b q := by
  rw [← Fintype.card_coe, ← Fintype.card_congr (blockEquiv d i b q), lowDigits_card]

theorem embed_translation (d : Fin m → ℕ) (a : Fin m → ℤ) (i : Fin m)
    (b : Scale d i) (q : MacroBox d i b) (u : LowDigits d i (width d i b q)) :
    weightedSum a (embed d i b q u).val =
      weightedSum a u.val + weightedSum a (base d i b q) := by
  exact weightedSum_add a u.val (base d i b q)

theorem reference_truncated_span (d : Fin m → ℕ) (hd : ∀h, 1 ≤ d h)
    (i : Fin m) (t : ℕ) (ht : 1 ≤ t) :
    truncatedSpan d (place d) i t = ((place d i * t : ℕ) : ℤ) - 1 := by
  have hp := prefix_reference_span d hd i
  have htcast : ((t - 1 : ℕ) : ℤ) = (t : ℤ) - 1 := by omega
  change prefixSum (fun h => ((d h - 1 : ℕ) : ℤ) * (place d h : ℤ)) i +
    ((t - 1 : ℕ) : ℤ) * (place d i : ℤ) = _
  rw [hp, htcast, Nat.cast_mul]
  ring

def baseRank (d : Fin m → ℕ) (i : Fin m) (b : Scale d i) (q : MacroBox d i b) : ℤ :=
  weightedSum (fun h => (place d h : ℤ)) (base d i b q)

theorem block_rank_interval (d : Fin m → ℕ) (hd : ∀h, 1 ≤ d h)
    (i : Fin m) (b : Scale d i) (q : MacroBox d i b) (x : DigitBox d)
    (hx : x ∈ block d i b q) :
    baseRank d i b q ≤ PESS.RankWindow.mixedRank d x ∧
      PESS.RankWindow.mixedRank d x <
        baseRank d i b q + ((place d i * width d i b q : ℕ) : ℤ) := by
  let u := decode d i b q x hx
  have hxb : embed d i b q u = x := embed_decode d i b q x hx
  obtain ⟨hu0, huW⟩ := lowSum_bounds d (place d) i (width d i b q) u
  have hw : 1 ≤ width d i b q := le_trans (b.t_pos) (width_bounds d i b q).1
  rw [reference_truncated_span d hd i _ hw] at huW
  have hsum := embed_translation d (fun h => (place d h : ℤ)) i b q u
  rw [hxb] at hsum
  change PESS.RankWindow.mixedRank d x = _ + baseRank d i b q at hsum
  omega

end PESS.CorePartition
