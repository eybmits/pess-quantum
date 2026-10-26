module

public import PESS.KernelDomain
public import PESS.CompactDictionary
public import PESS.CompactBudget

@[expose] public section

open scoped BigOperators

namespace PESS.CompactBoxSplit

open PESS.CarryCore PESS.KernelDomain PESS.KernelStructure PESS.StabilityProfile

variable {m : ℕ} {K : Type*} [AddCommGroup K]

def rightRadix (d : Fin m → ℕ) (i : Fin m) (h : ℕ) (j : Fin m) : ℕ :=
  if j < i then 1 else if j = i then d i / h + 1 else d j

abbrev Right (d : Fin m → ℕ) (i : Fin m) (h : ℕ) := DigitBox (rightRadix d i h)

def lowCoords (x : Fin m → ℕ) (i : Fin m) (h : ℕ) (j : Fin m) : ℕ :=
  if j < i then x j else if j = i then x i % h else 0

def highCoords (x : Fin m → ℕ) (i : Fin m) (h : ℕ) (j : Fin m) : ℕ :=
  if j < i then 0 else if j = i then x i / h else x j

def encode (d : Fin m → ℕ) (i : Fin m) (h : ℕ) (hh : 0 < h) (x : DigitBox d) :
    LowDigits d i h × Right d i h := by
  refine (⟨lowCoords x.val i h, ?_, ?_, ?_⟩, ⟨highCoords x.val i h, ?_⟩)
  · intro j hj; simpa only [lowCoords, ite_eq_left hj] using x.property j
  · simpa only [lowCoords, lt_self_iff_false, ite_false, ite_true] using Nat.mod_lt (x.val i) hh
  · intro j hj
    have hn : ¬j < i := by omega
    have he : j ≠ i := ne_of_gt hj
    simp [lowCoords, hn, he]
  · intro j
    unfold highCoords rightRadix
    split_ifs with hlo heq
    · omega
    · have hx : x.val i / h ≤ d i / h := Nat.div_le_div_right (Nat.le_of_lt (x.property i))
      omega
    · exact x.property j

def combine (i : Fin m) (h : ℕ) (u v : Fin m → ℕ) (j : Fin m) : ℕ :=
  if j < i then u j else if j = i then u i + h * v i else v j

theorem combine_valid (d : Fin m → ℕ) (i : Fin m) (h : ℕ)
    (u : LowDigits d i h) (v : Right d i h) (hb : u.val i + h * v.val i < d i) :
    ∀j, combine i h u.val v.val j < d j := by
  intro j
  by_cases hlo : j < i
  · simpa only [combine, ite_eq_left hlo] using u.property.1 j hlo
  · by_cases heq : j = i
    · subst j; simpa only [combine, lt_self_iff_false, ite_false, ite_true] using hb
    · have hv := v.property j
      simpa only [rightRadix, combine, ite_eq_right hlo, ite_eq_right heq] using hv

def decode (d : Fin m → ℕ) (i : Fin m) (h : ℕ)
    (uv : LowDigits d i h × Right d i h) : Option (DigitBox d) :=
  if hb : uv.1.val i + h * uv.2.val i < d i then
    some ⟨combine i h uv.1.val uv.2.val, combine_valid d i h uv.1 uv.2 hb⟩
  else none

theorem combine_encode (d : Fin m → ℕ) (i : Fin m) (h : ℕ) (hh : 0 < h)
    (x : DigitBox d) : combine i h (encode d i h hh x).1.val (encode d i h hh x).2.val = x.val := by
  funext j
  unfold combine
  by_cases hlo : j < i
  · simp [hlo, encode, lowCoords]
  · by_cases heq : j = i
    · subst j
      simp only [lt_self_iff_false, ite_false, ite_true, encode, lowCoords, highCoords]
      exact Nat.mod_add_div _ _
    · simp [hlo, heq, encode, highCoords]

theorem decode_encode (d : Fin m → ℕ) (i : Fin m) (h : ℕ) (hh : 0 < h)
    (x : DigitBox d) : decode d i h (encode d i h hh x) = some x := by
  have hb : (encode d i h hh x).1.val i + h * (encode d i h hh x).2.val i < d i := by
    simp only [encode, lowCoords, highCoords, lt_self_iff_false, ite_false, ite_true]
    rw [Nat.mod_add_div]
    exact x.property i
  rw [decode, dite_eq_left hb]
  apply congrArg some
  exact Subtype.ext (combine_encode d i h hh x)

theorem encode_decode (d : Fin m → ℕ) (i : Fin m) (h : ℕ) (hh : 0 < h)
    (u : LowDigits d i h) (v : Right d i h) (x : DigitBox d)
    (hx : decode d i h (u, v) = some x) : encode d i h hh x = (u, v) := by
  unfold decode at hx
  split_ifs at hx with hb
  · have hvec : x.val = combine i h u.val v.val := (congrArg Subtype.val (Option.some.inj hx)).symm
    apply Prod.ext
    · apply Subtype.ext
      funext j
      change lowCoords x.val i h j = u.val j
      rw [hvec]
      by_cases hlo : j < i
      · simp [lowCoords, combine, hlo]
      · by_cases heq : j = i
        · subst j
          have hu := u.property.2.1
          simp [lowCoords, combine, Nat.mod_eq_of_lt hu]
        · have hhi : i < j := by omega
          simp [lowCoords, hlo, heq, u.property.2.2 j hhi]
    · apply Subtype.ext
      funext j
      change highCoords x.val i h j = v.val j
      rw [hvec]
      by_cases hlo : j < i
      · have hv := v.property j
        simp only [rightRadix, ite_eq_left hlo] at hv
        simp only [highCoords, ite_eq_left hlo]
        omega
      · by_cases heq : j = i
        · subst j
          have hu := u.property.2.1
          simp only [highCoords, combine, lt_self_iff_false, ite_false, ite_true]
          simp [Nat.add_mul_div_left, Nat.div_eq_of_lt hu, hh]
        · simp [highCoords, combine, hlo, heq]

/-- Additive weighted sums with natural digit coefficients, for either
integer or arbitrary-modulus cyclic values. -/
def value (a : Fin m → K) (x : Fin m → ℕ) : K := ∑ j, x j • a j

def rightWeights (a : Fin m → K) (i : Fin m) (h : ℕ) (j : Fin m) : K :=
  if j = i then h • a i else a j

theorem additive (d : Fin m → ℕ) (a : Fin m → K) (i : Fin m) (h : ℕ) (hh : 0 < h)
    (x : DigitBox d) : value a x.val = value a (encode d i h hh x).1.val +
      value (rightWeights a i h) (encode d i h hh x).2.val := by
  unfold value
  rw [← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro j hj
  change x.val j • a j = lowCoords x.val i h j • a j + highCoords x.val i h j • rightWeights a i h j
  by_cases hlo : j < i
  · simp [lowCoords, highCoords, hlo]
  · by_cases heq : j = i
    · subst j
      simp only [lowCoords, highCoords, rightWeights, lt_self_iff_false, ite_false, ite_true]
      rw [smul_smul, ← add_nsmul]
      have he : x.val i % h + x.val i / h * h = x.val i := by simpa [Nat.mul_comm] using Nat.mod_add_div (x.val i) h
      rw [he]
    · simp [lowCoords, highCoords, rightWeights, hlo, heq]

/-- The compact dictionary interface is constructed, with the literal
boundary rejection and the exact unique additive decomposition. -/
def split (d : Fin m → ℕ) (a : Fin m → K) (i : Fin m) (h : ℕ) (hh : 0 < h) :
    PESS.CompactDictionary.Split (DigitBox d) (LowDigits d i h) (Right d i h) K where
  encode := encode d i h hh
  decode := decode d i h
  decode_encode := decode_encode d i h hh
  encode_decode := encode_decode d i h hh
  value x := value a x.val
  leftKey x := value a x.val
  rightKey x := value (rightWeights a i h) x.val
  additive := additive d a i h hh

def zeroRight (d : Fin m → ℕ) (hd : ∀j, 1 ≤ d j) (i : Fin m) (h : ℕ) : Right d i h := by
  refine ⟨fun _ => 0, ?_⟩
  intro j
  change 0 < rightRadix d i h j
  unfold rightRadix
  split_ifs
  · exact Nat.zero_lt_one
  · exact Nat.succ_pos _
  · exact lt_of_lt_of_le (by decide : 0 < 1) (hd j)

theorem embed_encode (d : Fin m → ℕ) (hd : ∀j, 1 ≤ d j)
    (i : Fin m) (h : ℕ) (hh : 0 < h) (hhd : h ≤ d i) (u : LowDigits d i h) :
    encode d i h hh (includeLow d i h hd hhd u) = (u, zeroRight d hd i h) := by
  apply Prod.ext
  · apply Subtype.ext
    funext j
    change lowCoords u.val i h j = u.val j
    by_cases hlo : j < i
    · simp [lowCoords, hlo]
    · by_cases heq : j = i
      · subst j; simp [lowCoords, Nat.mod_eq_of_lt u.property.2.1]
      · have hhi : i < j := by omega
        simp [lowCoords, hlo, heq, u.property.2.2 j hhi]
  · apply Subtype.ext
    funext j
    change highCoords u.val i h j = 0
    by_cases hlo : j < i
    · simp [highCoords, hlo]
    · by_cases heq : j = i
      · subst j; simp [highCoords, Nat.div_eq_of_lt u.property.2.1]
      · have hhi : i < j := by omega
        simp [highCoords, hlo, heq, u.property.2.2 j hhi]


def suffix (d : Fin m → ℕ) (i : Fin m) : ℕ :=
  ∏ j ∈ Finset.univ.filter (fun j => i < j), d j

theorem population_factor (d : Fin m → ℕ) (i : Fin m) :
    boxPopulation d = place d i * d i * suffix d i := by
  have heach : ∀j, d j = (if j < i then d j else 1) *
      (if j = i then d i else 1) * (if i < j then d j else 1) := by
    intro j
    by_cases hlo : j < i
    · have hne : j ≠ i := ne_of_lt hlo
      have hn : ¬i < j := by omega
      simp [hlo, hne, hn]
    · by_cases heq : j = i
      · subst j; simp
      · have hhi : i < j := by omega
        simp [hlo, heq, hhi]
  unfold boxPopulation
  conv_lhs => arg 2; intro j; rw [heach j]
  simp only [Finset.prod_mul_distrib]
  simp [place, suffix, Finset.prod_filter]

theorem right_population (d : Fin m → ℕ) (i : Fin m) (h : ℕ) :
    Fintype.card (Right d i h) = (d i / h + 1) * suffix d i := by
  rw [PESS.KernelDomain.digitBox_card]
  have heach : ∀j, rightRadix d i h j =
      (if j = i then d i / h + 1 else 1) * (if i < j then d j else 1) := by
    intro j
    by_cases hlo : j < i
    · have hne : j ≠ i := ne_of_lt hlo
      have hn : ¬i < j := by omega
      simp [rightRadix, hlo, hne, hn]
    · by_cases heq : j = i
      · subst j; simp [rightRadix]
      · have hhi : i < j := by omega
        simp [rightRadix, hlo, heq, hhi]
  unfold boxPopulation
  simp_rw [heach]
  rw [Finset.prod_mul_distrib]
  simp [suffix, Finset.prod_filter]

theorem right_population_pos (d : Fin m → ℕ) (hd : ∀j, 1 ≤ d j) (i : Fin m) (h : ℕ) :
    0 < Fintype.card (Right d i h) := by
  rw [right_population]
  apply Nat.mul_pos (Nat.succ_pos _)
  exact Finset.prod_pos (fun j hj => lt_of_lt_of_le (by decide) (hd j))

def lowRankEquiv (d : Fin m → ℕ) (i : Fin m) (h : ℕ) :
    LowDigits d i h ≃ Fin (place d i * h) :=
  (lowEquiv d i h).trans
    ((Equiv.prodCongr finPiFinEquiv (Equiv.refl (Fin h))).trans
      (finProdFinEquiv.trans (finCongr (congrArg (fun z => z * h)
        (PESS.MixedRadix.prefix_product d i)))))

/-- Explicit left-table enumeration in exactly its compact population. -/
def leftInputs (d : Fin m → ℕ) (i : Fin m) (h : ℕ) : List (LowDigits d i h) :=
  List.ofFn (fun r : Fin (place d i * h) => (lowRankEquiv d i h).symm r)

theorem leftInputs_complete (d : Fin m → ℕ) (i : Fin m) (h : ℕ) (x : LowDigits d i h) :
    x ∈ leftInputs d i h := by
  simp only [leftInputs, List.mem_ofFn]
  exact ⟨lowRankEquiv d i h x, (lowRankEquiv d i h).symm_apply_apply x⟩

theorem leftInputs_nodup (d : Fin m → ℕ) (i : Fin m) (h : ℕ) :
    (leftInputs d i h).Nodup := by
  exact List.nodup_ofFn.mpr (lowRankEquiv d i h).symm.injective

theorem leftInputs_length (d : Fin m → ℕ) (i : Fin m) (h : ℕ) :
    (leftInputs d i h).length = place d i * h := by simp [leftInputs]

/-- The compact decoder's actual right domain obeys the factor-four bound. -/
theorem right_budget (d : Fin m → ℕ) (hd : ∀j, 1 ≤ d j) (i : Fin m) (h S : ℕ)
    (hhd : h ≤ d i) (hbudget : S < 2 * (place d i * h)) :
    S * Fintype.card (Right d i h) < 4 * boxPopulation d := by
  rw [right_population, population_factor d i]
  apply PESS.CompactBudget.right_budget _ _ _ _ _ hhd hbudget
  exact Finset.prod_pos (fun j hj => lt_of_lt_of_le (by decide) (hd j))

structure Choice (d : Fin m → ℕ) (S : ℕ) where
  index : Fin m
  lowSize : ℕ
  positive : 0 < lowSize
  withinDigit : lowSize ≤ d index
  left_le : place d index * lowSize ≤ S
  left_large : S < 2 * (place d index * lowSize)
  bits : ℕ
  power : lowSize = 2 ^ bits

/-- Scan completed prefixes to the first one exceeding `S`, then split its
digit at the largest power of two fitting the remaining budget. -/
def choose (d : Fin m → ℕ) (hd : ∀j, 1 ≤ d j) (S : ℕ)
    (hS : 1 ≤ S) (hSN : S < boxPopulation d) : Choice d S := by
  cases m with
  | zero =>
      have hN : boxPopulation d = 1 := by simp [boxPopulation]
      omega
  | succ n =>
      let i := firstCrossing d (S + 1) hSN
      have hpre := firstCrossing_before d (S + 1) hSN (by omega)
      have hreach := firstCrossing_reaches d (S + 1) hSN
      change place d i < S + 1 at hpre
      change S + 1 ≤ place d i * d i at hreach
      let h := 2 ^ (S / place d i).log2
      obtain ⟨hp, hdi, hl, hu⟩ := PESS.CompactBudget.dyadic_cut_bounds S (place d i) (d i)
        (place_positive d hd i) (by omega) (by omega)
      exact ⟨i, h, hp, hdi, hl, hu, (S / place d i).log2, rfl⟩

/-- An actual chosen split has an explicitly enumerable left table of at
most S entries and a right search domain strictly smaller than 4N/S. -/
theorem chosen_sizes (d : Fin m → ℕ) (hd : ∀j, 1 ≤ d j) (S : ℕ)
    (hS : 1 ≤ S) (hSN : S < boxPopulation d) :
    let c := choose d hd S hS hSN
    (leftInputs d c.index c.lowSize).length ≤ S ∧
    S * Fintype.card (Right d c.index c.lowSize) < 4 * boxPopulation d := by
  dsimp only
  rw [leftInputs_length]
  exact ⟨(choose d hd S hS hSN).left_le,
    right_budget d hd _ _ S (choose d hd S hS hSN).withinDigit (choose d hd S hS hSN).left_large⟩


/-- General per-digit additive key; constants are kept in their unique side
so zero-key assumptions are unnecessary. -/
def digitValue (f : Fin m → ℕ → K) (x : Fin m → ℕ) : K := ∑ j, f j (x j)

def generalLeft (f : Fin m → ℕ → K) (i : Fin m) (low : ℕ → K) (x : Fin m → ℕ) : K :=
  ∑ j, if j < i then f j (x j) else if j = i then low (x i) else 0

def generalRight (f : Fin m → ℕ → K) (i : Fin m) (high : ℕ → K) (x : Fin m → ℕ) : K :=
  ∑ j, if i < j then f j (x j) else if j = i then high (x i) else 0

theorem general_additive (d : Fin m → ℕ) (f : Fin m → ℕ → K)
    (i : Fin m) (h : ℕ) (hh : 0 < h) (low high : ℕ → K)
    (hsplit : ∀ x < d i, f i x = low (x % h) + high (x / h)) (x : DigitBox d) :
    digitValue f x.val = generalLeft f i low (encode d i h hh x).1.val +
      generalRight f i high (encode d i h hh x).2.val := by
  unfold digitValue generalLeft generalRight
  rw [← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro j hj
  by_cases hlo : j < i
  · have hni : j ≠ i := ne_of_lt hlo
    have hn : ¬i < j := by omega
    simp [hlo, hni, hn, encode, lowCoords]
  · by_cases heq : j = i
    · subst j
      simpa [encode, lowCoords, highCoords] using hsplit (x.val i) (x.property i)
    · have hhi : i < j := by omega
      simp [hlo, heq, hhi, encode, highCoords]

def generalSplit (d : Fin m → ℕ) (f : Fin m → ℕ → K)
    (i : Fin m) (h : ℕ) (hh : 0 < h) (low high : ℕ → K)
    (hsplit : ∀ x < d i, f i x = low (x % h) + high (x / h)) :
    PESS.CompactDictionary.Split (DigitBox d) (LowDigits d i h) (Right d i h) K where
  encode := encode d i h hh
  decode := decode d i h
  decode_encode := decode_encode d i h hh
  encode_decode := encode_decode d i h hh
  value x := digitValue f x.val
  leftKey x := generalLeft f i low x.val
  rightKey x := generalRight f i high x.val
  additive := general_additive d f i h hh low high hsplit


/-- Exact change of input representation while retaining the same concrete
compact table domains and boundary decoder. -/
def transport {X Y L R : Type*} (D : PESS.CompactDictionary.Split X L R K)
    (e : Y ≃ X) (f : Y → K) (hf : ∀y, f y = D.value (e y)) :
    PESS.CompactDictionary.Split Y L R K where
  encode y := D.encode (e y)
  decode lr := (D.decode lr).map e.symm
  decode_encode y := by rw [D.decode_encode]; simp
  encode_decode l r y hy := by
    obtain ⟨x, hx, he⟩ := Option.map_eq_some_iff.mp hy
    rw [← he, e.apply_symm_apply]
    exact D.encode_decode l r x hx
  value := f
  leftKey := D.leftKey
  rightKey := D.rightKey
  additive y := (hf y).trans (D.additive (e y))

end PESS.CompactBoxSplit
