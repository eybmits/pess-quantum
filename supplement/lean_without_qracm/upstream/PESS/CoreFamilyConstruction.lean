module

public import PESS.CoreEdge

@[expose] public section

open scoped BigOperators

namespace PESS.CoreFamilyConstruction

open PESS.CarryCore PESS.MixedRadix PESS.MixedRadixCarry PESS.KernelStructure
open PESS.KernelDomain PESS.KernelLifting PESS.StabilityFourier PESS.StabilityProfile
open PESS.CorePartition

variable {m : ℕ}

inductive Tag (m : ℕ) where
  | internal
  | carry (j : Fin m)
  deriving DecidableEq, Fintype

def tagValid (d : Fin m → ℕ) (i : Fin m) (b : Scale d i) : Tag m → Prop
  | .internal => 2 ≤ b.k
  | .carry j => i < j

instance tagValidDecidable (d : Fin m → ℕ) (i : Fin m) (b : Scale d i) :
    DecidablePred (tagValid d i b) := by
  intro tag
  cases tag <;> dsimp only [tagValid] <;> infer_instance

def tags (d : Fin m → ℕ) (i : Fin m) (b : Scale d i) : Finset (Tag m) :=
  Finset.univ.filter (tagValid d i b)

@[simp] theorem internal_mem (d : Fin m → ℕ) (i : Fin m) (b : Scale d i) :
    Tag.internal ∈ tags d i b ↔ 2 ≤ b.k := by simp [tags, tagValid]

@[simp] theorem carry_mem (d : Fin m → ℕ) (i : Fin m) (b : Scale d i) (j : Fin m) :
    Tag.carry j ∈ tags d i b ↔ i < j := by simp [tags, tagValid]

abbrev Input (d : Fin m → ℕ) (i : Fin m) (b : Scale d i) (tag : Tag m) :=
  match tag with
  | .internal => LowDigits d i (b.t + b.s)
  | .carry _ => LowDigits d i b.s × Bool

instance inputFintype (d : Fin m → ℕ) (i : Fin m) (b : Scale d i) (tag : Tag m) :
    Fintype (Input d i b tag) := by cases tag <;> infer_instance

def key (d : Fin m → ℕ) (a : Fin m → ℤ) (i : Fin m) (b : Scale d i) (tag : Tag m) :
    Input d i b tag → ℤ :=
  match tag with
  | .internal => fun x => weightedSum a x.val
  | .carry j => coreKey a d i j b.s

theorem internal_width_valid (d : Fin m → ℕ) (i : Fin m) (b : Scale d i)
    (hk : 2 ≤ b.k) : b.t + b.s ≤ d i := by
  have hs := b.split
  dsimp [Scale.s]
  nlinarith

def lift (d : Fin m → ℕ) (hd : ∀h, 2 ≤ d h) (i : Fin m) (b : Scale d i)
    (tag : Tag m) (htag : tag ∈ tags d i b) : Input d i b tag → DigitBox d := by
  cases tag with
  | internal =>
      have hk : 2 ≤ b.k := (internal_mem d i b).mp htag
      exact includeLow d i (b.t + b.s) (fun h => le_trans (by decide) (hd h))
        (internal_width_valid d i b hk)
  | carry j =>
      have hij : i < j := (carry_mem d i b j).mp htag
      exact carryMap d i j b.s hd hij (scale_sizes b).2.2.2

def translation (d : Fin m → ℕ) (a : Fin m → ℤ) (i : Fin m) (b : Scale d i)
    (tag : Tag m) : ℤ :=
  match tag with
  | .internal => 0
  | .carry j => weightedSum a (beforeOffset d i j b.s)

theorem lift_injective (d : Fin m → ℕ) (hd : ∀h, 2 ≤ d h)
    (i : Fin m) (b : Scale d i) (tag : Tag m) (htag : tag ∈ tags d i b) :
    Function.Injective (lift d hd i b tag htag) := by
  cases tag with
  | internal =>
      dsimp only [lift]
      exact includeLow_injective _ _ _ _ _
  | carry j =>
      dsimp only [lift]
      exact carryMap_injective _ _ _ _ _ _ _

theorem lift_translation (d : Fin m → ℕ) (a : Fin m → ℤ) (hd : ∀h, 2 ≤ d h)
    (i : Fin m) (b : Scale d i) (tag : Tag m) (htag : tag ∈ tags d i b)
    (u : Input d i b tag) :
    weightedSum a (lift d hd i b tag htag u).val = translation d a i b tag + key d a i b tag u := by
  cases tag with
  | internal => simp only [lift, translation, key, zero_add]; rfl
  | carry j => exact carry_translation a d i j b.s u

theorem collision_lifts (d : Fin m → ℕ) (a : Fin m → ℤ) (hd : ∀h, 2 ≤ d h)
    (i : Fin m) (b : Scale d i) (tag : Tag m) (htag : tag ∈ tags d i b)
    (u v : Input d i b tag) (hne : u ≠ v) (heq : key d a i b tag u = key d a i b tag v) :
    lift d hd i b tag htag u ≠ lift d hd i b tag htag v ∧
      weightedSum a (lift d hd i b tag htag u).val =
        weightedSum a (lift d hd i b tag htag v).val := by
  constructor
  · exact fun h => hne (lift_injective d hd i b tag htag h)
  · rw [lift_translation, lift_translation, heq]

theorem family_card_bound (d : Fin m → ℕ) (i : Fin m) (b : Scale d i) :
    (tags d i b).card ≤ m + 1 := by
  have h : (tags d i b).card ≤ Fintype.card (Tag m) := Finset.card_le_univ _
  have hc : Fintype.card (Tag m) = m + 1 := by
    let e : Tag m ≃ Option (Fin m) := {
      toFun := fun x => match x with | .internal => none | .carry j => some j
      invFun := fun x => match x with | none => .internal | some j => .carry j
      left_inv := fun x => by cases x <;> rfl
      right_inv := fun x => by cases x <;> rfl }
    rw [Fintype.card_congr e]
    simp
  rwa [hc] at h

theorem input_card (d : Fin m → ℕ) (i : Fin m) (b : Scale d i) (tag : Tag m) :
    Fintype.card (Input d i b tag) =
      match tag with
      | .internal => place d i * (b.t + b.s)
      | .carry _ => 2 * (place d i * b.s) := by
  cases tag with
  | internal => exact lowDigits_card _ _ _
  | carry j => simp only [Input, Fintype.card_prod, lowDigits_card, Fintype.card_bool]; omega

theorem input_card_lt_four_blocks (d : Fin m → ℕ) (hd : ∀h, 1 ≤ d h)
    (i : Fin m) (b : Scale d i) (tag : Tag m) :
    Fintype.card (Input d i b tag) < 4 * (place d i * b.t) := by
  have hP := place_positive d hd i
  have hs := scale_sizes b
  rw [input_card]
  cases tag <;> dsimp only <;> nlinarith

theorem carry_selector_positive (d a : Fin m → ℕ) (hd : ∀h, 2 ≤ d h)
    (i : Fin m) (b : Scale d i) (j : Fin m) (hij : i < j)
    (hlarge : A d a < ((place d i * b.t : ℕ) : ℤ)) :
    0 < selectorWeight (fun h => (a h : ℤ)) d i j b.s := by
  have hs := scale_sizes b
  have hbound := selector_deviation_bound d a hd i j b.s hij (by omega) hs.2.2.2
  have hp : place d i * b.t ≤ place d i * b.s := Nat.mul_le_mul_left _ hs.2.1
  have hpz : ((place d i * b.t : ℕ) : ℤ) ≤ ((place d i * b.s : ℕ) : ℤ) := by exact_mod_cast hp
  have hb := (abs_le.mp hbound).1
  omega

/-- Every actual neighboring block pair is dominated by one of the
polynomially many explicitly listed canonical cores. -/
theorem edge_dominated (d : Fin m → ℕ) (a : Fin m → ℤ) (hd : ∀h, 1 ≤ d h)
    (i : Fin m) (b : Scale d i) (q r : MacroBox d i b)
    (hstep : (rankEquiv (macroRadix d i b.k) r).val =
      (rankEquiv (macroRadix d i b.k) q).val + 1) :
    ∃ tag ∈ tags d i b,
      excess (fun x : DigitBox d => weightedSum a x.val) (block d i b q ∪ block d i b r) ≤
        totalExcess (key d a i b tag) := by
  have hne : q ≠ r := by
    intro h
    subst r
    omega
  obtain ⟨j, hij, hj, hmax, hr⟩ := macro_consecutive d hd i b q r hstep
  by_cases heq : i = j
  · subst j
    have hqi : q.val i + 1 < b.k := by
      simpa only [macroRadix, lt_self_iff_false, ite_false, ite_true] using hj
    have hk : 2 ≤ b.k := by omega
    refine ⟨.internal, (internal_mem d i b).mpr hk, ?_⟩
    exact internalEdge_dominates d a i b q r hne (by simp [width, hqi]) hr
  · have hlt : i < j := by omega
    refine ⟨.carry j, (carry_mem d i b j).mpr hlt, ?_⟩
    exact carryEdge_dominates d a i j b q r hne hlt hmax hr

/-- The complete local-family excess guarantee, proved for the actual
constructed blocks and actual candidate cores. -/
theorem exists_dense_core (d a : Fin m → ℕ) (hd : ∀h, 2 ≤ d h)
    (i : Fin m) (b : Scale d i) (hlarge : A d a < ((place d i * b.t : ℕ) : ℤ))
    (hK : 2 ≤ blockCount d i b) :
    ∃ tag ∈ tags d i b,
      totalExcess (fun x : DigitBox d => weightedSum (fun h => (a h : ℤ)) x.val) ≤
        (blockCount d i b - 1) * totalExcess (key d (fun h => (a h : ℤ)) i b tag) := by
  obtain ⟨n, hn, hE⟩ := actual_dense_edge d a hd i b hlarge hK
  have hn0 : n < blockCount d i b := by omega
  have hn1 : n + 1 < blockCount d i b := by omega
  obtain ⟨tag, ht, hc⟩ := edge_dominated d (fun h => (a h : ℤ))
    (fun h => le_trans (by decide) (hd h)) i b
    (nthMacro d i b n hn0) (nthMacro d i b (n + 1) hn1) (by simp)
  rw [nthBlock_eq d i b n hn0, nthBlock_eq d i b (n + 1) hn1] at hE
  exact ⟨tag, ht, le_trans hE (Nat.mul_le_mul_left _ hc)⟩


/-- The finite excess in the structural product model agrees with the
actual fiber excess used in the Fourier stability theorem. -/
theorem totalExcess_eq_boxExcess (d a : Fin m → ℕ) :
    totalExcess (fun x : DigitBox d => weightedSum (fun h => (a h : ℤ)) x.val) =
      PESS.StabilityOrdering.boxExcess d a := by
  have h := excess_image_of_commuting (f := boxValue d a)
    (g := fun x : DigitBox d => weightedSum (fun h => (a h : ℤ)) x.val)
    (φ := (digitEquiv d).symm) (τ := fun n : ℕ => (n : ℤ)) Finset.univ
    (digitEquiv d).symm.injective (fun x y heq => by dsimp only at heq; exact_mod_cast heq)
    (fun x => by simp [weightedSum, boxValue, digitEquiv])
  rw [Finset.image_univ_of_surjective (digitEquiv d).symm.surjective] at h
  unfold totalExcess
  rw [h]
  simp only [excess, Finset.card_univ, Fintype.card_pi, Fintype.card_fin,
    PESS.StabilityOrdering.boxExcess, boxPopulation, boxSupport]

theorem blockCount_pos (d : Fin m → ℕ) (hd : ∀h, 1 ≤ d h)
    (i : Fin m) (b : Scale d i) : 0 < blockCount d i b := by
  unfold blockCount boxPopulation
  exact Finset.prod_pos (fun h hh => lt_of_lt_of_le (by decide) (macro_positive d hd i b h))

/-- The one-block corner case is small enough for the original box to be
its own core. This follows from the actual partition, not from a heuristic
count of high-coordinate assignments. -/
theorem one_block_size (d : Fin m → ℕ) (hd : ∀h, 1 ≤ d h)
    (i : Fin m) (b : Scale d i) (hK : blockCount d i b = 1) :
    boxPopulation d < 2 * (place d i * b.t) := by
  have hcover := nthBlock_cover d i b
  rw [hK] at hcover
  have h0 : 0 < blockCount d i b := by omega
  have hc : (block d i b (nthMacro d i b 0 h0)).card = boxPopulation d := by
    have hsingle : nthBlock d i b 0 = Finset.univ := by simpa [PESS.CoreFamily.prefixUnion] using hcover
    rw [nthBlock_eq d i b 0 h0] at hsingle
    rw [hsingle, Finset.card_univ, PESS.KernelDomain.digitBox_card]
  rw [block_card] at hc
  have hP := place_positive d hd i
  have hw := (width_bounds d i b (nthMacro d i b 0 h0)).2
  nlinarith

/-- Exact arithmetic behind the excess guarantee. The proof actually
establishes the stronger coefficient `34` before weakening to `34²`. -/
theorem core_density_arithmetic (AA N F E K L : ℤ)
    (hA : 1 ≤ AA) (hF : AA < 34 * F) (hK : 2 ≤ K)
    (hL : AA < L) (hcount : K * L ≤ N)
    (havg : F ≤ (K - 1) * E) (hE : 0 ≤ E) :
    AA ^ 2 < 34 ^ 2 * N * E := by
  have hL0 : 0 < L := by omega
  have hF0 : 0 < F := by omega
  have hE0 : 0 < E := by nlinarith
  have hNE : F * L ≤ N * E := by
    have h1 := mul_le_mul_of_nonneg_right havg (le_of_lt hL0)
    have h2 := mul_le_mul_of_nonneg_right hcount hE
    nlinarith
  have h3 := mul_lt_mul_of_pos_right hF hL0
  have hAA : AA ^ 2 < AA * L := by nlinarith
  have hNE0 : 0 < N * E := by nlinarith
  nlinarith

theorem local_density_guarantee (d a : Fin m → ℕ) (hd : ∀h, 2 ≤ d h)
    (i : Fin m) (b : Scale d i) (hA : 1 ≤ A d a)
    (hF : A d a < 34 *
      (totalExcess (fun x : DigitBox d => weightedSum (fun h => (a h : ℤ)) x.val) : ℤ))
    (hlarge : A d a < ((place d i * b.t : ℕ) : ℤ))
    (hK : 2 ≤ blockCount d i b) :
    ∃ tag ∈ tags d i b,
      (A d a) ^ 2 < 34 ^ 2 * (boxPopulation d : ℤ) *
        (totalExcess (key d (fun h => (a h : ℤ)) i b tag) : ℤ) := by
  obtain ⟨tag, ht, he⟩ := exists_dense_core d a hd i b hlarge hK
  refine ⟨tag, ht, ?_⟩
  have hc := block_count_bound d i b
  have hcount : (blockCount d i b : ℤ) * ((place d i * b.t : ℕ) : ℤ) ≤ (boxPopulation d : ℤ) := by exact_mod_cast hc
  have havg : (totalExcess (fun x : DigitBox d => weightedSum (fun h => (a h : ℤ)) x.val) : ℤ) ≤
      ((blockCount d i b : ℤ) - 1) * (totalExcess (key d (fun h => (a h : ℤ)) i b tag) : ℤ) := by
    have hcast : ((blockCount d i b - 1 : ℕ) : ℤ) = (blockCount d i b : ℤ) - 1 := by omega
    have hh : (totalExcess (fun x : DigitBox d => weightedSum (fun h => (a h : ℤ)) x.val) : ℤ) ≤
      ((blockCount d i b - 1 : ℕ) : ℤ) * (totalExcess (key d (fun h => (a h : ℤ)) i b tag) : ℤ) := by exact_mod_cast he
    rwa [hcast] at hh
  exact core_density_arithmetic _ _ _ _ _ _ hA hF (by exact_mod_cast hK) hlarge hcount havg (by positivity)

end PESS.CoreFamilyConstruction
