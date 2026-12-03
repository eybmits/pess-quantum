module
public import PESS.CountingBitAdditive
public import PESS.CountingBoxAppend
public import PESS.CyclicReduction

@[expose] public section

/-!
# Literal bounded representatives for cyclic digit programs

Every original binary-place coefficient is replaced by its least nonnegative
residue. The resulting integer lift has size bounded by the number of
encoded bits times q, independently of the numerical digit bounds.
An ordinary auxiliary q-multiple digit is appended explicitly.
-/

namespace PESS.CountingCyclic

open scoped BigOperators
open PESS.CountingDigits PESS.CountingEncoding PESS.CountingBox
open PESS.CarryCore PESS.CyclicReduction PESS.CyclicPadding

variable {q : ℕ} [NeZero q]

def natPlaceKey : List (Place q) → List Bool → ℕ
  | [], _ => 0
  | _ :: _, [] => 0
  | a :: as, b :: bs => (if b then a.2.val else 0) + natPlaceKey as bs

def natListKey (digits : List (List (Place q))) (xs : List ℕ) : ℕ :=
  (List.zipWith (fun d x => natPlaceKey d (encodeBits d.length x)) digits xs).sum

def lift (digits : List (List (Place q))) (x : Box (CountingBox.bounds digits)) : ℕ :=
  natListKey digits (toList x)

def representative (digits : List (List (Place q))) : PESS.CountingBitAdditive.Program :=
  digits.map (fun d => d.map (fun a => (a.1, (a.2.val : ℤ))))

def liftLevels (digits : List (List (Place q))) : ℕ := bitLength digits + 1

theorem natPlaceKey_bound (d : List (Place q)) (bits : List Bool) :
    natPlaceKey d bits ≤ d.length * q := by
  induction d generalizing bits with
  | nil => simp [natPlaceKey]
  | cons a as ih =>
    cases bits with
    | nil => simp [natPlaceKey]
    | cons b bs =>
      have ht := ih bs
      have hc := a.2.val_lt
      cases b <;> simp only [natPlaceKey, Bool.false_eq_true, ite_false,
        ite_true, zero_add, List.length_cons] <;> nlinarith

theorem natListKey_bound (digits : List (List (Place q))) (xs : List ℕ) :
    natListKey digits xs ≤ bitLength digits * q := by
  induction digits generalizing xs with
  | nil => simp [natListKey, bitLength]
  | cons d ds ih =>
    cases xs with
    | nil => simp [natListKey]
    | cons x xs =>
      have hd := natPlaceKey_bound d (encodeBits d.length x)
      have ht := ih xs
      simp only [natListKey, List.zipWith_cons_cons, List.sum_cons, bitLength,
        List.map_cons, List.sum_cons] at *
      nlinarith

/-- The bitwise representative has polynomial, rather than numerical-digit, quotient range. -/
theorem lift_bound (digits : List (List (Place q))) (x : Box (CountingBox.bounds digits)) :
    lift digits x < liftLevels digits * q := by
  have hb := natListKey_bound digits (toList x)
  have hq : 0 < q := Nat.pos_of_ne_zero (NeZero.ne q)
  unfold lift liftLevels
  nlinarith

theorem natPlaceKey_cast (d : List (Place q)) (bits : List Bool) :
    (natPlaceKey d bits : ZMod q) = CountingDigits.key d bits := by
  induction d generalizing bits with
  | nil => simp [natPlaceKey, CountingDigits.key]
  | cons a as ih =>
    cases bits with
    | nil => simp [natPlaceKey, CountingDigits.key]
    | cons b bs => cases b <;> simp [natPlaceKey, CountingDigits.key, ih]

theorem natListKey_cast (digits : List (List (Place q))) (xs : List ℕ) :
    (natListKey digits xs : ZMod q) = numericKey digits xs := by
  induction digits generalizing xs with
  | nil => simp [natListKey, numericKey, encodeNumbers, boxKey]
  | cons d ds ih =>
    cases xs with
    | nil => simp [natListKey, numericKey, encodeNumbers, boxKey]
    | cons x xs =>
      simp only [natListKey, List.zipWith_cons_cons, List.sum_cons, Nat.cast_add,
        numericKey, encodeNumbers, boxKey]
      rw [natPlaceKey_cast]
      exact congrArg (CountingDigits.key d (encodeBits d.length x) + ·) (ih xs)

omit [NeZero q] in
theorem representative_bounds (digits : List (List (Place q))) :
    PESS.CountingBitAdditive.programBounds (representative digits) = CountingBox.bounds digits := by
  unfold PESS.CountingBitAdditive.programBounds representative CountingBox.bounds
  simp only [List.map_map]
  apply List.map_congr_left
  intro d _
  simp only [Function.comp_apply, List.map_map]
  rfl

def representativeEquiv (digits : List (List (Place q))) :
    Box (CountingBox.bounds digits) ≃ PESS.CountingBitAdditive.InputBox (representative digits) :=
  CountingBox.congr (representative_bounds digits).symm

theorem representative_toList (digits : List (List (Place q))) (x : Box (CountingBox.bounds digits)) :
    toList (representativeEquiv digits x) = toList x := CountingBox.congr_toList _ _

theorem representative_placeKey (d : List (Place q)) (bits : List Bool) :
    PESS.CountingBitAdditive.placeKey (d.map (fun a => (a.1, (a.2.val : ℤ)))) bits =
      (natPlaceKey d bits : ℤ) := by
  induction d generalizing bits with
  | nil => simp [PESS.CountingBitAdditive.placeKey, natPlaceKey]
  | cons a as ih =>
    cases bits with
    | nil => simp [PESS.CountingBitAdditive.placeKey, natPlaceKey]
    | cons b bs =>
      cases b <;> simp only [List.map_cons, PESS.CountingBitAdditive.placeKey, natPlaceKey,
        Bool.coe_false, ite_false, ite_true, Nat.cast_add, zero_add, ih]

theorem representative_listKey (digits : List (List (Place q))) (xs : List ℕ) :
    PESS.CountingBitAdditive.listKey (representative digits) xs = (natListKey digits xs : ℤ) := by
  induction digits generalizing xs with
  | nil => simp [PESS.CountingBitAdditive.listKey, representative, natListKey]
  | cons d ds ih =>
    cases xs with
    | nil => simp [PESS.CountingBitAdditive.listKey, representative, natListKey]
    | cons x xs =>
      simp only [PESS.CountingBitAdditive.listKey, representative, List.map_cons,
        List.zipWith_cons_cons, List.length_map, List.sum_cons, natListKey, Nat.cast_add]
      rw [representative_placeKey]
      exact congrArg ((natPlaceKey d (encodeBits d.length x) : ℤ) + ·) (ih xs)

theorem representative_key (digits : List (List (Place q))) (x : Box (CountingBox.bounds digits)) :
    PESS.CountingBitAdditive.key (representative digits) (representativeEquiv digits x) = (lift digits x : ℤ) := by
  rw [PESS.CountingBitAdditive.key, representative_toList, representative_listKey]
  rfl

/-- The original modular key is the residue of the literal bounded integer lift. -/
theorem lift_modular (digits : List (List (Place q))) (x : Box (CountingBox.bounds digits)) :
    (lift digits x : ZMod q) = numericKey digits (toList x) := natListKey_cast _ _

/-- Injective output relabeling and bijective input relabeling preserve exact excess. -/
theorem totalExcess_equiv {A B U V : Type*} [Fintype A] [Fintype B]
    [DecidableEq A] [DecidableEq B] [DecidableEq U] [DecidableEq V]
    (f : A → U) (g : B → V) (e : A ≃ B) (τ : U → V) (hτ : Function.Injective τ)
    (hcomm : ∀ x, g (e x) = τ (f x)) : totalExcess g = totalExcess f := by
  have hh := excess_image_of_commuting (f := f) (g := g) Finset.univ e.injective hτ hcomm
  have himage : Finset.univ.image e = Finset.univ := Finset.image_univ_of_surjective e.surjective
  simpa only [himage, totalExcess] using hh

/-- Ordinary signed place increments for the one auxiliary numerical digit. -/
def ordinaryIntDigit (a : ℤ) : List Bool → List (Bool × ℤ)
  | [] => []
  | b :: bs => (b, a * 2 ^ bs.length) :: ordinaryIntDigit a bs

theorem ordinaryIntDigit_bounds (a : ℤ) (bits : List Bool) :
    (ordinaryIntDigit a bits).map Prod.fst = bits := by
  induction bits with
  | nil => rfl
  | cons b bs ih => simpa [ordinaryIntDigit] using congrArg (b :: ·) ih

theorem ordinaryIntDigit_length (a : ℤ) (bits : List Bool) :
    (ordinaryIntDigit a bits).length = bits.length := by
  have h := congrArg List.length (ordinaryIntDigit_bounds a bits)
  simpa using h

theorem ordinaryIntDigit_key (a : ℤ) (bounds bits : List Bool)
    (hlen : bits.length = bounds.length) :
    PESS.CountingBitAdditive.placeKey (ordinaryIntDigit a bounds) bits = (value bits : ℤ) * a := by
  induction bounds generalizing bits with
  | nil => have hb : bits = [] := List.length_eq_zero_iff.mp hlen; simp [hb, ordinaryIntDigit, PESS.CountingBitAdditive.placeKey, value]
  | cons b bs ih =>
    cases bits with
    | nil => simp at hlen
    | cons x xs =>
      have hlen' : xs.length = bs.length := by simpa using hlen
      cases x <;> simp [ordinaryIntDigit, PESS.CountingBitAdditive.placeKey, value, hlen', ih xs hlen']
      ring

def paddingDigit (q H : ℕ) : List (Bool × ℤ) :=
  ordinaryIntDigit q (encodeBits (H - 1).size (H - 1))

def augmentedProgram (digits : List (List (Place q))) (H : ℕ) : PESS.CountingBitAdditive.Program :=
  representative digits ++ [paddingDigit q H]

theorem augmentedProgram_bounds (digits : List (List (Place q))) (H : ℕ) :
    PESS.CountingBitAdditive.programBounds (augmentedProgram digits H) =
      CountingBox.bounds digits ++ [H - 1] := by
  simp only [augmentedProgram, PESS.CountingBitAdditive.programBounds, List.map_append,
    List.map_cons, List.map_nil, paddingDigit, ordinaryIntDigit_bounds]
  rw [encodeBits_value _ _ (Nat.lt_size_self _)]
  exact congrArg (· ++ [H - 1]) (representative_bounds digits)

def augmentedEquiv (digits : List (List (Place q))) (H : ℕ) (hH : 0 < H) :
    (Box (CountingBox.bounds digits) × Fin H) ≃ PESS.CountingBitAdditive.InputBox (augmentedProgram digits H) :=
  (Equiv.prodCongr (Equiv.refl _) (finCongr (Nat.sub_add_cancel (by omega : 1 ≤ H)).symm)).trans
    ((PESS.CountingBoxAppend.equivalence (CountingBox.bounds digits) (H - 1)).trans
      (CountingBox.congr (augmentedProgram_bounds digits H).symm))

theorem augmentedEquiv_toList (digits : List (List (Place q))) (H : ℕ) (hH : 0 < H)
    (x : Box (CountingBox.bounds digits) × Fin H) :
    toList (augmentedEquiv digits H hH x) = toList x.1 ++ [x.2.val] := by
  simp [augmentedEquiv, CountingBox.congr_toList, PESS.CountingBoxAppend.equivalence,
    PESS.CountingBoxAppend.append_toList]

/-- Appending the digit concatenates the evaluated encoded program. -/
theorem listKey_append (a b : PESS.CountingBitAdditive.Program) (xs ys : List ℕ)
    (hlen : a.length = xs.length) :
    PESS.CountingBitAdditive.listKey (a ++ b) (xs ++ ys) =
      PESS.CountingBitAdditive.listKey a xs + PESS.CountingBitAdditive.listKey b ys := by
  simp only [PESS.CountingBitAdditive.listKey, List.zipWith_append hlen, List.sum_append]

theorem paddingDigit_key (q H : ℕ) (hH : 0 < H) (h : Fin H) :
    PESS.CountingBitAdditive.listKey [paddingDigit q H] [h.val] = (h.val : ℤ) * q := by
  have hh : h.val ≤ H - 1 := by omega
  have hbound : h.val < 2 ^ (H - 1).size := hh.trans_lt (Nat.lt_size_self _)
  simp only [PESS.CountingBitAdditive.listKey, List.zipWith_cons_cons, List.zipWith_nil_left,
    List.sum_cons, List.sum_nil, add_zero]
  unfold paddingDigit
  rw [ordinaryIntDigit_length, encodeBits_length,
    ordinaryIntDigit_key _ _ _ (by simp [encodeBits_length]), encodeBits_value _ _ hbound]

/-- The literal augmented integer program is exactly the proved cyclic padding map. -/
theorem augmentedProgram_key (digits : List (List (Place q))) (H : ℕ) (hH : 0 < H)
    (x : Box (CountingBox.bounds digits) × Fin H) :
    PESS.CountingBitAdditive.key (augmentedProgram digits H) (augmentedEquiv digits H hH x) =
      (augmentedKey (lift digits) q H x : ℤ) := by
  rw [PESS.CountingBitAdditive.key, augmentedEquiv_toList, augmentedProgram, listKey_append]
  · rw [representative_listKey, paddingDigit_key q H hH]
    simp [augmentedKey, lift]
  · simp [representative, toList, CountingBox.bounds]

/-- Exact total excess under the literal integer program encoding. -/
theorem augmentedProgram_excess (digits : List (List (Place q))) (H : ℕ) (hH : 0 < H) :
    totalExcess (PESS.CountingBitAdditive.key (augmentedProgram digits H)) =
      totalExcess (augmentedKey (lift digits) q H) :=
  totalExcess_equiv _ _ (augmentedEquiv digits H hH) (fun n : ℕ => (n : ℤ))
    (by intro a b h; exact Int.ofNat_inj.mp h) (augmentedProgram_key digits H hH)

/-- Concrete aggregate excess lower bound for the compiled bit-additive program. -/
theorem augmentedProgram_excess_lower (digits : List (List (Place q))) (H : ℕ)
    (hH : liftLevels digits ≤ H) :
    centralCount (liftLevels digits) H * totalExcess (residueKey (lift digits) q (Nat.pos_of_ne_zero (NeZero.ne q))) ≤
      totalExcess (PESS.CountingBitAdditive.key (augmentedProgram digits H)) := by
  have hp : 0 < H := lt_of_lt_of_le (by unfold liftLevels; omega) hH
  rw [augmentedProgram_excess digits H hp]
  exact padded_excess_lower_bound (lift digits) (Nat.pos_of_ne_zero (NeZero.ne q)) (lift_bound digits) hH

/-- Exact agreement with the original modular map, including its excess. -/
theorem residue_excess_eq (digits : List (List (Place q))) :
    totalExcess (residueKey (lift digits) q (Nat.pos_of_ne_zero (NeZero.ne q))) =
      totalExcess (fun x : Box (CountingBox.bounds digits) => numericKey digits (toList x)) := by
  let τ : Fin q → ZMod q := fun v => v.val
  have hinj : Function.Injective τ := by
    intro a b hab
    have hv := congrArg ZMod.val hab
    apply Fin.ext
    simpa only [τ, ZMod.val_natCast_of_lt a.isLt, ZMod.val_natCast_of_lt b.isLt] using hv
  symm
  apply totalExcess_equiv _ _ (Equiv.refl _) τ hinj
  intro x
  change numericKey digits (toList x) = ((lift digits x % q : ℕ) : ZMod q)
  rw [ZMod.natCast_mod, lift_modular]

theorem modular_excess_lower (digits : List (List (Place q))) (H : ℕ)
    (hH : liftLevels digits ≤ H) :
    centralCount (liftLevels digits) H *
      totalExcess (fun x : Box (CountingBox.bounds digits) => numericKey digits (toList x)) ≤
      totalExcess (PESS.CountingBitAdditive.key (augmentedProgram digits H)) := by
  have hh := augmentedProgram_excess_lower digits H hH
  rwa [residue_excess_eq] at hh

theorem augmented_population (digits : List (List (Place q))) (H : ℕ) (hH : 0 < H) :
    Fintype.card (PESS.CountingBitAdditive.InputBox (augmentedProgram digits H)) =
      H * Fintype.card (Box (CountingBox.bounds digits)) := by
  rw [← Fintype.card_congr (augmentedEquiv digits H hH), Fintype.card_prod, Fintype.card_fin]
  exact Nat.mul_comm _ _

def project (digits : List (List (Place q))) (H : ℕ) (hH : 0 < H)
    (x : PESS.CountingBitAdditive.InputBox (augmentedProgram digits H)) : Box (CountingBox.bounds digits) :=
  ((augmentedEquiv digits H hH).symm x).1

/-- Every actual integer-program collision projects to a distinct original modular pair. -/
theorem project_collision (digits : List (List (Place q))) (H : ℕ) (hH : 0 < H)
    (x y : PESS.CountingBitAdditive.InputBox (augmentedProgram digits H))
    (hne : x ≠ y)
    (heq : PESS.CountingBitAdditive.key (augmentedProgram digits H) x =
      PESS.CountingBitAdditive.key (augmentedProgram digits H) y) :
    project digits H hH x ≠ project digits H hH y ∧
      numericKey digits (toList (project digits H hH x)) =
        numericKey digits (toList (project digits H hH y)) := by
  let px := (augmentedEquiv digits H hH).symm x
  let py := (augmentedEquiv digits H hH).symm y
  have hx := augmentedProgram_key digits H hH px
  have hy := augmentedProgram_key digits H hH py
  simp only [px, py, Equiv.apply_symm_apply] at hx hy
  have hi : augmentedKey (lift digits) q H px = augmentedKey (lift digits) q H py := by
    apply Int.ofNat_inj.mp
    exact hx.symm.trans (heq.trans hy)
  have hpx : px ≠ py := fun h => hne ((augmentedEquiv digits H hH).symm.injective h)
  refine ⟨augmented_collision_distinct (lift digits) (Nat.pos_of_ne_zero (NeZero.ne q)) hpx hi, ?_⟩
  have hm := augmented_collision_modulo (lift digits) q H hi
  have hc := congrArg (fun n : ℕ => (n : ZMod q)) hm
  simpa only [ZMod.natCast_mod, lift_modular, project, px, py] using hc

/-- The number of appended heights is an explicit linear function of encoded bit length. -/
def paddingHeight (digits : List (List (Place q))) : ℕ := 2 * liftLevels digits

def paddingExcess (digits : List (List (Place q))) (Δ : ℕ) : ℕ :=
  centralCount (liftLevels digits) (paddingHeight digits) * Δ

theorem padding_promises (digits : List (List (Place q))) (S Δ : ℕ)
    (hS : 0 < S) (hΔ : 0 < Δ)
    (hdense : Fintype.card (Box (CountingBox.bounds digits)) ≤ S * Δ)
    (hF : Δ ≤ totalExcess (fun x : Box (CountingBox.bounds digits) => numericKey digits (toList x))) :
    0 < 2 * S ∧ 0 < paddingExcess digits Δ ∧
      Fintype.card (PESS.CountingBitAdditive.InputBox (augmentedProgram digits (paddingHeight digits))) ≤
        (2 * S) * paddingExcess digits Δ ∧
      paddingExcess digits Δ ≤
        totalExcess (PESS.CountingBitAdditive.key (augmentedProgram digits (paddingHeight digits))) := by
  have hell : 0 < liftLevels digits := by unfold liftLevels; omega
  have hH : 0 < paddingHeight digits := by unfold paddingHeight; positivity
  have hHH : liftLevels digits ≤ paddingHeight digits := by unfold paddingHeight; omega
  have hC : paddingHeight digits ≤ 2 * centralCount (liftLevels digits) (paddingHeight digits) :=
    centralCount_at_least_half (by rfl)
  have hCpos : 0 < centralCount (liftLevels digits) (paddingHeight digits) := by omega
  refine ⟨by positivity, Nat.mul_pos hCpos hΔ, ?_, ?_⟩
  · rw [augmented_population digits (paddingHeight digits) hH]
    unfold paddingExcess
    nlinarith
  · exact (Nat.mul_le_mul_left _ hF).trans (modular_excess_lower digits _ hHH)

end PESS.CountingCyclic
