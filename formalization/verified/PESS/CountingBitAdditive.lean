module
public import PESS.CountingWeighted

@[expose] public section

/-!
# Concrete fixed-table prime bins for arbitrary signed bit-additive programs

Each numerical digit has a literal upper-bound word and one signed integer
increment for every binary place. Reduction modulo the selected prime
preserves this domain exactly. The compiled table and numerical box decoder
therefore instantiate the dense solver for the full bit-additive class,
including bitwise cyclic representatives and the auxiliary padding digit.
-/

namespace PESS.CountingBitAdditive

open scoped BigOperators
open PESS.CountingDigits PESS.CountingEncoding PESS.CountingBox
open PESS.DenseAlgorithmRanked PESS.DenseAlgorithmFibers PESS.DenseAlgorithmMixture

abbrev Program := List (List (Bool × ℤ))

def programBounds (program : Program) : List ℕ :=
  program.map (fun d => value (d.map Prod.fst))

abbrev InputBox (program : Program) := Box (programBounds program)

def placeKey : List (Bool × ℤ) → List Bool → ℤ
  | [], _ => 0
  | _ :: _, [] => 0
  | a :: as, b :: bs => (if b then a.2 else 0) + placeKey as bs

def listKey (program : Program) (xs : List ℕ) : ℤ :=
  (List.zipWith (fun d x => placeKey d (encodeBits d.length x)) program xs).sum

def key (program : Program) (x : InputBox program) : ℤ := listKey program (toList x)

def reduced (p : ℕ) (program : Program) : List (List (Place p)) :=
  program.map (fun d => d.map (fun a => (a.1, (a.2 : ZMod p))))

variable (p : ℕ) [NeZero p]

omit [NeZero p] in
theorem reduced_bounds (program : Program) : CountingBox.bounds (reduced p program) = programBounds program := by
  unfold CountingBox.bounds reduced programBounds
  simp only [List.map_map]
  apply List.map_congr_left
  intro d _
  simp only [Function.comp_apply, List.map_map]
  rfl

def boxEquiv (program : Program) : Box (CountingBox.bounds (reduced p program)) ≃ InputBox program :=
  CountingBox.congr (reduced_bounds p program)

theorem boxEquiv_toList (program : Program) (x : Box (CountingBox.bounds (reduced p program))) :
    toList (boxEquiv p program x) = toList x := CountingBox.congr_toList _ _

omit [NeZero p] in
theorem placeKey_reduce (d : List (Bool × ℤ)) (bits : List Bool) :
    CountingDigits.key (d.map (fun a => (a.1, (a.2 : ZMod p)))) bits = (placeKey d bits : ZMod p) := by
  induction d generalizing bits with
  | nil => simp [CountingDigits.key, placeKey]
  | cons a as ih =>
    cases bits with
    | nil => simp [CountingDigits.key, placeKey]
    | cons b bs => cases b <;> simp [CountingDigits.key, placeKey, ih]

/-- The integer-key reduction is exact for every numerical tuple, before any promise. -/
theorem numericKey_reduce (program : Program) (xs : List ℕ) :
    numericKey (reduced p program) xs = (listKey program xs : ZMod p) := by
  induction program generalizing xs with
  | nil => simp [numericKey, reduced, encodeNumbers, boxKey, listKey]
  | cons d ds ih =>
    cases xs with
    | nil => simp [numericKey, reduced, encodeNumbers, boxKey, listKey]
    | cons x xs =>
      simp only [numericKey, reduced, List.map_cons, encodeNumbers, List.zipWith_cons_cons,
        boxKey, List.sum_cons, List.length_map, listKey, Int.cast_add]
      rw [placeKey_reduce]
      exact congrArg ((placeKey d (encodeBits d.length x) : ZMod p) + ·) (ih xs)

def residueFiber (program : Program) (r : ZMod p) : Finset (InputBox program) :=
  Finset.univ.filter (fun x => (key program x : ZMod p) = r)

theorem mapped_fiber (program : Program) (r : ZMod p) :
    (CountingBox.fiber (reduced p program) r).image (boxEquiv p program) = residueFiber p program r := by
  ext y
  constructor
  · intro hy
    obtain ⟨x, hx, rfl⟩ := Finset.mem_image.mp hy
    apply Finset.mem_filter.mpr
    refine ⟨Finset.mem_univ _, ?_⟩
    rw [key, boxEquiv_toList, ← numericKey_reduce]
    exact (Finset.mem_filter.mp hx).2
  · intro hy
    refine Finset.mem_image.mpr ⟨(boxEquiv p program).symm y, ?_, (boxEquiv p program).apply_symm_apply y⟩
    apply Finset.mem_filter.mpr
    refine ⟨Finset.mem_univ _, ?_⟩
    rw [numericKey_reduce]
    have he := boxEquiv_toList p program ((boxEquiv p program).symm y)
    rw [Equiv.apply_symm_apply] at he
    rw [← he]
    exact (Finset.mem_filter.mp hy).2

/-- Concrete rank access captures exactly one prepared table. -/
def residueRanked (program : Program) (r : ZMod p) : Ranked (residueFiber p program r) :=
  ((preparedRanked (reduced p program) r).mapEquiv (boxEquiv p program)).castDomain (mapped_fiber p program r)

theorem residueFiber_eq_bin (program : Program) (P : ℕ) (hp : 0 < p) (hpP : p ≤ P)
    (t : Fin P) (ht : t.val < p) :
    residueFiber p program (t.val : ZMod p) =
      binDomain (key program) Finset.univ (PESS.PrimeHash.residueLabel p P hp hpP) t := by
  ext x
  simp only [residueFiber, binDomain, Finset.mem_filter, Finset.mem_univ, true_and]
  exact (PESS.CountingWeighted.label_iff p P hp hpP t ht (key program x)).symm

theorem padded_bin_empty (program : Program) (P : ℕ) (hp : 0 < p) (hpP : p ≤ P)
    (t : Fin P) (ht : ¬t.val < p) :
    binDomain (key program) Finset.univ (PESS.PrimeHash.residueLabel p P hp hpP) t = ∅ := by
  apply Finset.eq_empty_iff_forall_notMem.mpr
  intro x hx
  have he := (Finset.mem_filter.mp hx).2
  have hl := PESS.CountingWeighted.label_lt p P hp hpP (key program x)
  rw [he] at hl
  exact ht hl

/-- Every generated prime and padded label has a literal prepared-table decoder. -/
def primeRanker (program : Program) (j : ℕ) (z : Choice j) :
    Ranked (binDomain (key program) Finset.univ (primeHash j z.1) z.2) :=
  let p := PESS.PrimeHashList.primeAt j z.1
  let hp := PESS.PrimeHashList.primeList_spec j p (PESS.PrimeHashList.primeAt_mem j z.1)
  letI : NeZero p := ⟨hp.1.ne_zero⟩
  if ht : z.2.val < p then
    (residueRanked p program (z.2.val : ZMod p)).castDomain
      (residueFiber_eq_bin p program (PESS.PrimeHashList.primeRange j) hp.1.pos hp.2 z.2 ht)
  else
    (Ranked.empty (InputBox program)).castDomain
      (padded_bin_empty p program (PESS.PrimeHashList.primeRange j) hp.1.pos hp.2 z.2 ht).symm

noncomputable def fewPairsSolver (program : Program) (j S Δ : ℕ) :
    PESS.DenseBin.Law (Option (InputBox program × InputBox program)) :=
  primeSolver (key program) Finset.univ j S Δ (primeRanker program j)

theorem fewPairsSolver_output_valid (program : Program) (j S Δ : ℕ)
    (v : InputBox program × InputBox program) (hbad : ¬(v.1 ≠ v.2 ∧ key program v.1 = key program v.2)) :
    (fewPairsSolver program j S Δ).weight (some v) = 0 := by
  apply primeSolver_output_valid
  simpa only [PESS.DenseAlgorithmBin.ValidPair, Finset.mem_univ, true_and] using hbad

theorem fewPairsSolver_success (program : Program) (j L S Δ : ℕ)
    (hS : 0 < S) (hΔ : 0 < Δ)
    (hdense : Fintype.card (InputBox program) ≤ S * Δ)
    (hF : Δ ≤ Fintype.card (InputBox program) - (Finset.univ.image (key program)).card)
    (hsize : S * L ≤ 2 ^ j)
    (hbound : ∀ u v : Keys (key program) Finset.univ, u ≠ v → (v.val - u.val).natAbs < 2 ^ L)
    (hfew : (PESS.ExcessProfile.orderedPairs (profile (key program) Finset.univ) : ℝ) < (Δ : ℝ) ^ 2 / S) :
    (2 : ℝ) / 3 ≤ PESS.DenseAlgorithmLaw.success (fewPairsSolver program j S Δ) := by
  have hM : 0 < (Finset.univ : Finset (InputBox program)).card := by
    rw [Finset.card_univ]
    exact Fintype.card_pos
  exact primeSolver_success (key program) Finset.univ j L S Δ (primeRanker program j) hM hS hΔ
    (by simpa using hdense) (by simpa using hF) hsize hbound hfew

def placeWidth (d : List (Bool × ℤ)) : ℕ := (d.map (fun a => a.2.natAbs)).sum

def width (program : Program) : ℕ := (program.map placeWidth).sum

theorem placeKey_abs_le (d : List (Bool × ℤ)) (bits : List Bool) :
    |placeKey d bits| ≤ (placeWidth d : ℤ) := by
  induction d generalizing bits with
  | nil => simp [placeKey, placeWidth]
  | cons a as ih =>
    cases bits with
    | nil =>
      change (0 : ℤ) ≤ (placeWidth (a :: as) : ℤ)
      exact Int.natCast_nonneg _
    | cons b bs =>
      have ht := ih bs
      have hb : |(if b then a.2 else 0 : ℤ)| ≤ a.2.natAbs := by cases b <;> simp
      have ha := abs_add_le (if b then a.2 else 0) (placeKey as bs)
      simpa [placeKey, placeWidth] using ha.trans (add_le_add hb ht)

theorem listKey_abs_le (program : Program) (xs : List ℕ) :
    |listKey program xs| ≤ (width program : ℤ) := by
  induction program generalizing xs with
  | nil => simp [listKey, width]
  | cons d ds ih =>
    cases xs with
    | nil =>
      change (0 : ℤ) ≤ (width (d :: ds) : ℤ)
      exact Int.natCast_nonneg _
    | cons x xs =>
      have hd := placeKey_abs_le d (encodeBits d.length x)
      have ht := ih xs
      have ha := abs_add_le (placeKey d (encodeBits d.length x)) (listKey ds xs)
      simpa [listKey, width] using ha.trans (add_le_add hd ht)

theorem key_difference_bound (program : Program) (x y : InputBox program) :
    (key program y - key program x).natAbs ≤ 2 * width program := by
  have hx := listKey_abs_le program (toList x)
  have hy := listKey_abs_le program (toList y)
  have ha := abs_sub (key program y) (key program x)
  have hb : |key program y - key program x| ≤ (2 * width program : ℕ) := by
    dsimp only [key] at ha ⊢
    push_cast
    linarith

  exact_mod_cast (by simpa only [Int.natCast_natAbs] using hb :
    ((key program y - key program x).natAbs : ℤ) ≤ (2 * width program : ℕ))

def keyBits (program : Program) : ℕ := (2 * width program).size + 1

def primeExponent (program : Program) (S : ℕ) : ℕ :=
  PESS.PrimeHashList.listExponent (S * keyBits program)

theorem occupied_key_bound (program : Program)
    (u v : Keys (key program) Finset.univ) :
    (v.val - u.val).natAbs < 2 ^ keyBits program := by
  obtain ⟨x, _, hx⟩ := Finset.mem_image.mp u.property
  obtain ⟨y, _, hy⟩ := Finset.mem_image.mp v.property
  rw [← hx, ← hy]
  have hw := key_difference_bound program x y
  apply hw.trans_lt
  exact (Nat.lt_size_self (2 * width program)).trans_le
    (Nat.pow_le_pow_right (by omega) (by unfold keyBits; omega))

/-- All hash parameters are now computed from the literal input program. -/
noncomputable def generatedSolver (program : Program) (S Δ : ℕ) :
    PESS.DenseBin.Law (Option (InputBox program × InputBox program)) :=
  fewPairsSolver program (primeExponent program S) S Δ

theorem generatedSolver_success (program : Program) (S Δ : ℕ)
    (hS : 0 < S) (hΔ : 0 < Δ)
    (hdense : Fintype.card (InputBox program) ≤ S * Δ)
    (hF : Δ ≤ Fintype.card (InputBox program) - (Finset.univ.image (key program)).card)
    (hfew : (PESS.ExcessProfile.orderedPairs (profile (key program) Finset.univ) : ℝ) < (Δ : ℝ) ^ 2 / S) :
    (2 : ℝ) / 3 ≤ PESS.DenseAlgorithmLaw.success (generatedSolver program S Δ) := by
  apply fewPairsSolver_success program (primeExponent program S) (keyBits program) S Δ hS hΔ hdense hF
  · exact PESS.PrimeHashList.listExponent_lower _
  · intro u v _
    exact occupied_key_bound program u v
  · exact hfew

end PESS.CountingBitAdditive
