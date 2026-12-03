module
public import PESS.CountingBox
public import PESS.DenseAlgorithmMixture

@[expose] public section

/-!
# Concrete prime-bin decoders for signed weighted digit boxes

The input is a list of integer coefficients and inclusive digit bounds.
Every generated prime bin compiles the bounded-digit residue table once;
its decoder is then the proved fixed-table unranker. Padded labels outside
the selected prime's residue range receive an empty decoder.
-/

namespace PESS.CountingWeighted

open scoped BigOperators
open PESS.CountingDigits PESS.CountingEncoding PESS.CountingBox
open PESS.DenseAlgorithmRanked PESS.DenseAlgorithmFibers PESS.DenseAlgorithmMixture

abbrev Input := List (ℤ × ℕ)

def inputBounds (input : Input) : List ℕ := input.map Prod.snd

abbrev InputBox (input : Input) := Box (inputBounds input)

def integerWeightedKey (input : Input) (xs : List ℕ) : ℤ :=
  (List.zipWith (fun a x => (x : ℤ) * a.1) input xs).sum

def key (input : Input) (x : InputBox input) : ℤ := integerWeightedKey input (toList x)

def reducedInput (p : ℕ) (input : Input) : List (ZMod p × ℕ) :=
  input.map (fun a => ((a.1 : ZMod p), a.2))

variable (p : ℕ) [NeZero p]

def digits (input : Input) : List (List (Place p)) := ordinaryBox (reducedInput p input)

omit [NeZero p] in
theorem digits_bounds (input : Input) : CountingBox.bounds (digits p input) = inputBounds input := by
  unfold CountingBox.bounds digits ordinaryBox reducedInput inputBounds
  simp only [List.map_map]
  apply List.map_congr_left
  intro a _
  simp only [Function.comp_apply, ordinaryDigit_bounds]
  exact encodeBits_value _ _ (Nat.lt_size_self _)

def boxEquiv (input : Input) : Box (CountingBox.bounds (digits p input)) ≃ InputBox input :=
  CountingBox.congr (digits_bounds p input)

theorem boxEquiv_toList (input : Input) (x : Box (CountingBox.bounds (digits p input))) :
    toList (boxEquiv p input x) = toList x := CountingBox.congr_toList _ _

omit [NeZero p] in
theorem weightedKey_reduce (input : Input) (xs : List ℕ) :
    weightedKey (reducedInput p input) xs = (integerWeightedKey input xs : ZMod p) := by
  induction input generalizing xs with
  | nil => simp [reducedInput, weightedKey, integerWeightedKey]
  | cons a as ih =>
    cases xs with
    | nil => simp [reducedInput, weightedKey, integerWeightedKey]
    | cons x xs =>
      simpa [reducedInput, weightedKey, integerWeightedKey] using congrArg
        (fun z : ZMod p => (x : ZMod p) * (a.1 : ZMod p) + z) (ih xs)

theorem digits_key (input : Input) (x : Box (CountingBox.bounds (digits p input))) :
    numericKey (digits p input) (toList x) = (key input (boxEquiv p input x) : ZMod p) := by
  rw [key, boxEquiv_toList]
  have hv := (ordinaryBox_valid _ _).mp (toList_digit_valid (digits p input) x)
  exact (ordinaryBox_key (reducedInput p input) (toList x) hv).trans
    (weightedKey_reduce p input (toList x))

def residueFiber (input : Input) (r : ZMod p) : Finset (InputBox input) :=
  Finset.univ.filter (fun x => (key input x : ZMod p) = r)

theorem mapped_fiber (input : Input) (r : ZMod p) :
    (CountingBox.fiber (digits p input) r).image (boxEquiv p input) = residueFiber p input r := by
  ext y
  constructor
  · intro hy
    obtain ⟨x, hx, rfl⟩ := Finset.mem_image.mp hy
    apply Finset.mem_filter.mpr
    refine ⟨Finset.mem_univ _, ?_⟩
    rw [← digits_key p input x]
    exact (Finset.mem_filter.mp hx).2
  · intro hy
    refine Finset.mem_image.mpr ⟨(boxEquiv p input).symm y, ?_, (boxEquiv p input).apply_symm_apply y⟩
    apply Finset.mem_filter.mpr
    refine ⟨Finset.mem_univ _, ?_⟩
    rw [digits_key, Equiv.apply_symm_apply]
    exact (Finset.mem_filter.mp hy).2

/-- Actual prepared count/unrank access to an ordinary signed-weight residue fiber. -/
def residueRanked (input : Input) (r : ZMod p) : Ranked (residueFiber p input r) :=
  ((preparedRanked (digits p input) r).mapEquiv (boxEquiv p input)).castDomain (mapped_fiber p input r)

omit [NeZero p] in
/-- The actual padded integer residue label has the ordinary modular meaning. -/
theorem label_iff (P : ℕ) (hp : 0 < p) (hpP : p ≤ P) (t : Fin P) (ht : t.val < p) (u : ℤ) :
    PESS.PrimeHash.residueLabel p P hp hpP u = t ↔ (u : ZMod p) = (t.val : ZMod p) := by
  have hu : 0 ≤ u % (p : ℤ) := Int.emod_nonneg _ (by exact_mod_cast hp.ne')
  have htmod : (t.val : ℤ) % (p : ℤ) = t.val :=
    Int.emod_eq_of_lt (Nat.cast_nonneg _) (by exact_mod_cast ht)
  constructor
  · intro he
    have hv := congrArg (fun z : Fin P => (z.val : ℤ)) he
    have hrem : u % (p : ℤ) = t.val := by
      simpa only [PESS.PrimeHash.residueLabel, Int.toNat_of_nonneg hu] using hv
    have heq : (u : ZMod p) = ((t.val : ℤ) : ZMod p) :=
      (ZMod.intCast_eq_intCast_iff' _ _ _).mpr (hrem.trans htmod.symm)
    simpa only [Int.cast_natCast] using heq
  · intro he
    have heq : (u : ZMod p) = ((t.val : ℤ) : ZMod p) := by simpa only [Int.cast_natCast] using he
    have hr := (ZMod.intCast_eq_intCast_iff' _ _ _).mp heq
    rw [htmod] at hr
    apply Fin.ext
    simpa only [PESS.PrimeHash.residueLabel, Int.toNat_natCast] using congrArg Int.toNat hr

omit [NeZero p] in
theorem label_lt (P : ℕ) (hp : 0 < p) (hpP : p ≤ P) (u : ℤ) :
    (PESS.PrimeHash.residueLabel p P hp hpP u).val < p := by
  change (u % (p : ℤ)).toNat < p
  rw [Int.toNat_lt (Int.emod_nonneg _ (by exact_mod_cast hp.ne'))]
  exact Int.emod_lt_of_pos _ (by exact_mod_cast hp)

theorem residueFiber_eq_bin (input : Input) (P : ℕ) (hp : 0 < p) (hpP : p ≤ P)
    (t : Fin P) (ht : t.val < p) :
    residueFiber p input (t.val : ZMod p) =
      binDomain (key input) Finset.univ (PESS.PrimeHash.residueLabel p P hp hpP) t := by
  ext x
  simp only [residueFiber, binDomain, Finset.mem_filter, Finset.mem_univ, true_and]
  exact (label_iff p P hp hpP t ht (key input x)).symm

theorem padded_bin_empty (input : Input) (P : ℕ) (hp : 0 < p) (hpP : p ≤ P)
    (t : Fin P) (ht : ¬t.val < p) :
    binDomain (key input) Finset.univ (PESS.PrimeHash.residueLabel p P hp hpP) t = ∅ := by
  apply Finset.eq_empty_iff_forall_notMem.mpr
  intro x hx
  have he := (Finset.mem_filter.mp hx).2
  have hl := label_lt p P hp hpP (key input x)
  rw [he] at hl
  exact ht hl

/-- Actual compiler and decoder for every generated prime/label pair, including padded labels. -/
def primeRanker (input : Input) (j : ℕ) (z : Choice j) :
    Ranked (binDomain (key input) Finset.univ (primeHash j z.1) z.2) :=
  let p := PESS.PrimeHashList.primeAt j z.1
  let hp := PESS.PrimeHashList.primeList_spec j p (PESS.PrimeHashList.primeAt_mem j z.1)
  letI : NeZero p := ⟨hp.1.ne_zero⟩
  if ht : z.2.val < p then
    (residueRanked p input (z.2.val : ZMod p)).castDomain
      (residueFiber_eq_bin p input (PESS.PrimeHashList.primeRange j) hp.1.pos hp.2 z.2 ht)
  else
    (Ranked.empty (InputBox input)).castDomain
      (padded_bin_empty p input (PESS.PrimeHashList.primeRange j) hp.1.pos hp.2 z.2 ht).symm

/-- The concrete few-pairs solver has no abstract decoder or sampling-oracle parameter. -/
noncomputable def fewPairsSolver (input : Input) (j S Δ : ℕ) :
    PESS.DenseBin.Law (Option (InputBox input × InputBox input)) :=
  primeSolver (key input) Finset.univ j S Δ (primeRanker input j)

/-- Exact witness validity holds for every parameter guess. -/
theorem fewPairsSolver_output_valid (input : Input) (j S Δ : ℕ)
    (v : InputBox input × InputBox input) (hbad : ¬(v.1 ≠ v.2 ∧ key input v.1 = key input v.2)) :
    (fewPairsSolver input j S Δ).weight (some v) = 0 := by
  apply primeSolver_output_valid
  simpa only [PESS.DenseAlgorithmBin.ValidPair, Finset.mem_univ, true_and] using hbad

/-- Concrete prepared tables, capped sampling, and quantum searches have the claimed success. -/
theorem fewPairsSolver_success (input : Input) (j L S Δ : ℕ)
    (hS : 0 < S) (hΔ : 0 < Δ)
    (hdense : Fintype.card (InputBox input) ≤ S * Δ)
    (hF : Δ ≤ Fintype.card (InputBox input) - (Finset.univ.image (key input)).card)
    (hsize : S * L ≤ 2 ^ j)
    (hbound : ∀ u v : Keys (key input) Finset.univ, u ≠ v → (v.val - u.val).natAbs < 2 ^ L)
    (hfew : (PESS.ExcessProfile.orderedPairs (profile (key input) Finset.univ) : ℝ) < (Δ : ℝ) ^ 2 / S) :
    (2 : ℝ) / 3 ≤ PESS.DenseAlgorithmLaw.success (fewPairsSolver input j S Δ) := by
  have hM : 0 < (Finset.univ : Finset (InputBox input)).card := by
    rw [Finset.card_univ]
    exact Fintype.card_pos
  exact primeSolver_success (key input) Finset.univ j L S Δ (primeRanker input j) hM hS hΔ
    (by simpa using hdense) (by simpa using hF) hsize hbound hfew

end PESS.CountingWeighted
