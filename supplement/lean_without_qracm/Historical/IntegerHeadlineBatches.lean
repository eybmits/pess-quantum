import Historical.DenseRepetition
import Mathlib.Data.Nat.Log
import PESS.SortCost
import PESS.SortedDictionary

/-! Ordinary processing of the two dense-branch tapes at the 9/32 endpoint.
Identical sampled words can repeat; even after sorting, a repeated word is
not a witness. We count the calls to the comparison/key routines and charge
their implementation separately. The success argument uses the same two
draw tapes as the established compressed-dictionary birthday bound. -/

namespace PESS.IntegerHeadlineBatches

open PaperBirthday

variable {W A : Type} [DecidableEq W]

/-- Scan adjacent words in key order, skipping repetitions of a single word.
The counter records one key/equality comparison step per inspected pair. -/
def adjacent (key : W → ℤ) : List W → Option (W × W) × ℕ
  | [] | [_] => (none, 0)
  | x :: y :: ys =>
    if key x = key y ∧ x ≠ y then (some (x,y), 1)
    else
      let r := adjacent key (y :: ys)
      (r.1, r.2 + 1)

theorem adjacent_work (key : W → ℤ) (xs : List W) :
    (adjacent key xs).2 ≤ xs.length := by
  induction xs with
  | nil => simp [adjacent]
  | cons x xs ih =>
    cases xs with
    | nil => simp [adjacent]
    | cons y ys =>
      simp only [adjacent]
      split <;> simp only [List.length_cons] at * <;> omega

theorem adjacent_sound (key : W → ℤ) (xs : List W) {z : W × W}
    (h : (adjacent key xs).1 = some z) :
    z.1 ∈ xs ∧ z.2 ∈ xs ∧ z.1 ≠ z.2 ∧ key z.1 = key z.2 := by
  induction xs with
  | nil => simp [adjacent] at h
  | cons x xs ih =>
    cases xs with
    | nil => simp [adjacent] at h
    | cons y ys =>
      simp only [adjacent] at h
      split at h
      · next he =>
        cases h
        exact ⟨by simp,by simp,he.2,he.1⟩
      · obtain ⟨ha,hb,hd,hk⟩ := ih h
        exact ⟨List.mem_cons_of_mem _ ha,List.mem_cons_of_mem _ hb,hd,hk⟩

theorem adjacent_none (key : W → ℤ) (xs : List W)
    (sorted : xs.Pairwise (fun a b => key a ≤ key b))
    (empty : (adjacent key xs).1 = none) :
    ∀ a ∈ xs, ∀ b ∈ xs, key a = key b → a = b := by
  induction xs with
  | nil => simp
  | cons x xs ih =>
    cases xs with
    | nil => simp
    | cons y ys =>
      have step : ¬(key x = key y ∧ x ≠ y) := by
        intro he; simp [adjacent,he] at empty
      have tail := ih sorted.tail (by simpa [adjacent,step] using empty)
      have head (b : W) (hb : b ∈ y :: ys) (eq : key x = key b) : x = b := by
        have hxy : key x ≤ key y := List.rel_of_pairwise_cons sorted (by simp)
        have hyb : key y ≤ key b := by
          rcases List.mem_cons.mp hb with rfl | h
          · rfl
          · exact List.rel_of_pairwise_cons sorted.tail h
        have eq' : key x = key y := by omega
        have xy : x = y := by by_contra hn; exact step ⟨eq', hn⟩
        exact xy.trans (tail y (by simp) b hb (eq'.symm.trans eq))
      intro a ha b hb eq
      rcases List.mem_cons.mp ha with hax | ha'
      · subst a
        rcases List.mem_cons.mp hb with hbx | hb'
        · exact hbx.symm
        · exact head b hb' eq
      · rcases List.mem_cons.mp hb with hbx | hb'
        · subst b
          exact (head a ha' eq.symm).symm
        · exact tail a ha' b hb' eq

/-- Charge the balanced merge-sort and the scan of its actual output. -/
def sortScan (key : W → ℤ) (xs : List W) : Option (W × W) × ℕ :=
  let sort := SortCost.sortWithCost (fun x y => decide (key x ≤ key y)) xs
  let scan := adjacent key sort.1
  (scan.1, sort.2 + scan.2)

theorem sortScan_work (key : W → ℤ) (xs : List W) :
    (sortScan key xs).2 ≤ (5 * (xs.length.log2+1)+1)*xs.length := by
  let cmp := fun x y => decide (key x ≤ key y)
  have hs := SortCost.sort_work_bound cmp xs
  have ha := adjacent_work key (SortCost.sortWithCost cmp xs).1
  rw [SortCost.sort_length] at ha
  unfold sortScan
  change (SortCost.sortWithCost cmp xs).2 + _ ≤ _
  rw [Nat.add_mul,Nat.one_mul]
  exact Nat.add_le_add hs ha

theorem sortScan_solution (key : W → ℤ) (xs : List W) {z : W × W}
    (h : (sortScan key xs).1 = some z) :
    z.1 ∈ xs ∧ z.2 ∈ xs ∧ z.1 ≠ z.2 ∧ key z.1 = key z.2 := by
  dsimp only [sortScan] at h
  rw [SortCost.sort_output] at h
  have res := adjacent_sound key _ h
  have perm := SortedDictionary.sorted_perm key xs
  exact ⟨perm.mem_iff.mp res.1,perm.mem_iff.mp res.2.1,res.2.2⟩

theorem sortScan_accepts (key : W → ℤ) (xs : List W) :
    (sortScan key xs).1.isSome ↔ (PaperBirthday.findWitnessPair key xs).isSome := by
  constructor
  · intro h
    obtain ⟨z,hz⟩ := Option.isSome_iff_exists.mp h
    obtain ⟨ha,hb,hd,hk⟩ := sortScan_solution key xs hz
    exact findWitnessPair_complete key xs ha hb hd hk
  · intro h
    obtain ⟨z,hz⟩ := Option.isSome_iff_exists.mp h
    obtain ⟨ha,hb,hd,hk⟩ := findWitnessPair_sound key xs hz
    cases hs : (sortScan key xs).1 with
    | some z => simp
    | none =>
      dsimp only [sortScan] at hs
      rw [SortCost.sort_output] at hs
      have perm := SortedDictionary.sorted_perm key xs
      exact False.elim (hd (adjacent_none key _ (SortedDictionary.sorted_keys key xs) hs
        _ (perm.mem_iff.mpr ha) _ (perm.mem_iff.mpr hb) hk))

omit [DecidableEq W] in
theorem retained_le_draws {k : ℕ} (decode : A → Option W) (w : (Fin k → A) × (Fin k → A)) :
    (decodedTapes decode w).length ≤ 2*k := by
  apply (List.length_filterMap_le _ _).trans
  simp [two_mul]

/-- A lower bound on the scale in the denominator controls the number of
raw samples on *every* history, including unsuccessful dictionaries. -/
theorem samples_with_scale (n D radius h₀ Δ scale : ℕ)
    (hs : 0 < scale) (h₁ : scale*scale ≤ 2^h₀*Δ) (h₂ : scale ≤ Δ) :
    ConcreteDense.samples n D radius h₀ Δ ≤
      20*(ConcreteDense.addressLoss n D radius*2^n)*(2*(n+1))/scale+1 := by
  have hb : scale ≤ (min (2^h₀*Δ) (Δ^2)).sqrt := Nat.le_sqrt.mpr
    (le_min h₁ (by simpa [sq] using Nat.mul_le_mul h₂ h₂))
  unfold ConcreteDense.samples
  exact Nat.succ_le_succ (Nat.div_le_div_left hb hs)


/-- The terminal pass over a dense trial uses an ordinary sort followed by
a duplicate-safe scan. The counter here is for terminal postprocessing;
the table construction, address draws and oracle evaluating each decoder
are deliberately not assigned a unit cost in the total algorithm. -/
def finish (B : PaperBirthday.DensePlan W) (k : ℕ) (key : W → ℤ) (h : B.History k) :
    Option (W × W) × ℕ :=
  match B.early h.1.1 with
  | some z => (some z,0)
  | none => sortScan key (decodedTapes (B.decode h.1.1 h.1.2) h.2)

theorem finish_work (B : PaperBirthday.DensePlan W) (k : ℕ) (key : W → ℤ) (h : B.History k) :
    (finish B k key h).2 ≤ (5*(Nat.log2 (2*k)+1)+1)*(2*k) := by
  unfold finish
  split
  · exact Nat.zero_le _
  · let xs := decodedTapes (B.decode h.1.1 h.1.2) h.2
    have hlen : xs.length ≤ 2*k := retained_le_draws _ _
    apply (sortScan_work key xs).trans
    gcongr
    simpa only [Nat.log2_eq_log_two] using (Nat.log_mono_right (b:=2) hlen)

theorem finish_valid_of_validIn (B : PaperBirthday.DensePlan W) (k : ℕ) (key : W → ℤ)
    (domain : Finset W)
    (decodes : ∀ w t a x, B.decode w t a = some x → x ∈ domain)
    (h : B.History k) (good : B.validIn domain k key h) :
    ∃ z, (finish B k key h).1 = some z ∧ z.1 ∈ domain ∧ z.2 ∈ domain ∧
      z.1 ≠ z.2 ∧ key z.1 = key z.2 := by
  obtain ⟨z,hit,zgood⟩ := good
  cases he : B.early h.1.1 with
  | some p =>
    have eq : p=z := by simpa [DensePlan.run,he] using hit
    exact ⟨z,by simp [finish,he,eq],zgood⟩
  | none =>
    let xs := decodedTapes (B.decode h.1.1 h.1.2) h.2
    have old : findWitnessPair key xs = some z := by simpa [xs,DensePlan.run,he] using hit
    obtain ⟨p,hp⟩ := Option.isSome_iff_exists.mp ((sortScan_accepts key xs).mpr (by simp [old]))
    have belongs (x : W) (hx : x ∈ xs) : x ∈ domain := by
      obtain ⟨a,_,hd⟩ := List.mem_filterMap.mp hx
      exact decodes _ _ a x hd
    obtain ⟨hx,hy,hd,hk⟩ := sortScan_solution key xs hp
    exact ⟨p,by simpa [finish,he,xs] using hp,belongs _ hx,belongs _ hy,hd,hk⟩

open ConcreteDense ConcreteDictionary ResidueFamily PivotAccess PESSProof.Dictionary DenseBin PrimeHash

/-- Joint per-trial guarantee for the concrete compressed dense-key sampler:
with its established inverse-polynomial success probability, a valid witness
is returned by the charged scan. The scan limit holds on every history. -/
theorem concrete_dense_sorted (weights : List ℕ) (h₀ radius Δ : ℕ) (hrange : h₀≤weights.length)
    (d : Fin (h₀+1) → ℕ) (valid : ∀ i,d i≤(weights.take i.val).length)
    (radii : ∀ i,d i≤radius) (tested : ∀ i,balancedTest (weights.take i.val) (d i)=none)
    (hΔ : 0<Δ) (deficit : Δ ≤ (inputs weights).card - ((inputs weights).image (pivotKey weights)).card) :
    let B := fun i => (arms weights h₀ d valid tested i).flatPlan
    let k := samples weights.length weights.sum.size radius h₀ Δ
    let law := mixedTrial (fun i => (B i).History k) (uniformLaw (Fin (h₀+1)))
      (fun i => (B i).trialLaw k)
    (1/(100*(1+(hashLoss weights.length weights.sum.size:ℝ)))/((h₀:ℝ)+1) ≤
      law.mass (fun h => ∃ z, (finish (B h.1) k (pivotKey weights) h.2).1 = some z ∧
        z.1 ∈ inputs weights ∧ z.2 ∈ inputs weights ∧ z.1 ≠ z.2 ∧
        pivotKey weights z.1 = pivotKey weights z.2)) ∧
      ∀ h : Σ i,(B i).History k, (finish (B h.1) k (pivotKey weights) h.2).2 ≤
        (5*(Nat.log2 (2*k)+1)+1)*(2*k) := by
  dsimp only
  refine ⟨(concrete_dense_samples weights h₀ radius Δ hrange d valid radii tested hΔ deficit).trans
    (DenseAlgorithmSampling.mass_mono _ _ _ ?_), fun _ => finish_work ..⟩
  rintro ⟨i,h⟩ old
  apply finish_valid_of_validIn _ _ _ _ _ h old
  intro w t a x hit
  let C := arms weights h₀ d valid tested i
  obtain ⟨pair,hp,eq⟩ := Option.map_eq_some_iff.mp hit
  have lengths := C.decode_sound w t a hp
  subst x
  apply mem_inputs.mpr
  simp only [merge,List.length_append,lengths.1,lengths.2]
  simpa only [List.length_append] using congrArg List.length (List.take_append_drop i.val weights)


/-- Control the actual integer sample count (including its floor and ceiling)
using the two dense-key inequalities from the integer reduction. In the
endpoint regime all raw draws fit the time budget: no probability conditioned
on completion of a table, overflow bound, or extra batch is needed here. -/
theorem dense_draw_budget (n bits radius h₀ Δ V : ℕ) (pos : 0 < Δ)
    (first : (2^n)^2 ≤ V^2 * (2^h₀ * Δ))
    (second : 2^n ≤ V * Δ) :
    ConcreteDense.samples n bits radius h₀ Δ ≤
      80 * ConcreteDense.addressLoss n bits radius * (n+1) * V + 1 := by
  let m := min (2^h₀ * Δ) (Δ^2)
  let s := m.sqrt
  have hs : 0 < s := Nat.sqrt_pos.mpr (lt_min (by positivity) (by positivity))
  have hmin : (2^n)^2 ≤ V^2*m := by
    have h := Nat.pow_le_pow_left second 2
    rw [mul_pow] at h
    by_cases hm : 2^h₀ * Δ ≤ Δ^2
    · simpa only [m,min_eq_left hm] using first
    · simpa only [m,min_eq_right (le_of_not_ge hm)] using h
  have hsur : m ≤ (2*s)^2 := by
    have h := (Nat.lt_succ_sqrt' m).le
    exact h.trans (Nat.pow_le_pow_left (by dsimp [s] at *; omega) 2)
  have bound : (2^n)^2 ≤ (V*(2*s))^2 := by
    rw [mul_pow]
    exact hmin.trans (Nat.mul_le_mul_left _ hsur)
  have words : 2^n ≤ V*(2*s) := (Nat.pow_le_pow_iff_left (n:=2) (by decide)).mp bound
  apply Nat.succ_le_succ
  change 20*(ConcreteDense.addressLoss n bits radius*2^n)*(2*(n+1))/s ≤ _
  apply Nat.div_le_of_le_mul
  calc
    _ ≤ 20*(ConcreteDense.addressLoss n bits radius*(V*(2*s)))*(2*(n+1)) := by gcongr
    _ = _ := by ring


/-- The verified scan is also sufficient for the same polynomial cutoff in
the repeated dense trial. Successful histories carry the observed pair and
the bound for its concrete terminal comparison pass. -/
theorem repeated_dense_sorted (weights : List ℕ) (h₀ radius Δ : ℕ) (hrange : h₀≤weights.length)
    (d : Fin (h₀+1) → ℕ) (valid : ∀ i,d i≤(weights.take i.val).length)
    (radii : ∀ i,d i≤radius) (tested : ∀ i,balancedTest (weights.take i.val) (d i)=none)
    (hΔ : 0<Δ) (deficit : Δ ≤ (inputs weights).card - ((inputs weights).image (pivotKey weights)).card) :
    let B := fun i => (arms weights h₀ d valid tested i).flatPlan
    let k := samples weights.length weights.sum.size radius h₀ Δ
    let law := mixedTrial (fun i => (B i).History k) (uniformLaw (Fin (h₀+1)))
      (fun i => (B i).trialLaw k)
    let ok := fun h : Σ i, (B i).History k => ∃ z,
      (finish (B h.1) k (pivotKey weights) h.2).1 = some z ∧
      z.1 ∈ inputs weights ∧ z.2 ∈ inputs weights ∧ z.1 ≠ z.2 ∧
      pivotKey weights z.1 = pivotKey weights z.2
    let b := 100*(1+hashLoss weights.length weights.sum.size)*(h₀+1)
    let E := DenseAlgorithmRejection.cappedReject law ok (2*b)
    (2:ℝ)/3 ≤ DenseAlgorithmLaw.success E ∧ (∀ h, E.weight (some h) ≠ 0 → ok h) ∧
      ∀ h : Σ i,(B i).History k, (finish (B h.1) k (pivotKey weights) h.2).2 ≤
        (5*(Nat.log2 (2*k)+1)+1)*(2*k) := by
  dsimp only
  have base := concrete_dense_sorted weights h₀ radius Δ hrange d valid radii tested hΔ deficit
  refine ⟨ConcreteDense.repeat_mass _ _ _ (by positivity) ?_, ?_, base.2⟩
  · apply le_trans _ base.1
    push_cast
    rw [div_div]
  · intro h nz
    exact Classical.byContradiction (fun no => nz (DenseAlgorithmRejection.capped_support _ _ _ h no))

end PESS.IntegerHeadlineBatches
