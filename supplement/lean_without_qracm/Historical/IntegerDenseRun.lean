import Historical.IntegerHeadlineDense
import Historical.IntegerHeadlineMasks
import PESS.AlgorithmComposition

/-! A finite output law for the dense integer solver. It scans for short
relations, tries visible block sizes and checks actual candidate masks. The
true excess occurs only in the success proof. -/
namespace PESS.IntegerDenseRun
open DenseBin DenseAlgorithmLaw ProbabilisticControl DenseAlgorithmRejection PrimeHash
open IntegerHeadlineBudget IntegerHeadlineThreshold IntegerHeadlineDense IntegerHeadlineBatches
open PivotAccess ResidueFamily ConcreteDense PESSProof.Dictionary PaperBirthday
open IntegerStructure

abbrev Pair (m : ℕ) := Finset (Fin m) × Finset (Fin m)
def Good (ws : List ℕ) (z : Pair ws.length) := z.1 ≠ z.2 ∧ value ws.get z.1=value ws.get z.2

/-- Linear mask checks followed by conversion to the original coordinates of this core. -/
def check (ws : List ℕ) (z : Mask × Mask) : Option (Pair ws.length) :=
  if z.1.length=ws.length ∧ z.2.length=ws.length ∧ z.1≠z.2 ∧ pivotKey ws z.1=pivotKey ws z.2 then
    some (IntegerHeadlineMasks.positions _ z.1,IntegerHeadlineMasks.positions _ z.2)
  else none

private theorem check_sound (ws : List ℕ) (z : Mask × Mask) {x} (hit : check ws z=some x) :
    Good ws x := by
  unfold check at hit
  split at hit
  next good =>
    obtain ⟨hl,hr,ne,eq⟩ := good
    cases hit
    apply IntegerHeadlineMasks.mask_collision ws.get
    · simpa [List.ofFn_get] using (mem_inputs.mpr hl)
    · simpa [List.ofFn_get] using (mem_inputs.mpr hr)
    · exact ne
    · simpa [List.ofFn_get] using eq
  next => contradiction

private theorem check_some (ws : List ℕ) (z : Mask × Mask)
    (hx : z.1 ∈ inputs ws) (hy : z.2 ∈ inputs ws) (ne : z.1≠z.2)
    (eq : pivotKey ws z.1=pivotKey ws z.2) : (check ws z).isSome := by
  simp [check,mem_inputs.mp hx,mem_inputs.mp hy,ne,eq]

private def extend (ws : List ℕ) (i : ℕ) (z : List Sign) : Mask × Mask :=
  let tail := List.replicate (ws.drop i).length false
  (pos z ++ tail,neg z ++ tail)

private theorem extend_valid (ws : List ℕ) (i d : ℕ) {z : List Sign}
    (hit : balancedTest (ws.take i) d=some z) : (check ws (extend ws i z)).isSome := by
  obtain ⟨hp,hn,ne,he⟩ := balancedTest_sound hit
  let l := ws.take i
  let r := ws.drop i
  let tail := List.replicate r.length false
  have join : l++r=ws := List.take_append_drop .. 
  have len : l.length+r.length=ws.length := by simpa only [List.length_append] using congrArg List.length join
  have mem (x : Mask) (hx : x.length=l.length) : x++tail∈inputs ws := by
    apply mem_inputs.mpr
    simpa only [List.length_append,hx,tail,List.length_replicate] using len
  have sum (x : Mask) (hx : x.length=l.length) :
      PESSProof.Integer.selectedSum ws (x++tail) =
      PESSProof.Integer.selectedSum l x+PESSProof.Integer.selectedSum r tail := by
    simpa only [join] using selected_append l r x tail hx
  exact check_some ws _ (mem _ hp) (mem _ hn) (fun e => ne (List.append_cancel_right e))
    (congrArg Int.ofNat ((sum _ hp).trans ((congrArg (·+PESSProof.Integer.selectedSum r tail) he).trans (sum _ hn).symm)))

def early (n : ℕ) (ws : List ℕ) :=
  (List.finRange (block n ws.length+1)).findSome? fun i =>
    (balancedTest (ws.take i.val) (radii n ws i)).bind (fun z => check ws (extend ws i.val z))

theorem tested_of_empty (n : ℕ) (ws : List ℕ) (empty : early n ws=none) :
    ∀ i, balancedTest (ws.take i.val) (radii n ws i)=none := by
  intro i
  have h := List.findSome?_eq_none_iff.mp empty i (List.mem_finRange i)
  cases e : balancedTest (ws.take i.val) (radii n ws i) with
  | none => rfl
  | some z =>
    have c := extend_valid ws _ _ e
    simp only [e,Option.bind_some] at h
    simp [h] at c

private theorem early_sound {n : ℕ} {ws : List ℕ} {z} (hit : early n ws=some z) : Good ws z := by
  obtain ⟨_,_,eq⟩ := List.exists_of_findSome?_eq_some hit
  obtain ⟨_,_,h⟩ := Option.bind_eq_some_iff.mp eq
  exact check_sound _ _ h

abbrev Tested (n : ℕ) (ws : List ℕ) := ∀ i, balancedTest (ws.take i.val) (radii n ws i)=none
theorem valid (n : ℕ) (ws : List ℕ) (i : Fin (block n ws.length+1)) :
    radii n ws i ≤ (ws.take i.val).length := by
  have hh : block n ws.length ≤ ws.length := min_le_left ..
  have hh' := i.isLt
  rw [List.length_take,min_eq_left (by omega)]
  have hd := (radius_bounds i.val).1
  dsimp only [radii]; omega

noncomputable abbrev B (n : ℕ) (ws : List ℕ) (tested : Tested n ws) (i : Fin (block n ws.length+1)) :=
  (arms ws _ (radii n ws) (valid n ws) tested i).flatPlan
def draws (n : ℕ) (ws : List ℕ) :=
  samples ws.length ws.sum.size (radiusCap (block n ws.length)) (block n ws.length) (threshold n ws.length)
def repetitions (n : ℕ) (ws : List ℕ) := 2*(100*(1+hashLoss ws.length ws.sum.size)*(block n ws.length+1))

abbrev History (n : ℕ) (ws : List ℕ) (t : Tested n ws) := Σ i,(B n ws t i).History (draws n ws)
noncomputable def trial (n : ℕ) (ws : List ℕ) (t : Tested n ws) : Law (History n ws t) :=
  mixedTrial (fun i => (B n ws t i).History (draws n ws)) (uniformLaw _) (fun i => (B n ws t i).trialLaw _)
noncomputable def result (n : ℕ) (ws : List ℕ) (t : Tested n ws) (h : History n ws t) :=
  (finish (B n ws t h.1) (draws n ws) (pivotKey ws) h.2).1.bind (check ws)

/-- Stop at the first actual checked output, including the deterministic early return. -/
noncomputable def run (n : ℕ) (ws : List ℕ) : Law (Option (Pair ws.length)) :=
  match e : early n ws with
  | some z => pureLaw (some z)
  | none =>
    let t := tested_of_empty n ws e
    retryLaw (mapLaw (trial n ws t) (result n ws t)) (repetitions n ws)

theorem run_sound (n : ℕ) (ws : List ℕ) (z : Pair ws.length) (nz : (run n ws).weight (some z)≠0) :
    z.1≠z.2 ∧ value ws.get z.1=value ws.get z.2 := by
  change Good ws z
  unfold run at nz
  split at nz
  next u e =>
    have eq : u=z := by by_contra bad; exact nz (by simp [pureLaw,bad])
    exact eq ▸ early_sound e
  next e =>
    apply Classical.byContradiction
    intro bad
    apply nz
    apply retry_preserves_support _ (Good ws) _ _ _ bad
    intro y bybad
    apply map_weight_zero
    intro x eq
    obtain ⟨p,_,hc⟩ := Option.bind_eq_some_iff.mp eq
    exact bybad (check_sound _ p hc)

theorem trial_failure {A H : Type} [Fintype A] [Fintype H] [DecidableEq A]
    (law : Law H) (f : H → Option A) (ok : H → Prop)
    (verified : ∀ h, ok h → (f h).isSome) (cap : ℕ) :
    success (cappedReject law ok cap) ≤ success (retryLaw (mapLaw law f) cap) := by
  have hit := DenseAlgorithmSampling.mass_mono law ok (fun h => (f h).isSome) verified
  have mean : success (mapLaw law f)=law.mass (fun h => (f h).isSome) := by
    rw [success_expect,DenseAlgorithmLaw.map_expect,Law.mass,Law.restricted]
    congr 1
    funext h
    by_cases b : (f h).isSome <;> simp [b]
  have hf := attempt_sum_some (mapLaw law f)
  change success (mapLaw law f)=1-_ at hf
  have le : (mapLaw law f).weight none ≤ 1-law.mass ok := by linarith
  simp only [success,attempt_sum_some,capped_failure,retry_failure]
  exact sub_le_sub_left (pow_le_pow_left₀ ((mapLaw law f).weight_nonneg none) le cap) _

theorem run_success (n : ℕ) (ws : List ℕ)
    (first : (2^ws.length)^2 ≤ 64^2*(2*n+1)^2*2^n*IntegerHeadlineDense.excess ws)
    (second : (2^ws.length)^2*(2^budgetBits n)^2 ≤ 64^2*(2*n+1)^4*2^n*(IntegerHeadlineDense.excess ws)^2) :
    (2:ℝ)/3 ≤ success (run n ws) := by
  unfold run
  split
  next => rw [pure_success]; norm_num
  next e =>
    let t := tested_of_empty n ws e
    obtain ⟨_,prob,_,_,_⟩ := with_visible_parameters n ws t first second
    apply prob.trans (trial_failure (trial n ws t) (result n ws t) _ _ (repetitions n ws))
    intro h hh
    obtain ⟨z,hit,hx,hy,ne,eq⟩ := hh
    change (finish (B n ws t h.1) (draws n ws) (pivotKey ws) h.2).1 = some z at hit
    unfold result
    rw [hit]
    exact check_some ws z hx hy ne eq

end PESS.IntegerDenseRun
