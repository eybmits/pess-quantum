import Historical.PaddedDenseEncoding
import Historical.SmallOriginal

/-! A common, checked output for finite modular experiments. A reported pair
contains the two original masks, and failure keeps its own probability mass. -/
namespace PESS.ModularBranchLaw

open DenseBin DenseAlgorithmLaw PaddedDense PivotAccess PaperSimpleSampler

abbrev Word (ws : List ℕ) := {x : List Bool // x.length = ws.length}

instance wordFintype (ws : List ℕ) : Fintype (Word ws) :=
  Fintype.subtype (ResidueFamily.inputs ws) (fun _ => ResidueFamily.mem_inputs)

abbrev Witness (ws : List ℕ) := Word ws × Word ws

def raw {ws : List ℕ} (v : Witness ws) : Mask × Mask := (v.1.val, v.2.val)

instance solutionDecidable (ws : List ℕ) (q : ℕ) (xy : Mask × Mask) :
    Decidable (originalSolution ws q xy) := by unfold originalSolution; infer_instance

/-- Recheck both original lengths, distinctness, and equality modulo q. -/
def check (ws : List ℕ) (q : ℕ) : Option (Mask × Mask) → Option (Witness ws)
  | none => none
  | some xy => if h : originalSolution ws q xy then
      some (⟨xy.1,h.1⟩,⟨xy.2,h.2.1⟩) else none

theorem check_some_iff (ws : List ℕ) (q : ℕ) (o : Option (Mask × Mask)) (v : Witness ws) :
    check ws q o = some v ↔ o = some (raw v) ∧ originalSolution ws q (raw v) := by
  rcases v with ⟨⟨x,hx⟩,⟨y,hy⟩⟩
  cases o with
  | none => simp [check]
  | some xy =>
    rcases xy with ⟨l,r⟩
    by_cases h : originalSolution ws q (l,r)
    · simp [check, h, raw, Prod.ext_iff, Subtype.ext_iff]; grind
    · simp [check, h, raw]; grind

theorem check_isSome (ws : List ℕ) (q : ℕ) (o : Option (Mask × Mask)) :
    (check ws q o).isSome ↔ ∃ xy, o = some xy ∧ originalSolution ws q xy := by
  cases o with
  | none => simp [check]
  | some xy => by_cases h : originalSolution ws q xy <;> simp [check,h]

noncomputable def push {Ω : Type*} [Fintype Ω] (ws : List ℕ) (q : ℕ) (L : Law Ω)
    (project : Ω → Option (Mask × Mask)) : Law (Option (Witness ws)) :=
  mapLaw L (fun x => check ws q (project x))

/-- The success mass is exactly the mass of genuinely valid projected pairs. -/
theorem push_success {Ω : Type*} [Fintype Ω] (ws : List ℕ) (q : ℕ) (L : Law Ω)
    (project : Ω → Option (Mask × Mask)) :
    success (push ws q L project) = L.mass (fun x => ∃ xy,
      project x = some xy ∧ originalSolution ws q xy) := by
  classical
  rw [success_expect,push,DenseAlgorithmLaw.map_expect]
  unfold Law.mass Law.restricted
  congr 1
  funext x
  simp only [check_isSome]

/-- No invalid pair has positive output weight, regardless of the input law. -/
theorem push_invalid {Ω : Type*} [Fintype Ω] (ws : List ℕ) (q : ℕ) (L : Law Ω)
    (project : Ω → Option (Mask × Mask)) (v : Witness ws)
    (bad : ¬originalSolution ws q (raw v)) : (push ws q L project).weight (some v) = 0 :=
  map_weight_zero _ _ _ (fun _ h => bad ((check_some_iff ..).mp h).2)

/-- If every positive-weight stopping history returns a valid original pair,
validation preserves the stopping probability exactly. -/
theorem push_option_success {α : Type*} [Fintype α] (ws : List ℕ) (q : ℕ)
    (L : Law (Option α)) (extract : α → Option (Mask × Mask))
    (valid : ∀ a, L.weight (some a) ≠ 0 → ∃ xy, extract a = some xy ∧ originalSolution ws q xy) :
    success (push ws q L (fun o => o.bind extract)) = success L := by
  have eq : (fun o : Option α => check ws q (o.bind extract)) =
      (fun o => o.bind fun a => check ws q (extract a)) := by funext o; cases o <;> rfl
  rw [push,eq]
  apply mapOption_success
  intro a h
  by_contra hn
  have ok := (check_isSome ws q (extract a)).mpr (valid a hn)
  simp [h] at ok

/-- The projector may also consume the failure symbol directly, provided it
preserves failure and validates every supported stopping history. -/
theorem push_options_success {α : Type*} [Fintype α] (ws : List ℕ) (q : ℕ)
    (L : Law (Option α)) (f : Option α → Option (Mask × Mask)) (hnone : f none = none)
    (valid : ∀ a, L.weight (some a) ≠ 0 → ∃ xy, f (some a) = some xy ∧ originalSolution ws q xy) :
    success (push ws q L f) = success L := by
  have e : (fun o : Option α => o.bind (fun a => f (some a))) = f := by
    funext o
    cases o with
    | none => exact hnone.symm
    | some a => rfl
  simpa only [e] using push_option_success ws q L (fun a => f (some a)) valid

/-- A deterministic original witness survives the common output check. -/
theorem push_pure_success (ws : List ℕ) (q : ℕ) (xy : Mask × Mask)
    (valid : originalSolution ws q xy) :
    success (push ws q (pureLaw ()) (fun _ => some xy)) = 1 := by
  rw [success_expect,push,DenseAlgorithmLaw.map_expect,pure_expect]
  simp [check_isSome,valid]

def mergePair (ab : MaskPair × MaskPair) : Mask × Mask :=
  (ResidueFamily.merge ab.1,ResidueFamily.merge ab.2)

theorem mergePair_valid {ws os : List ℕ} {q : ℕ} {ab : MaskPair × MaskPair}
    (h : validPair ws os (residue q) ab) : originalSolution (ws++os) q (mergePair ab) := by
  obtain ⟨al,ar,bl,br,neq,key⟩ := h
  refine ⟨by simp [mergePair,ResidueFamily.merge,al,ar],
    by simp [mergePair,ResidueFamily.merge,bl,br],ResidueFamily.merge_distinct al bl neq,?_⟩
  rw [←ResidueFamily.merge_key ws os ab.1 al,←ResidueFamily.merge_key ws os ab.2 bl] at key
  unfold residue pivotKey at key
  exact_mod_cast key

variable (ws os : List ℕ) (q d : ℕ) [NeZero q]

noncomputable def low (hd : d≤ws.length) (bound : ℕ) : Law (Option (Witness (ws++os))) :=
  push (ws++os) q (SmallOriginal.run ws os q d hd bound) (fun o =>
    o.bind fun a => (SmallOriginal.result ws os q d a).map mergePair)

theorem low_success_eq (hd : d≤ws.length) (bound : ℕ) :
    success (low ws os q d hd bound) = success (SmallOriginal.run ws os q d hd bound) := by
  apply push_option_success
  intro a pos
  obtain ⟨xy,h,sound⟩ := SmallOriginal.verified ws os q d bound a pos
  exact ⟨_, by simp [h], mergePair_valid sound⟩

theorem low_success (hd : d≤ws.length) (bound : ℕ) (hq : q<2^(ws++os).length)
    (threshold : binaryExcess (residueWeights (q:=q) (ws++os)) ≤ bound) :
    (2:ℝ)/3 ≤ success (low ws os q d hd bound) := by
  rw [low_success_eq]
  exact (SmallOriginal.small_deficit ws os q d hd bound hq threshold).1

theorem low_invalid (hd : d≤ws.length) (bound : ℕ) (v : Witness (ws++os))
    (bad : ¬originalSolution (ws++os) q (raw v)) : (low ws os q d hd bound).weight (some v) = 0 :=
  push_invalid _ _ _ _ _ bad

end PESS.ModularBranchLaw
