import Historical.PaddedDenseEncoding

/-! The deterministic first phase of the padded modular dense procedure.
The first short relation found in a scheduled prefix is extended by zero bits
and projected back to the original weights. -/
namespace PESS.PaddedShort
open PivotAccess ResidueFamily PaddedDense PESSProof.Dictionary PESSProof.Integer

private def extend (suffix : List ℕ) (z : List Sign) : Mask × Mask :=
  let tail := List.replicate suffix.length false
  (pos z++tail,neg z++tail)

private def one (ws : List ℕ) (q i d : ℕ) : Option (Mask × Mask) :=
  let W := padded ws q
  (balancedTest (W.take i) d).map fun z =>
    originalPair ws.length (extend (W.drop i) z)

/-- Traverse all scheduled block indices, stopping at the first successful
balanced meet-in-the-middle short-relation test. -/
def scan (ws : List ℕ) (q h₀ : ℕ) (d : Fin (h₀+1) → ℕ) : Option (Mask × Mask) :=
  (List.finRange (h₀+1)).findSome? (fun i => one ws q i.val (d i))

private theorem one_sound (ws : List ℕ) (q i d : ℕ) [NeZero q] {u : Mask × Mask}
    (hit : one ws q i d=some u) : originalSolution ws q u := by
  let W := padded ws q
  let left := W.take i
  let right := W.drop i
  let tail := List.replicate right.length false
  obtain ⟨z,hz,eq⟩ := Option.map_eq_some_iff.mp hit
  obtain ⟨hp,hn,ne,he⟩ := balancedTest_sound hz
  have app : left++right=W := List.take_append_drop ..
  have len : left.length+right.length=W.length := by
    simpa only [List.length_append] using congrArg List.length app
  have member (x : Mask) (hx : x.length=left.length) : x++tail ∈ inputs W := by
    apply mem_inputs.mpr
    simpa only [List.length_append,hx,tail,List.length_replicate] using len
  have ss (x : Mask) (hx : x.length=left.length) :
      selectedSum W (x++tail)=selectedSum left x+selectedSum right tail := by
    simpa only [app] using selected_append left right x tail hx
  have eqSum : pivotKey W (pos z++tail)=pivotKey W (neg z++tail) :=
    congrArg Int.ofNat <| (ss _ hp).trans <| (congrArg (·+selectedSum right tail) he).trans (ss _ hn).symm
  have diff : pos z++tail ≠ neg z++tail := by
    intro hh
    exact ne (List.append_cancel_right hh)
  subst u
  exact project ws q (Nat.pos_of_ne_zero (NeZero.ne q)) _ _ (member _ hp) (member _ hn) diff eqSum

theorem scan_sound (ws : List ℕ) (q h₀ : ℕ) (d : Fin (h₀+1) → ℕ) [NeZero q] {u : Mask × Mask}
    (hit : scan ws q h₀ d=some u) : originalSolution ws q u := by
  obtain ⟨i,_,hi⟩ := List.exists_of_findSome?_eq_some hit
  exact one_sound ws q i.val (d i) hi

/-- An empty scan discharges the no-short-relation premise for every arm
of the probabilistic dense procedure. -/
theorem scan_none (ws : List ℕ) (q h₀ : ℕ) (d : Fin (h₀+1) → ℕ)
    (empty : scan ws q h₀ d=none) :
    ∀ i, balancedTest ((padded ws q).take i.val) (d i)=none := by
  intro i
  have h := List.findSome?_eq_none_iff.mp empty i (List.mem_finRange i)
  simpa only [one,Option.map_eq_none_iff] using h

end PESS.PaddedShort
