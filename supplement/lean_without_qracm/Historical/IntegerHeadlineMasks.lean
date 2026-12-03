import Analysis.IntegerStructure
import PESS.CarryCore
import Historical.ResidueFamilyDense

/-! Original index sets and literal ordinary-RAM mask keys on the same input. -/
namespace PESS.IntegerHeadlineMasks
open scoped BigOperators
open IntegerStructure PivotAccess ResidueFamily PESSProof.Integer CarryCore

/-- Coordinates marked true in the order of the input coefficients. -/
def positions (m : ℕ) (x : Mask) : Finset (Fin m) :=
  Finset.univ.filter fun i => x[i.val]!

private def maskOf {m : ℕ} (s : Finset (Fin m)) : Mask :=
  List.ofFn (fun i => decide (i∈s))

private theorem positions_mask {m : ℕ} (s : Finset (Fin m)) : positions m (maskOf s)=s := by
  ext i
  simp [positions,maskOf,getElem!_pos]

private theorem mask_positions {m : ℕ} (x : Mask) (len : x.length=m) : maskOf (positions m x)=x := by
  subst m
  refine Eq.trans ?_ (List.ofFn_get x)
  unfold maskOf
  apply congrArg List.ofFn
  funext i
  simp [positions,getElem!_pos]

private theorem selected {m : ℕ} (w : Fin m → ℕ) (f : Fin m → Bool) :
    selectedSum (List.ofFn w) (List.ofFn f)=∑ i, if f i then w i else 0 := by
  induction m with
  | zero => simp [selectedSum]
  | succ m ih => rw [List.ofFn_succ,List.ofFn_succ,selectedSum,ih,Fin.sum_univ_succ]

private theorem key_mask {m : ℕ} (w : Fin m → ℕ) (s : Finset (Fin m)) :
    pivotKey (List.ofFn w) (maskOf s)=(value w s : ℤ) := by
  unfold pivotKey maskOf
  rw [selected]
  simp [value]

/-- Exact agreement of the collision excess for subset coordinates and for
all literal list masks enumerated by the dense birthday scheduler. -/
theorem excess_ofFn {m : ℕ} (w : Fin m → ℕ) :
    totalExcess (value w) = (inputs (List.ofFn w)).card -
      ((inputs (List.ofFn w)).image (pivotKey (List.ofFn w))).card := by
  have image : (Finset.univ : Finset (Finset (Fin m))).image maskOf=inputs (List.ofFn w) := by
    ext x
    constructor
    · rintro h
      obtain ⟨s,_,rfl⟩ := Finset.mem_image.mp h
      exact mem_inputs.mpr (by simp [maskOf])
    · intro h
      exact Finset.mem_image.mpr ⟨positions m x,Finset.mem_univ _,mask_positions x
        (by simpa using mem_inputs.mp h)⟩
  have rel := excess_image_of_commuting (f:=value w) (g:=pivotKey (List.ofFn w)) (φ:=maskOf)
    (τ:=fun v:ℕ => (v:ℤ)) Finset.univ (Function.LeftInverse.injective positions_mask)
    (fun _ _ h => Int.ofNat_inj.mp h) (key_mask w)
  rw [image] at rel
  exact rel.symm

/-- A collision of valid list masks gives distinct index sets with exactly
equal (unreduced) natural subset sums. -/
theorem mask_collision {m : ℕ} (w : Fin m → ℕ) {x y : Mask}
    (hx : x∈inputs (List.ofFn w)) (hy : y∈inputs (List.ofFn w)) (ne : x≠y)
    (eq : pivotKey (List.ofFn w) x=pivotKey (List.ofFn w) y) :
    positions m x≠positions m y ∧ value w (positions m x)=value w (positions m y) := by
  have lx : x.length=m := by simpa using mem_inputs.mp hx
  have ly : y.length=m := by simpa using mem_inputs.mp hy
  refine ⟨fun he => ne ((mask_positions x lx).symm.trans ((congrArg maskOf he).trans (mask_positions y ly))),?_⟩
  apply Int.ofNat_inj.mp
  rw [← key_mask, ← key_mask, mask_positions x lx, mask_positions y ly]
  exact eq

/-- Encode actual subset-index pairs for projection from padded integers. -/
theorem encode_collision (ws : List ℕ) (s t : Finset (Fin ws.length)) (ne : s≠t)
    (eq : value ws.get s=value ws.get t) :
    let x := List.ofFn (fun i => decide (i∈s))
    let y := List.ofFn (fun i => decide (i∈t))
    x ∈ inputs ws ∧ y ∈ inputs ws ∧ x≠y ∧ pivotKey ws x=pivotKey ws y := by
  change maskOf s ∈ inputs ws ∧ maskOf t ∈ inputs ws ∧ maskOf s≠maskOf t ∧ _
  refine ⟨mem_inputs.mpr (by simp [maskOf]),mem_inputs.mpr (by simp [maskOf]),?_,?_⟩
  · exact fun h => ne ((positions_mask s).symm.trans ((congrArg (positions ws.length) h).trans (positions_mask t)))
  · simpa only [List.ofFn_get,maskOf] using
      ((key_mask ws.get s).trans ((congrArg Int.ofNat eq).trans (key_mask ws.get t).symm))

end PESS.IntegerHeadlineMasks
