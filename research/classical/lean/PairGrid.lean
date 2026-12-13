import PairExpansion
import SameResidue
import Shifts
import Joint
import Translate

/-! Apply the integer translation argument to the exact events and
the balanced label agreement in the pair expansion. -/
namespace PESS.ClassicalBridge.Matrices.Pairs
open ClassicalMass ClassicalMass.Transfer SparseProjection Module Submodule
open Fibre Pivot Parameters Grid Finset Classical
noncomputable section
set_option maxHeartbeats 600000
variable {m : ℕ}

def corner (P : Params) (q : Point (m+6)) : Vec m :=
  fun i => P.U * (first q i : ℤ) + 1

def site (P : Params) (q : Point (m+6)) (u : Prefix P m) : Vec m :=
  fun i => sample P q u i

theorem site_at (P : Params) (q : Point (m+6)) (u : Prefix P m) (i : Fin m) :
    site P q u i = corner P q i + (u i).val := by
  simp only [site,sample,ClassicalSurvival.SixSeed.entry,corner,Nat.cast_add,
    Nat.cast_mul,Nat.cast_one]
  ring

theorem site_inj (P : Params) (q : Point (m+6)) : Function.Injective (site P q) := by
  intro u z h
  funext i
  have he := congrFun h i
  rw [site_at,site_at] at he
  exact Fin.ext (Int.ofNat_inj.mp (add_left_cancel he))

theorem site_in (P : Params) (q : Point (m+6)) (u : Prefix P m) :
    box (corner P q) P.U (site P q u) := by
  intro i
  rw [site_at]
  have h := (u i).isLt
  omega

theorem site_onto (P : Params) (q : Point (m+6)) (y : Vec m) (h : box (corner P q) P.U y) :
    ∃ u, site P q u = y := by
  let u : Prefix P m := fun i =>
    ⟨(y i - corner P q i).toNat, by have := h i; omega⟩
  refine ⟨u, ?_⟩
  funext i
  rw [site_at]
  have := h i
  simp only [u]
  omega

theorem row_zero (v : Columns m) (y : Vec m) :
    form y (A v 1) = 0 ↔ ∑ i, total (v i) * y i = 0 := by
  simp only [form,LinearMap.coe_mk,AddHom.coe_mk,A_one]
  norm_cast

theorem null_iff (v w : Columns m) (y : Vec m) :
    Grid.null (exactSpace (A v) (A w) 1) y ↔
      (∑ i, total (v i) * y i = 0) ∧ (∑ i, total (w i) * y i = 0) := by
  rw [Grid.null,exactSpace,sup_le_iff,span_singleton_le_iff_mem,
    span_singleton_le_iff_mem,LinearMap.mem_ker,LinearMap.mem_ker,row_zero,row_zero]

theorem nonzero (v : Columns m) (hv : v ∈ candidates m) : total ∘ v ≠ 0 := by
  intro he
  apply (mem.mp hv).2.2
  funext i
  rw [A_one,show total (v i) = 0 from congrFun he i,Int.cast_zero,Pi.zero_apply]

theorem site_both (P : Params) (q : Point (m+6)) (v w : Columns m)
    (hv : v ∈ candidates m) (hw : w ∈ candidates m) (u : Prefix P m) :
    u ∈ both P q v w ↔ Grid.null (exactSpace (A v) (A w) 1) (site P q u) := by
  rw [both,mem_filter, and_iff_right (mem_univ _),null_iff]
  exact ⟨fun h => ⟨h.1.2,h.2.2⟩,
    fun h => ⟨⟨nonzero v hv,h.1⟩,⟨nonzero w hw,h.2⟩⟩⟩

def margin (P : Params) := (4*shiftFactor)*(P.a*P.b*P.c*P.d)

theorem translated (P : Params) (q : Point (m+6)) (v w : Columns m)
    (hv : v ∈ candidates m) (hw : w ∈ candidates m) (C : Combined P v w)
    (hf : 4*m*margin P ≤ P.U) :
    let s := finrank ℚ (exactSpace (A v) (A w) 1)
    C.N * (same P q v w).card ≤ 2*P.U^(m-s) ∧
    C.N * (same P q v w).card ≤ (both P q v w).card + 4*m*margin P*P.U^(m-(s+1)) := by
  have h (u : Prefix P m) (hu : u ∈ same P q v w) :=
    (mem_filter.mp hu).1
  refine translate _ _ (site P q) C.shift _ (corner P q) (NeZero.pos _) hf
    (site_inj P q) (fun u _ => site_in P q u)
    (fun u hu => (site_both P q v w hv hw u).mp (h u hu)) ?_
    C.bound (fun g => (null_iff v w _).mpr ⟨C.zero_v g,C.zero_w g⟩) ?_
  · intro y hbox he
    obtain ⟨u,rfl⟩ := site_onto P q y hbox
    exact ⟨u, (site_both P q v w hv hw u).mpr he, rfl⟩
  · have aux (u : Prefix P m) (hu : u ∈ same P q v w) :=
      same_residue P v w (sample P q u) (mem_filter.mp (h u hu)).2.1
        (mem_filter.mp (h u hu)).2.2 (mem_filter.mp hu).2
    exact fun i hi j hj g z he => C.separate (site P q i) (site P q j) g z (aux i hi) (aux j hj) he

theorem translations (P : Params) (v w : Columns m) (hs : Sizes P p₀ p₁ p₂ p₃ m) :
    Nonempty (Combined P v w) :=
  combined P v w hs (shifts v w)

set_option pp.fullNames true
#print axioms site_both
#print axioms translated
#print axioms translations
end
end PESS.ClassicalBridge.Matrices.Pairs
