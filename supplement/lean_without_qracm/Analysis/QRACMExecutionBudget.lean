import PESS.HybridClassicalExecution
import Mathlib.Algebra.Order.Floor.Ring

/-! Composition rules for an execution whose worst-path running time and
classical storage share a real-valued budget. Quantum workspace is separate. -/
namespace PESS.QRACMExecutionBudget
open HybridExecution DenseBin DenseAlgorithmLaw ClassicalCoordinates
noncomputable section
open Classical

variable {A B : Type} [Fintype A] [Fintype B]
def Fits (e : Execution A) (t : ℝ) (bits : ℕ) := e.WorkBound t ∧ e.SpaceBound bits ⌊t⌋₊

omit [Fintype A] in
theorem of_path {e : Execution A} {t : ℝ} {bits : ℕ}
    (h : ∀ i, let u:=e.usage i; (u.work:ℝ)≤t ∧ u.activeBits≤bits ∧ (u.retainedRecords:ℝ)≤t) :
    Fits e t bits :=
  ⟨fun i=>(h i).1,fun i=>⟨(h i).2.1,Nat.le_floor (h i).2.2⟩⟩

omit [Fintype A] in
theorem path {e : Execution A} {t : ℝ} {bits : ℕ} (ht : 0≤t) (h : Fits e t bits) (i : e.History) :
    let u:=e.usage i; (u.work:ℝ)≤t ∧ u.activeBits≤bits ∧ (u.retainedRecords:ℝ)≤t :=
  ⟨h.1 i,(h.2 i).1,(by exact_mod_cast (h.2 i).2 : ((e.usage i).retainedRecords:ℝ)≤(⌊t⌋₊:ℕ)).trans (Nat.floor_le ht)⟩

theorem mono {e : Execution A} {t t' : ℝ} {b b' : ℕ} (h : Fits e t b) (a : t≤t') (c : b≤b') :
    Fits e t' b' := ⟨fun i=>(h.1 i).trans a,Execution.space_mono e h.2 c (Nat.floor_le_floor a)⟩

omit [Fintype A] in
theorem prepend {e : Execution A} {t : ℝ} {bits : ℕ} (h : Fits e t bits) (tpos : 0≤t)
    (u : Usage) {s : ℝ} (hu : (u.work:ℝ)≤s) (q : u.activeBits≤bits) (c : (u.retainedRecords:ℝ)≤s) :
    Fits (e.prepend [] u) (s+t) bits := by
  apply of_path; intro i
  have H := path tpos h i
  change ((u.thenUse (e.usage i)).work:ℝ)≤_ ∧ max u.activeBits (e.usage i).activeBits≤_ ∧ ((max u.retainedRecords (e.usage i).retainedRecords:ℕ):ℝ)≤_
  rw [Usage.work_thenUse,Nat.cast_add,Nat.cast_max]
  exact ⟨add_le_add hu H.1,max_le q H.2.1,max_le (c.trans (le_add_of_nonneg_right tpos)) (H.2.2.trans (le_add_of_nonneg_left ((Nat.cast_nonneg _).trans hu)))⟩

omit [Fintype A] in
theorem retain {e : Execution A} {t : ℝ} {bits : ℕ} (h : Fits e t bits) (ht : 0≤t)
    (n : ℕ) {s : ℝ} (hn : (n:ℝ)≤s) : Fits (e.retain n) (s+t) bits := by
  apply of_path; intro i
  have H := path ht h i
  change (((e.usage i).retain n).work:ℝ)≤_ ∧ (e.usage i).activeBits≤_ ∧ ((n+(e.usage i).retainedRecords:ℕ):ℝ)≤_
  rw [Usage.work_retain,Nat.cast_add]
  exact ⟨H.1.trans (le_add_of_nonneg_left ((Nat.cast_nonneg _).trans hn)),H.2.1,add_le_add hn H.2.2⟩

theorem bind {e : Execution A} (f : A → Execution B) {t s : ℝ} {bits : ℕ}
    (h : Fits e t bits) (k : ∀a,Fits (f a) s bits) (ht : 0≤t) (hs : 0≤s) :
    Fits (e.bind f) (t+s) bits :=
  ⟨Execution.bind_workBound e f _ _ h.1 (fun a=>(k a).1),
    Execution.bind_space e f _ _ (mono h (le_add_of_nonneg_right hs) le_rfl).2
      (fun a=>(mono (k a) (le_add_of_nonneg_left ht) le_rfl).2)⟩

omit [Fintype A] [Fintype B] in
theorem processed {e : Execution A} (f : A → Run B) (records : ℕ) {t s : ℝ} {bits : ℕ}
    (h : Fits e t bits) (k : ∀a,((f a).cost:ℝ)≤s) (c : (records:ℝ)≤s) (ht : 0≤t) :
    Fits (e.processed f records) (t+s) bits := by
  apply of_path; intro i
  have H := path ht h i
  let a := e.flow.result i
  change (((e.usage i).thenUse {classicalOps:=(f a).cost,retainedRecords:=records}).work:ℝ)≤_ ∧ max (e.usage i).activeBits 0≤_ ∧ ((max (e.usage i).retainedRecords records:ℕ):ℝ)≤_
  rw [Usage.work_thenUse,Nat.cast_add,Nat.cast_max,Nat.max_zero]
  exact ⟨add_le_add H.1 (k a),H.2.1,max_le (H.2.2.trans (le_add_of_nonneg_right ((Nat.cast_nonneg _).trans c))) (c.trans (le_add_of_nonneg_left ht))⟩

end
end PESS.QRACMExecutionBudget
