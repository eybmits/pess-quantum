import Historical.IntegerFairSequence

/-! Maximum number of fair bits requested along any execution of a finite
rank program. A rank m uses at most rejectionCap(calls) tickets, each of
width m.size. The recursion allows all later ranges to depend on the draw. -/
namespace PESS.IntegerFairProgram
open DenseAlgorithmRejection
variable {A B : Type}

def fits (w : ℕ) : {d : ℕ} → Program A d → Prop
  | _,.ret _ => True
  | _,.rank m _ next => m.size ≤ w ∧ ∀ i,fits w (next i)

def bitCap (calls : ℕ) : {d : ℕ} → Program A d → ℕ
  | _,.ret _ => 0
  | _,.rank m _ next => rejectionCap calls * m.size +
      Finset.univ.sup (fun i => bitCap calls (next i))

theorem bit_bound (calls w : ℕ) {d : ℕ} (p : Program A d) (hw : fits w p) :
    bitCap calls p ≤ d*(rejectionCap calls*w) := by
  induction p with
  | ret => simp [bitCap]
  | @rank m pos d next ih =>
    change m.size≤w ∧ _ at hw
    dsimp only [bitCap]
    rw [Nat.succ_mul,Nat.add_comm (d*_)]
    exact Nat.add_le_add (Nat.mul_le_mul_left _ hw.1) (Finset.sup_le fun i _ => ih i (hw.2 i))

theorem fits_bind {d e w : ℕ} (p : Program A d) (f : A → Program B e)
    (hp : fits w p) (hf : ∀ a,fits w (f a)) : fits w (bind f p) := by
  induction p with
  | ret a => exact hf a
  | rank m pos next ih => exact ⟨hp.1,fun i => ih i (hp.2 i)⟩

theorem fits_mapped {d w : ℕ} (p : Program A d) (f : A → B) (h : fits w p) : fits w (mapped f p) := by
  induction p with
  | ret a => trivial
  | rank m pos next ih => exact ⟨h.1,fun i => ih i (h.2 i)⟩

theorem fits_dummy {w : ℕ} (hw : 1≤w) (a : A) (k : ℕ) : fits w (dummy a k) := by
  induction k with
  | zero => trivial
  | succ k h => exact ⟨hw,fun _ => h⟩

theorem fits_pad {d k w : ℕ} (p : Program A d) (hr : d≤k) (hw : 1≤w) (hp : fits w p) :
    fits w (pad p k hr) := by
  have transport (j i : ℕ) (h : i=j) (v : Program A i) (H : fits w v) : fits w (h ▸ v) := by subst j; exact H
  unfold pad
  apply transport
  exact fits_bind p _ hp (fun _ => fits_dummy hw ..)

theorem fits_retry {d w : ℕ} (p : Program (Option A) d) (hw : 1≤w) (hp : fits w p) (k : ℕ) :
    fits w (retry p k) := by
  induction k with
  | zero => trivial
  | succ k ih =>
    apply fits_bind p _ hp
    intro o
    cases o with
    | none => exact ih
    | some a => exact fits_dummy hw ..

theorem fits_prime {w d : ℕ} (s : Finset ℕ) (pos : s.Nonempty) (f : s → Program A d)
    (h : s.card.size≤w) (next : ∀ x,fits w (f x)) : fits w (prime s pos f) :=
  ⟨h,fun _ => next _⟩

theorem fits_vector {d w : ℕ} (m : ℕ) (pos : 0<m) (k : ℕ) (f : (Fin k → Fin m) → Program A d)
    (h : m.size≤w) (next : ∀ x,fits w (f x)) : fits w (vector m pos k f) := by
  induction k with
  | zero => exact next _
  | succ k ih => exact ⟨h, fun x => ih _ (fun tail => next (Fin.cons x tail))⟩

end PESS.IntegerFairProgram
