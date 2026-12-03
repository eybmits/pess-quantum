import Historical.IntegerLimitedBatch
import Historical.IntegerFairSequence

/-! Generate address ranks one at a time with bounded fair draws. The
continuation of a draw receives only the current bounded buffer. A mathematical
vector of all ranks appears in the specification of the law. -/
namespace PESS.IntegerLimitedFairStream
open DenseBin DenseAlgorithmLaw IntegerFairProgram PaperBirthday IntegerLimitedBatch
open PrimeHash
noncomputable section
open Classical

variable {W A : Type} {cap : ℕ}

/-- Overflow is absorbing, and every reachable buffer stores at most cap words. -/
def insert? (b : Option (Buffer W cap)) (x : Option W) : Option (Buffer W cap) :=
  match b,x with
  | none,_ => none
  | some b,none => some b
  | some b,some w =>
    if h : 0<b.room then some ⟨w::b.words,b.room-1,by have := b.bound; simp only [List.length_cons]; omega⟩
    else none

theorem retained_le (b : Buffer W cap) : b.words.length≤cap := by have := b.bound; omega

variable {M : ℕ} [NeZero M]
variable (read : Fin M → Option W) (finish : Option (Buffer W cap) → A)

/-- Fixed-depth control allows a timeout on any fair-bit rank. An
overflowed path may expend the remaining draws within the same budget. -/
def program : (k : ℕ) → Option (Buffer W cap) → Program A k
  | 0, b => .ret (finish b)
  | k+1,b => .rank M (NeZero.pos M) fun i => program k (insert? b (read i))

def play (xs : List (Fin M)) (b : Option (Buffer W cap)) :=
  xs.foldl (fun prev i => insert? prev (read i)) b

omit [NeZero M] in
private theorem play_none (xs : List (Fin M)) : play read xs (none : Option (Buffer W cap)) = none := by
  induction xs with
  | nil => rfl
  | cons x xs ih => exact ih

omit [NeZero M] in
private theorem play_value (xs : List (Fin M)) (b : Buffer W cap) :
    (play read xs (some b)).map Buffer.words = if (xs.filterMap read).length≤b.room then
      some ((xs.filterMap read).reverse ++ b.words) else none := by
  induction xs generalizing b with
  | nil => simp [play]
  | cons i xs ih =>
    change (play read xs (insert? (some b) (read i))).map _ = _
    cases e : read i with
    | none => simpa [insert?,e] using ih b
    | some w =>
      simp only [List.filterMap_cons,e,List.length_cons,List.reverse_cons,List.append_assoc,
        List.singleton_append]
      by_cases h : 0 < b.room
      · let t : Buffer W cap := ⟨w::b.words,b.room-1,by have := b.bound; simp only [List.length_cons]; omega⟩
        have f : insert? (some b) (some w)=some t := by simp [insert?,h,t]
        rw [f,ih]
        have cond : (List.filterMap read xs).length ≤ t.room ↔ (List.filterMap read xs).length + 1 ≤ b.room := by
          change _ ≤ b.room-1 ↔ _; omega
        simp [cond,t] at *
      · rw [show insert? (some b) (some w)=none by simp [insert?,h],play_none]
        simp only [Option.map_none]
        rw [ite_eq_right (by omega)]

/-- Ideal rank draws have the exact uniform-vector law. -/
theorem ideal [Fintype A] (k : ℕ) (b : Option (Buffer W cap)) (f : A → ℝ) :
    (idealLaw (program read finish k b)).expect f =
      (uniformLaw (Fin k → Fin M)).expect (fun x => f (finish (play read (List.ofFn x) b))) := by
  induction k generalizing b with
  | zero => simp [program,idealLaw,pure_expect,play,Law.expect_const]
  | succ k ih =>
    simp only [program,idealLaw,bind_expect,ih]
    let g := fun x : Fin (k+1) → Fin M => f (finish (play read (List.ofFn x) b))
    rw [← uniform_equiv (Fin.consEquiv (fun _ : Fin (k+1) => Fin M)) g,uniform_prod]
    apply congrArg (uniformLaw (Fin M)).expect
    funext a
    apply congrArg (uniformLaw (Fin k → Fin M)).expect
    funext tail
    simp [g,List.ofFn_succ,play]

omit [NeZero M] in
/-- Restoring chronological order before the final scan gives exactly the
list of valid outputs, or a cap failure. It uses at most a second cap-sized
buffer. -/
theorem replay_words (xs : List (Fin M)) :
    (play read xs (some (empty W cap))).map (fun b => b.words.reverse) =
      if (xs.filterMap read).length≤cap then some (xs.filterMap read) else none := by
  have h := play_value read xs (empty W cap)
  calc
    _ = Option.map List.reverse ((play read xs (some (empty W cap))).map Buffer.words) := by
      cases play read xs (some (empty W cap)) <;> rfl
    _ = _ := by
      rw [h]
      simp only [empty,List.append_nil]
      split <;> simp

/-- The probability loss for the genuinely bounded fair-bit implementation
is measured against an ordinary uniform vector, for any bounded score. -/
theorem fair_loss [Fintype A] (k calls : ℕ) (b : Option (Buffer W cap)) (f : A → Set.Icc (0:ℝ) 1) :
    (uniformLaw (Fin k → Fin M)).expect (fun x => (f (finish (play read (List.ofFn x) b))).val) -
      (fairLaw calls (program read finish k b)).expect (score f) ≤ (k:ℝ)/(32*(calls+1)) := by
  have h := loss calls (program read finish k b) f
  rwa [ideal] at h
end
end PESS.IntegerLimitedFairStream
