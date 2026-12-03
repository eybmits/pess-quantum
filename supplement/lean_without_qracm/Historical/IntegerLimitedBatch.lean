import Historical.IntegerHeadlineBatches
import Mathlib.Data.List.OfFn

/-! Stream the two birthday address sequences through a bounded ordinary
buffer. A successful early dictionary terminates before consuming any
addresses. The cap is on valid decoded records and applies to every history.
The finite-law estimate below is unconditional over the entire experiment. -/
namespace PESS.IntegerLimitedBatch

open PaperBirthday IntegerHeadlineBatches DenseBin

structure Buffer (W : Type) (cap : ℕ) where
  words : List W
  room : ℕ
  bound : words.length + room = cap

def empty (W : Type) (cap : ℕ) : Buffer W cap := ⟨[],cap,by simp⟩

private def put {W cap} (b : Buffer W cap) (x : W) (room : 0 < b.room) : Buffer W cap :=
  ⟨x::b.words,b.room-1,by have := b.bound; simp only [List.length_cons]; omega⟩

/-- Descending indices make prepending preserve the order of the original
two tapes. The two state variables are the index and the bounded buffer.
No address sequence is materialized by this loop. -/
def consume {W cap} (read : ℕ → Option W) : ℕ → Buffer W cap → Option (Buffer W cap)
  | 0, b => some b
  | k+1, b =>
    match read k with
    | none => consume read k b
    | some x => if h : 0 < b.room then consume read k (put b x h) else none

private def values {W} (read : ℕ → Option W) (k : ℕ) :=
  (List.ofFn (fun i : Fin k => read i.val)).filterMap id

private theorem values_succ {W} (read : ℕ → Option W) (k : ℕ) :
    values read (k+1) = values read k ++ (read k).toList := by
  rw [values,List.ofFn_succ_last,List.filterMap_append]
  cases h : read k <;> simp [values,h]

theorem consume_spec {W cap} (read : ℕ → Option W) (k : ℕ) (b : Buffer W cap) :
    (consume read k b).map Buffer.words =
      if (values read k).length ≤ b.room then some (values read k ++ b.words) else none := by
  induction k generalizing b with
  | zero => simp [consume,values]
  | succ k ih =>
    rw [values_succ]
    cases r : read k with
    | none => simpa [consume,r] using ih b
    | some x =>
      simp only [consume,r,Option.toList_some,List.length_append,List.length_singleton]
      split
      next h =>
        rw [ih]
        have cond : (values read k).length ≤ b.room-1 ↔ (values read k).length+1 ≤ b.room := by omega
        simp only [put,cond,List.append_assoc,List.singleton_append]
      next h =>
        rw [ite_eq_right (by omega)]
        rfl

variable {W : Type} [DecidableEq W]

private def readAt (B : DensePlan W) (k : ℕ) (h : B.History k) (i : ℕ) : Option W :=
  if hi : i < k+k then B.decode h.1.1 h.1.2 (Fin.append h.2.1 h.2.2 ⟨i,hi⟩) else none

omit [DecidableEq W] in
private theorem read_values (B : DensePlan W) (k : ℕ) (h : B.History k) :
    values (readAt B k h) (k+k) = decodedTapes (B.decode h.1.1 h.1.2) h.2 := by
  have eq : (fun i : Fin (k+k) => readAt B k h i.val) =
      (B.decode h.1.1 h.1.2) ∘ (Fin.append h.2.1 h.2.2) := by
    funext i
    simp [readAt,i.isLt]
  rw [values,eq,← List.map_ofFn,List.ofFn_fin_append]
  simp [decodedTapes,List.filterMap_map]

def retained (B : DensePlan W) (k : ℕ) (h : B.History k) : ℕ :=
  if (B.early h.1.1).isSome then 0 else (decodedTapes (B.decode h.1.1 h.1.2) h.2).length

def capped (B : DensePlan W) (cap k : ℕ) (key : W → ℤ) (h : B.History k) : Option (W × W) :=
  match B.early h.1.1 with
  | some z => some z
  | none => (consume (readAt B k h) (k+k) (empty W cap)).bind fun buf => (sortScan key buf.words).1

theorem capped_spec (B : DensePlan W) (cap k : ℕ) (key : W → ℤ) (h : B.History k) :
    capped B cap k key h = if retained B k h ≤ cap then (finish B k key h).1 else none := by
  cases early : B.early h.1.1 with
  | some z => simp [capped,retained,finish,early]
  | none =>
    have e := consume_spec (readAt B k h) (k+k) (empty W cap)
    rw [read_values] at e
    change _ = (if _ ≤ cap then some (_ ++ []) else none) at e
    simp only [List.append_nil] at e
    simp only [capped,retained,finish,early,Option.isSome_none,Bool.false_eq_true,ite_false]
    by_cases fits : (decodedTapes (B.decode h.1.1 h.1.2) h.2).length ≤ cap
    · simp only [fits,ite_true] at e ⊢
      cases b : consume (readAt B k h) (k+k) (empty W cap) <;> simp_all
    · simp only [fits,ite_false] at e ⊢
      cases b : consume (readAt B k h) (k+k) (empty W cap) <;> simp_all

/-- An explicit bound on the loss of success for the very same terminal
sort-and-scan trial. The expectation includes failed setups and early hits. -/
theorem success_loss (B : DensePlan W) (cap k : ℕ) (hc : 0 < cap) (key : W → ℤ)
    (p : Law (B.History k)) :
    p.mass (fun h => ((finish B k key h).1).isSome) -
        p.expect (fun h => (retained B k h : ℝ)) / (cap:ℝ) ≤
      p.mass (fun h => (capped B cap k key h).isSome) := by
  classical
  have loss := p.threshold_mul_mass_le (fun h => (retained B k h:ℝ))
    (fun _ => Nat.cast_nonneg _) (cap:ℝ)
  have pos : (0:ℝ)<cap := by exact_mod_cast hc
  have overflow : p.mass (fun h => cap < retained B k h) ≤
      p.expect (fun h => (retained B k h:ℝ)) / (cap:ℝ) := by
    apply (le_div_iff₀ pos).2
    simpa only [Nat.cast_lt, mul_comm] using loss
  have union : p.mass (fun h => ((finish B k key h).1).isSome) ≤
      p.mass (fun h => (capped B cap k key h).isSome) + p.mass (fun h => cap < retained B k h) := by
    simp only [DenseAlgorithmRejection.mass_eq_sum,← Finset.sum_add_distrib]
    apply Finset.sum_le_sum
    intro h _
    by_cases fits : retained B k h ≤ cap
    · simp [capped_spec,fits,Nat.not_lt.mpr fits]
      split <;> rfl
    · simp [capped_spec,fits,lt_of_not_ge fits]
      split <;> first | exact le_rfl | exact p.weight_nonneg _
  linarith

end PESS.IntegerLimitedBatch
