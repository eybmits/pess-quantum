import Historical.PivotAccessFamily

/-! Finite accounting for the eager table rows and every rank traversal
of the exact integer-target dictionary. Map comparisons and parsing/verification
of a decoded word are separate ordinary operations. -/
namespace PESS.PivotAccess
open scoped BigOperators
open CorrectionAccess CorrectionRank CountingAutomaton CountingEncoding CountingDigits

def traversal {m : ℕ} [NeZero m] (b : PreparedBin m) (r : ℕ) :=
  (CountingCost.unrankWithCost terminal (boxSteps b.digits) b.rows b.start r).2

def countedEnumerate {m : ℕ} [NeZero m] (b : PreparedBin m) (cap : ℕ) :=
  if b.size≤cap then ∑ r ∈ Finset.range b.size, traversal b r else 0

theorem enumerate_traversals (ws : List ℕ) (p : ℕ) [NeZero (modulus [] p)]
    (j : Fin p) (cap : ℕ) :
    countedEnumerate (pivotBins ws p j) cap ≤ cap*(7*ws.length+3) := by
  dsimp only [countedEnumerate]
  split
  · next h =>
    calc
      _ ≤ ∑ _ ∈ Finset.range (pivotBins ws p j).size, (7*ws.length+3) := by
        apply Finset.sum_le_sum
        intro r _
        simpa only [List.length_nil,Nat.mul_zero,Nat.zero_add,traversal,pivotBins_eq,pivotBin] using
          (compiled_resources [] ws p).2 0 (j.val:ℤ) r
      _ = _ := by simp
      _ ≤ _ := Nat.mul_le_mul_right _ h
  · exact Nat.zero_le _

/-- The costed automata use the two suffix tables shared in `build`. Both
builds and the total accepted-class rank traversals are bounded. -/
theorem compiled_and_enumerated (ws os : List ℕ) (p d w : ℕ)
    [NeZero (modulus ws p)] [NeZero (modulus [] p)] {t : ℕ} (tape : Fin t → Fin p) :
    let h := ws.length
    let l := 2*h+os.length
    (rows (digits [] ws p)).2 + (rows (digits ws os p)).2 +
        (∑ i, countedEnumerate (pivotBins ws p (tape i)) (pivotCap h d w)) ≤
      (14*h*p+4*p+h) + (14*l*((h+1)*p)+4*((h+1)*p)+l) +
        t*pivotCap h d w*(7*h+3) := by
  dsimp only
  have a := (compiled_resources [] ws p).1
  have b := (compiled_resources ws os p).1
  simp only [modulus,List.length_nil,zero_add,one_mul,mul_zero] at a
  apply Nat.add_le_add (Nat.add_le_add a b)
  calc
    _ ≤ ∑ _i : Fin t, pivotCap ws.length d w*(7*ws.length+3) :=
      Finset.sum_le_sum (fun i _ => enumerate_traversals ws p (tape i) _)
    _ = _ := by simp [Nat.mul_assoc]

theorem ordinary_records (ws : List ℕ) (p d w : ℕ) [NeZero (modulus [] p)]
    {t : ℕ} (tape : Fin t → Fin p) :
    (∑ i, (enumerate (pivotBins ws p (tape i)) (pivotCap ws.length d w)).length) ≤
      t*pivotCap ws.length d w := by
  calc
    _ ≤ ∑ _i : Fin t, pivotCap ws.length d w := Finset.sum_le_sum (fun _ _ => enumeration_cap ..)
    _ = _ := by simp

/-- One charged automaton traversal per checked address, linear in the number
of encoded bits. The bound holds even when ranks or residues are unsuitable. -/
theorem ordinary_read_traversal (ws os : List ℕ) (p d w : ℕ)
    [NeZero (modulus ws p)] [NeZero (modulus [] p)] {t : ℕ}
    (tape : Fin t → Fin p) (s : ℤ) (i : Fin t) (rank : ℕ) :
    traversal ((build ws os p d w tape).correction (s-(tape i).val)) rank ≤
      7*(2*ws.length+os.length)+3 :=
  (compiled_resources ws os p).2 d (s-(tape i).val) rank

end PESS.PivotAccess
