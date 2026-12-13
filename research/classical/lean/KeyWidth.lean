import CountedTree

/-! A common width for all keys suffices for binary trie joins. -/
namespace PESS.ClassicalTree.Execution
variable {t u n : ℕ} {P : Input t u}

structure KeyBounds (P : Input t u) (n : ℕ) : Prop where
  residue : ∀ (k : ℕ) (x : ℤ), (x % (P.modulus k:ℤ)).natAbs < 2^n
  root : ∀ x : Block t u 3, (wt P 3 x).natAbs < 2^n

theorem KeyBounds.neg (h : KeyBounds P n) (x : Block t u 3) :
    (-wt P 3 x).natAbs < 2^n := by simpa only [Int.natAbs_neg] using h.root x

#print axioms KeyBounds.neg
end PESS.ClassicalTree.Execution
