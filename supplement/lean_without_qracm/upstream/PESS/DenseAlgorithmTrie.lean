module
public import PESS.CountingEncoding
public import PESS.DenseAlgorithmRanked

@[expose] public section

/-!
# Sparse binary dictionaries for sampled ranks

Freshness is tested using a sparse trie of fixed-width binary ranks. The
trie never allocates the padded rank universe. Lookup and insertion follow
one bit path, and insertion adds at most one node per path position.
-/

namespace PESS.DenseAlgorithmTrie

open PESS.CountingEncoding

inductive Trie where
  | empty
  | leaf
  | branch (left right : Trie)
  deriving DecidableEq

def child : Trie → Bool → Trie
  | .branch l r, b => if b then r else l
  | _, _ => .empty

def contains : Trie → List Bool → Bool
  | .leaf, [] => true
  | _, [] => false
  | t, b :: bs => contains (child t b) bs

def insert (t : Trie) : List Bool → Trie
  | [] => .leaf
  | b :: bs =>
      if b then .branch (child t false) (insert (child t true) bs)
      else .branch (insert (child t false) bs) (child t true)

def nodes : Trie → ℕ
  | .empty => 0
  | .leaf => 1
  | .branch l r => 1 + nodes l + nodes r

theorem contains_empty (bs : List Bool) : contains .empty bs = false := by
  induction bs with
  | nil => rfl
  | cons b bs ih => simpa [contains, child] using ih

theorem contains_insert (t : Trie) (bs qs : List Bool) (hlen : bs.length = qs.length) :
    contains (insert t bs) qs = (decide (bs = qs) || contains t qs) := by
  induction bs generalizing t qs with
  | nil =>
      have hq : qs = [] := List.length_eq_zero_iff.mp hlen.symm
      subst qs
      simp [insert, contains]
  | cons b bs ih =>
      cases qs with
      | nil => simp at hlen
      | cons c cs =>
          have hl : bs.length = cs.length := by simpa using hlen
          cases b <;> cases c <;> simp [insert, contains, child, ih _ _ hl]

theorem children_nodes (t : Trie) : nodes (child t false) + nodes (child t true) ≤ nodes t := by
  cases t <;> simp [child, nodes]

theorem insert_nodes (t : Trie) (bs : List Bool) :
    nodes (insert t bs) ≤ nodes t + bs.length + 1 := by
  induction bs generalizing t with
  | nil => simp [insert, nodes]
  | cons b bs ih =>
      have hc := children_nodes t
      cases b
      · have hi := ih (child t false)
        simp only [insert, Bool.false_eq_true, ite_false, nodes, List.length_cons]
        omega
      · have hi := ih (child t true)
        simp only [insert, ite_true, nodes, List.length_cons]
        omega

/-- The work includes the current-node test and the binary child read. -/
def lookupWithCost : Trie → List Bool → Bool × ℕ
  | t, [] => (contains t [], 1)
  | t, b :: bs =>
      let r := lookupWithCost (child t b) bs
      (r.1, r.2 + 2)

theorem lookup_output (t : Trie) (bs : List Bool) : (lookupWithCost t bs).1 = contains t bs := by
  induction bs generalizing t with
  | nil => rfl
  | cons b bs ih => simpa [lookupWithCost, contains] using ih (child t b)

theorem lookup_work (t : Trie) (bs : List Bool) : (lookupWithCost t bs).2 = 2 * bs.length + 1 := by
  induction bs generalizing t with
  | nil => rfl
  | cons b bs ih => simp [lookupWithCost, ih]; omega

/-- Each insertion shares untouched branches and constructs only the selected path. -/
def insertWithCost (t : Trie) : List Bool → Trie × ℕ
  | [] => (.leaf, 1)
  | b :: bs =>
      if b then
        let r := insertWithCost (child t true) bs
        (.branch (child t false) r.1, r.2 + 4)
      else
        let r := insertWithCost (child t false) bs
        (.branch r.1 (child t true), r.2 + 4)

theorem insert_output (t : Trie) (bs : List Bool) : (insertWithCost t bs).1 = insert t bs := by
  induction bs generalizing t with
  | nil => rfl
  | cons b bs ih => cases b <;> simp [insertWithCost, insert, ih]

theorem insert_work (t : Trie) (bs : List Bool) : (insertWithCost t bs).2 = 4 * bs.length + 1 := by
  induction bs generalizing t with
  | nil => rfl
  | cons b bs ih => cases b <;> simp [insertWithCost, ih] <;> omega

def rankBits (w : ℕ) (r : Fin (2 ^ w)) : List Bool := encodeBits w r.val

theorem rankBits_length (w : ℕ) (r : Fin (2 ^ w)) : (rankBits w r).length = w :=
  encodeBits_length _ _

theorem rankBits_injective (w : ℕ) : Function.Injective (rankBits w) := by
  intro a b h
  have hv := congrArg PESS.CountingDigits.value h
  apply Fin.ext
  simpa only [rankBits, encodeBits_value _ _ a.isLt, encodeBits_value _ _ b.isLt] using hv

def ofRanks (w : ℕ) : List (Fin (2 ^ w)) → Trie
  | [] => .empty
  | r :: rs => insert (ofRanks w rs) (rankBits w r)

theorem contains_ofRanks (w : ℕ) (rs : List (Fin (2 ^ w))) (r : Fin (2 ^ w)) :
    contains (ofRanks w rs) (rankBits w r) = decide (r ∈ rs) := by
  induction rs with
  | nil => simp [ofRanks, contains_empty]
  | cons x xs ih =>
      rw [ofRanks, contains_insert _ _ _ (by simp [rankBits_length]), ih]
      simp [rankBits_injective w |>.eq_iff, eq_comm]

theorem ofRanks_nodes (w : ℕ) (rs : List (Fin (2 ^ w))) :
    nodes (ofRanks w rs) ≤ rs.length * (w + 1) := by
  induction rs with
  | nil => simp [ofRanks, nodes]
  | cons r rs ih =>
      have h := insert_nodes (ofRanks w rs) (rankBits w r)
      rw [rankBits_length] at h
      simp only [ofRanks, List.length_cons]
      nlinarith

/-- Literal freshness test: a numerical range test plus one sparse-trie query. -/
def freshRank (w b : ℕ) (t : Trie) (r : Fin (2 ^ w)) : Bool :=
  decide (r.val < b) && !contains t (rankBits w r)

theorem freshRank_exact (w b : ℕ) (rs : List (Fin (2 ^ w))) (r : Fin (2 ^ w)) :
    freshRank w b (ofRanks w rs) r = decide (r.val < b ∧ r ∉ rs) := by
  simp [freshRank, contains_ofRanks]

end PESS.DenseAlgorithmTrie
