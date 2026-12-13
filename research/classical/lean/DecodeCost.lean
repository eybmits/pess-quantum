import Seed
import BucketTrie

/-!
Extract the 26 free digits from six weights by division and remainder.
Store the free digits and then tabulate each completed level once.
The budget charges repeated multiplication for each positional power,
integer division, remainder, vector reads and writes, modular additions
and the four modular negations.
-/
namespace PESS.ClassicalSurvival.SixSeed
open ClassicalTree.Execution.Index Finset
set_option maxHeartbeats 600000

namespace Decode

/-- Tabulating prevents a later label lookup from rerunning a digit loop. -/
def store {n p : ℕ} (f : Fin n → Fin p) : Fin n → Fin p :=
  let v := Vector.ofFn f
  fun i => v[i.val]

theorem store_eq {n p : ℕ} (f : Fin n → Fin p) : store f = f := by
  funext i
  simp [store]

/-- At position i use i multiplications, one division, one reduction
and one write. Charge n multiplications as a uniform upper bound. -/
def unpack (n p : ℕ) [NeZero p] (x : Fin (p^n)) : Counted (Fin n → Fin p) :=
  ⟨store (fun i => Fin.ofNat p (x.val / p^i.val)), n*(n+3)⟩

theorem unpack_data (n p : ℕ) [NeZero p] (x : Fin (p^n)) :
    (unpack n p x).data = finFunctionFinEquiv.symm x := by
  unfold unpack
  simp only [store_eq]
  rfl

def balanced (n p : ℕ) [NeZero p] (x : Fin n → Fin p) :
    Counted (Balanced (Fin (n+1)) (Fin p)) :=
  let last := -(∑ i, x i)
  let f := Fin.snoc (α := fun _ => Fin p) x last
  ⟨⟨store f, by
    rw [store_eq, Fin.sum_univ_castSucc]
    simp only [f,last,Fin.snoc_castSucc,Fin.snoc_last,add_neg_cancel]⟩,
    12*n+8⟩

theorem balanced_data (n p : ℕ) [NeZero p] (x : Fin n → Fin p) :
    (balanced n p x).data = (digits n p).symm x := by
  apply (digits n p).injective
  rw [Equiv.apply_symm_apply]
  funext i
  rw [digits_apply]
  simp only [balanced,store_eq,Fin.snoc_castSucc]

/-- Five equal-radix positions in one reserved weight. -/
def five (p : ℕ) [NeZero p] (a : ℕ) :=
  let z := unpack 5 p (residue (p^5) a)
  (⟨z.data,z.ticks+7⟩ : Counted (Fin 5 → Fin p))

/-- The fifth weight has two low digits in base b and three high
digits in base c. The split uses quotient and remainder by b². -/
def split (b c : ℕ) [NeZero b] [NeZero c] (a : ℕ) :=
  let z := residue (c^3*b^2) a
  let l := unpack 2 b z.modNat
  let r := unpack 3 c z.divNat
  (⟨(l.data,r.data),l.ticks+r.ticks+10⟩ : Counted ((Fin 2 → Fin b) × (Fin 3 → Fin c)))

theorem five_data (p : ℕ) [NeZero p] (a : ℕ) :
    (five p a).data = finFunctionFinEquiv.symm (residue (p^5) a) :=
  unpack_data ..

theorem split_data (b c : ℕ) [NeZero b] [NeZero c] (a : ℕ) :
    (split b c a).data = (mixed b c).symm (residue (c^3*b^2) a) := by
  simp only [split,unpack_data]
  rfl

end Decode

variable (a b c d : ℕ) [NeZero a] [NeZero b] [NeZero c] [NeZero d]

def decodeRun (x : Weights) : Counted (Labels a b c d) :=
  let u := Decode.five a x.1.1
  let v := Decode.five a x.1.2.1
  let w := Decode.five a x.1.2.2
  let y := Decode.five b x.2.1
  let z := Decode.split b c x.2.2.1
  let r := Decode.balanced 15 a (Fin.append u.data (Fin.append v.data w.data))
  let s := Decode.balanced 7 b (Fin.append y.data z.data.1)
  let t := Decode.balanced 3 c z.data.2
  let l := Decode.balanced 1 d (fun _ => residue d x.2.2.2)
  ⟨(r.data,s.data,t.data,l.data),
    u.ticks+v.ticks+w.ticks+y.ticks+z.ticks+r.ticks+s.ticks+t.ticks+l.ticks+4⟩

theorem decodeRun_data (x : Weights) : (decodeRun a b c d x).data = decode a b c d x := by
  simp only [decodeRun,Decode.balanced_data,Decode.five_data,Decode.split_data]
  rfl

theorem decodeRun_ticks (x : Weights) : (decodeRun a b c d x).ticks ≤ 1000000 := by
  simp only [decodeRun,Decode.balanced,Decode.five,Decode.split,Decode.unpack]
  decide

#print axioms Decode.unpack_data
#print axioms Decode.balanced_data
#print axioms Decode.split_data
#print axioms decodeRun_data
#print axioms decodeRun_ticks

end PESS.ClassicalSurvival.SixSeed
