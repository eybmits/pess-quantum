import KeyWidth
import Search
import Mathlib.Data.Nat.Log

/-! A common linear bit width for all modular and exact lookups on legal
inputs. The weight proof charges the sum of the actual prefix entries. -/
namespace PESS.ClassicalBridge.Matrices.Search
open ClassicalMass ClassicalMass.Transfer ClassicalTree ClassicalTree.Execution Parameters Finset
noncomputable section
set_option maxHeartbeats 600000

variable {m : ℕ}

private theorem width_spec (p : ℕ) : ∃ c : ℕ, p < 2^(c+1) ∧ c = p.log2 := by
  refine ⟨p.log2, ?_, rfl⟩
  rw [Nat.log2_eq_log_two]
  exact Nat.lt_pow_succ_log_self Nat.one_lt_two p

/-- Keep the logarithm opaque so that proofs need never compute the fixed prime. -/
def primeBits := Classical.choose (width_spec p₃)
theorem primeBits_eq : primeBits = p₃.log2 := (Classical.choose_spec (width_spec p₃)).2

def keyBits (m : ℕ) := m + 12 + (primeBits + 1)
def keyConstant := 13 + primeBits

private theorem linear_bits (m c : ℕ) : m+12+(c+1) ≤ (m+1)*(13+c) := by
  rw [add_mul,one_mul]
  have hh := Nat.mul_le_mul_left m (show 1 ≤ 13+c by omega)
  omega

theorem keyBits_le (m : ℕ) : keyBits m ≤ (m+1)*keyConstant :=
  linear_bits m primeBits

private theorem total_abs {t u : ℕ} (k : ℕ) (x : Block t u k) (i : Fin (t+u)) :
    (ClassicalTree.total k x i).natAbs ≤ 2^k := by
  induction k with
  | zero =>
    change ((Fin.append x.1 x.2 i).val - (1:ℤ)).natAbs ≤ 1
    have := (Fin.append x.1 x.2 i).isLt
    omega
  | succ k ih =>
    rw [ClassicalTree.total, pow_succ, Nat.mul_two]
    exact (Int.natAbs_add_le _ _).trans (Nat.add_le_add (ih x.1) (ih x.2))

theorem prefix_total (a : Legal (m+6) (budget m)) :
    (∑ i : Fin (left m + right m), (instanceOf a.val).a (i.castAdd 6)) ≤ budget m := by
  let e (i : Fin (left m + right m)) := (Fin.cast (lengths m) i).castAdd 6
  have he : Function.Injective e :=
    (Fin.castAdd_injective _ _).comp (Fin.cast_injective _)
  apply le_trans _ a.property.2
  apply sum_le_sum_of_injOn e he.injOn (subset_univ _)
  · intro i _
    simp only [instanceOf, labelled, treeInput, Fin.append_left, e, first]
    exact le_rfl
  · intro i _ _
    exact Nat.zero_le _

theorem weights (a : Legal (m+6) (budget m)) (k : ℕ) (x : Block (left m) (right m) k) :
    (wt (instanceOf a.val) k x).natAbs ≤ 2^k * budget m := by
  unfold wt dot
  apply (Int.natAbs_sum_le _ _).trans
  apply le_trans _ (Nat.mul_le_mul_left _ (prefix_total a))
  rw [mul_sum]
  apply sum_le_sum
  intro i _
  rw [Int.natAbs_mul, Int.natAbs_natCast, Nat.mul_comm]
  exact Nat.mul_le_mul_right _ (total_abs _ _ _)

private theorem picked {p r c : ℕ} (hp : p.Prime) (hle : p ≤ c) (hr : 0 < r)
    (hu : r ≤ 19980) (m : ℕ) : pick p hp r m ≤ bound c m := by
  by_cases hm : m = 0
  · subst m
    have hz : Nat.find (threshold_exists hp r 0) = 0 :=
      (Nat.find_eq_zero _).mpr (by simp)
    rw [pick,hz,pow_zero]
    exact (Nat.succ_le_of_lt (hp.pos.trans_le hle)).trans
      (Nat.le_mul_of_pos_right _ (pow_pos (by decide) _))
  · exact (pick_two hp hr (Nat.pos_of_ne_zero hm)).le hle hu

theorem level_bound (m k : ℕ) : modulus (settings m) k ≤ bound p₃ m := by
  obtain ⟨_,h01,h12,h23,hp,hq,hr,ht⟩ := primes
  match k with
  | 0 => exact picked hp ((h01.trans h12).trans h23).le (by decide : 0 < 18624) (by decide) m
  | 1 => exact picked hq (h12.trans h23).le (by decide : 0 < 19980) (by decide) m
  | 2 => exact picked hr h23.le (by decide : 0 < 19828) (by decide) m
  | 3 => exact picked ht le_rfl (by decide : 0 < 19315) (by decide) m
  | _+4 => exact ht.pos.trans_le (Nat.le_mul_of_pos_right _ (pow_pos (by decide) _))

private theorem bound_width (m c n : ℕ) (hp : c < 2^(n+1)) :
    bound c m < 2 ^ (m+12+(n+1)) := by
  rw [bound,Nat.mul_comm, pow_add 2 (m+12) (n+1)]
  apply lt_of_le_of_lt (Nat.mul_le_mul_right c
    (show 2^(19980*m/100000 + 1) ≤ 2^(m+12) by apply Nat.pow_le_pow_right (by decide); omega))
  exact Nat.mul_lt_mul_of_pos_left hp (Nat.pow_pos (by decide : 0 < 2))

theorem keys (a : Legal (m+6) (budget m)) : KeyBounds (instanceOf a.val) (keyBits m) := by
  constructor
  · intro k x
    have hp : (0:ℤ) < (instanceOf a.val).modulus k := by
      exact_mod_cast (Nat.zero_le _).trans_lt
        (show (instanceOf a.val).label k 0 < (instanceOf a.val).modulus k from read_lt _ k 0)
    apply lt_of_lt_of_le _ ((level_bound m k).trans (bound_width m p₃ primeBits
      (Classical.choose_spec (width_spec p₃)).1).le)
    change (x % ((instanceOf a.val).modulus k : ℤ)).natAbs < (instanceOf a.val).modulus k
    rw [← Int.ofNat_lt, Int.natAbs_of_nonneg (Int.emod_nonneg _ hp.ne')]
    exact Int.emod_lt_of_pos _ hp
  · intro x
    apply (weights a 3 x).trans_lt
    apply lt_of_le_of_lt (Nat.mul_le_mul_left _ (show budget m ≤ 2^(m+6) from Nat.sub_le _ _))
    rw [← pow_add]
    apply Nat.pow_lt_pow_right (by decide)
    unfold keyBits
    omega

set_option pp.fullNames true
#print axioms primeBits_eq
#print axioms keyBits_le
#print axioms prefix_total
#print axioms weights
#print axioms level_bound
#print axioms keys
end
end PESS.ClassicalBridge.Matrices.Search
