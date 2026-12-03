module

public import PESS.ClassicalKernelTransport
public import PESS.ClassicalFamilyRecovery

@[expose] public section

/-!
# Captured kernel recovery code and original-coordinate output

Each of the four actual constructor branches has a concrete counted
recovery routine.  The selected closure is captured with the structural
descriptor.  Invoking it and reading the stored inverse permutation
produces exactly `IntegerAlgorithm.recoverKernel`.
-/

namespace PESS.ClassicalKernelRecovery

open ClassicalCoordinates ClassicalRecovery ClassicalDescriptionTransport ClassicalFamilyRecovery
open CarryCore KernelStructure KernelDomain KernelLifting KernelConstruction
open StabilityReductions StabilityFourier StabilityProfile

set_option maxHeartbeats 2400000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

variable {m : ℕ}

def typedPair {d : Fin m → ℕ} (r : Run ((Fin m → ℕ) × (Fin m → ℕ)))
    (xy : DigitBox d × DigitBox d) (he : r.value = (xy.1.val, xy.2.val)) : Run (DigitBox d × DigitBox d) :=
  ⟨(⟨r.value.1, by rw [congrArg Prod.fst he]; exact xy.1.property⟩,
    ⟨r.value.2, by rw [congrArg Prod.snd he]; exact xy.2.property⟩), r.trace⟩

theorem typedPair_value {d : Fin m → ℕ} (r : Run ((Fin m → ℕ) × (Fin m → ℕ)))
    (xy : DigitBox d × DigitBox d) (he : r.value = (xy.1.val, xy.2.val)) :
    (typedPair r xy he).value = xy := by
  apply Prod.ext
  · exact Subtype.ext (congrArg Prod.fst he)
  · exact Subtype.ext (congrArg Prod.snd he)

/-- A stored recovery closure.  The concrete constructors below provide it;
the caller never supplies an arbitrary efficient map. -/
structure Code {d a : Fin m → ℕ} (k : Data d a) where
  run : Input d k.shape → Input d k.shape → Run (DigitBox d × DigitBox d)
  value_eq : ∀x y, (run x y).value = k.recover x y
  cost_le : ∀x y, (run x y).cost ≤ 60 * m + 10

def fullCode (d a : Fin m → ℕ) : Code (fullData d a) where
  run x y :=
    let left := digitCopy x
    let right := digitCopy y
    ⟨(left.value, right.value), left.trace ++ right.trace ++ [.write]⟩
  value_eq x y := rfl
  cost_le x y := by
    have hx := digitCopy_cost x
    have hy := digitCopy_cost y
    simp only [Run.cost, List.length_append, List.length_cons, List.length_nil] at *
    omega

def noWrapCode (d a : Fin m → ℕ) (i : Fin m) (t : ℕ)
    (hd : ∀j, 1 ≤ d j) (htd : t ≤ d i) : Code (noWrapData d a i t hd htd) where
  run x y :=
    let left := digitCopy (includeLow d i t hd htd x)
    let right := digitCopy (includeLow d i t hd htd y)
    ⟨(left.value, right.value), left.trace ++ right.trace ++ [.write]⟩
  value_eq x y := rfl
  cost_le x y := by
    have hx := digitCopy_cost (includeLow d i t hd htd x)
    have hy := digitCopy_cost (includeLow d i t hd htd y)
    simp only [Run.cost, List.length_append, List.length_cons, List.length_nil] at *
    omega

def prefixCode (d a : Fin m → ℕ) (i : Fin m)
    (hd : ∀j, 2 ≤ d j) (ha : 0 < a i)
    (hspan : prefixSpan d a i < (d i : ℤ) * (a i : ℤ)) : Code (prefixData d a i hd ha hspan) where
  run x y :=
    let result := kernelPrefix (fun j => (a j : ℤ)) i x.val y.val
    let out := (prefixData d a i hd ha hspan).recover x y
    typedPair result out (by
      simp only [result, out, prefixData, kernelPrefix, weighted_value, append_value,
        liftPrefixPair, appendPrefix, quotientDigit])
  value_eq x y := by
    apply Prod.ext <;> apply Subtype.ext <;>
      simp only [typedPair, kernelPrefix, weighted_value, append_value, prefixData,
        liftPrefixPair, appendPrefix, quotientDigit]
  cost_le x y := by
    have h := kernelPrefix_cost (fun j => (a j : ℤ)) i x.val y.val
    change (kernelPrefix (fun j => (a j : ℤ)) i x.val y.val).cost ≤ _
    omega

def carryCode (d a : Fin m → ℕ) (i j : Fin m) (t : ℕ)
    (hd : ∀k, 2 ≤ d k) (hij : i < j) (htd : t ≤ d i)
    (hc : 0 < selectorWeight (fun k => (a k : ℤ)) d i j t)
    (hspan : truncatedSpan d a i t < 2 * selectorWeight (fun k => (a k : ℤ)) d i j t) :
    Code (carryData d a i j t hd hij htd hc hspan) where
  run x y :=
    let result := kernelCarry (fun k => (a k : ℤ)) d i j t x y
    let out := (carryData d a i j t hd hij htd hc hspan).recover x y
    typedPair result out (kernelCarry_correct (fun k => (a k : ℤ)) d i j t hd hij htd x y)
  value_eq x y := by
    exact typedPair_value _ _ (kernelCarry_correct (fun k => (a k : ℤ)) d i j t hd hij htd x y)
  cost_le x y := by
    have h := kernelCarry_cost (fun k => (a k : ℤ)) d i j t x y
    change (kernelCarry (fun k => (a k : ℤ)) d i j t x y).cost ≤ _
    omega

/-- This constructor follows the actual visible branch tests and stores the
corresponding literal recovery closure, including its captured indices. -/
def constructionCode (d a : Fin m → ℕ) (hd : ∀i, 2 ≤ d i) (ha : ∀i, 0 < a i)
    (hpess : boxSpan d a + 1 < boxPopulation d) : Code (KernelConstruction.construct d a hd ha hpess).val := by
  cases m with
  | zero =>
    have hn : ¬boxSpan d a + 1 < boxPopulation d := by simp [boxSpan, boxPopulation]
    exact False.elim (hn hpess)
  | succ n =>
    unfold KernelConstruction.construct
    dsimp only [Nat.casesAuxOn, id]
    split_ifs
    all_goals dsimp only
    all_goals run_tac
      let target ← Lean.Elab.Tactic.getMainTarget
      let data := target.getAppArgs.back!
      let codeName ← match data.getAppFn.constName! with
        | ``KernelConstruction.fullData => pure ``fullCode
        | ``KernelConstruction.prefixData => pure ``prefixCode
        | ``KernelConstruction.noWrapData => pure ``noWrapCode
        | ``KernelConstruction.carryData => pure ``carryCode
        | name => throwError "unexpected constructor branch {name}"
      Lean.Elab.Tactic.closeMainGoal `constructionCode
        (Lean.mkAppN (Lean.mkConst codeName) data.getAppArgs)

def storedCode (d a : Fin m → ℕ) (hd : ∀i, 2 ≤ d i) (ha : ∀i, 0 < a i)
    (hpess : boxSpan d a + 1 < boxPopulation d) : Code (kernel d a hd ha hpess).val :=
  constructionCode (orderedD d a) (orderedA d a)
    (fun j => hd (StabilityOrdering.ordering d a j))
    (fun j => ha (StabilityOrdering.ordering d a j))
    (by simpa only [StabilityOrdering.span_permutation, StabilityOrdering.population_permutation] using hpess)

def recoverKernelRun (d a : Fin m → ℕ) (hd : ∀i, 2 ≤ d i) (ha : ∀i, 0 < a i)
    (hpess : boxSpan d a + 1 < boxPopulation d)
    (perm : ClassicalOrdering.PermutationTable m)
    (hp : perm.equiv = StabilityOrdering.ordering d a)
    (xy : Input (orderedD d a) (kernel d a hd ha hpess).val.shape ×
      Input (orderedD d a) (kernel d a hd ha hpess).val.shape) : Run (DigitBox d × DigitBox d) :=
  let result := (storedCode d a hd ha hpess).run xy.1 xy.2
  let left := reorder perm.equiv result.value.1.val
  let right := reorder perm.equiv result.value.2.val
  let coords : Run ((Fin m → ℕ) × (Fin m → ℕ)) :=
    ⟨(left.value, right.value), result.trace ++ left.trace ++ right.trace ++ [.write]⟩
  typedPair coords (IntegerAlgorithm.recoverKernel d a hd ha hpess xy) (by
    simp only [coords, left, right, reorder, collect, result, Code.value_eq, hp,
      IntegerAlgorithm.recoverKernel, undoOrder]
    rfl)

theorem recoverKernelRun_value (d a : Fin m → ℕ) (hd : ∀i, 2 ≤ d i) (ha : ∀i, 0 < a i)
    (hpess : boxSpan d a + 1 < boxPopulation d)
    (perm : ClassicalOrdering.PermutationTable m)
    (hp : perm.equiv = StabilityOrdering.ordering d a)
    (xy : Input (orderedD d a) (kernel d a hd ha hpess).val.shape ×
      Input (orderedD d a) (kernel d a hd ha hpess).val.shape) :
    (recoverKernelRun d a hd ha hpess perm hp xy).value = IntegerAlgorithm.recoverKernel d a hd ha hpess xy := by
  unfold recoverKernelRun
  exact typedPair_value _ _ _

theorem recoverKernelRun_cost (d a : Fin m → ℕ) (hd : ∀i, 2 ≤ d i) (ha : ∀i, 0 < a i)
    (hpess : boxSpan d a + 1 < boxPopulation d)
    (perm : ClassicalOrdering.PermutationTable m)
    (hp : perm.equiv = StabilityOrdering.ordering d a)
    (xy : Input (orderedD d a) (kernel d a hd ha hpess).val.shape ×
      Input (orderedD d a) (kernel d a hd ha hpess).val.shape) :
    (recoverKernelRun d a hd ha hpess perm hp xy).cost ≤ 66 * m + 11 := by
  have h := (storedCode d a hd ha hpess).cost_le xy.1 xy.2
  have hl := reorder_cost perm.equiv ((storedCode d a hd ha hpess).run xy.1 xy.2).value.1.val
  have hr := reorder_cost perm.equiv ((storedCode d a hd ha hpess).run xy.1 xy.2).value.2.val
  simp only [recoverKernelRun, typedPair, Run.cost, List.length_append, List.length_cons, List.length_nil] at *
  omega

end PESS.ClassicalKernelRecovery
