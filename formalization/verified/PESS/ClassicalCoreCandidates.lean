module

public import PESS.ClassicalRecovery
public import PESS.IntegerCoreSchedule

@[expose] public section

/-! Executed family-key evaluation and the finite core tag scan. -/

namespace PESS.ClassicalCoreCandidates

open scoped BigOperators
open CarryCore CoreFamilyUniform ClassicalCoordinates ClassicalRecovery

variable {m : ℕ}

def key (d a : Fin m → ℕ) (p : Plan d) (tag : Tag p) : Input p tag → Run ℤ := by
  cases p with
  | full => exact fun x => weighted (fun j => (a j : ℤ)) x.val
  | split i b =>
      cases tag with
      | internal => exact fun x => weighted (fun j => (a j : ℤ)) x.val
      | carry j =>
          exact fun x =>
            let low := weighted (fun j => (a j : ℤ)) x.1.val
            let s := selector (fun j => (a j : ℤ)) d i j b.s
            ⟨low.value + if x.2 then s.value else 0,
              low.trace ++ s.trace ++ [.read, .compare, .add, .write]⟩

theorem key_value (d a : Fin m → ℕ) (p : Plan d) (tag : Tag p) (x : Input p tag) :
    (key d a p tag x).value = CoreFamilyUniform.key d a p tag x := by
  cases p with
  | full => exact weighted_value _ _
  | split i b =>
      cases tag with
      | internal => exact weighted_value _ _
      | carry j =>
          simp only [key, weighted_value, selector_value]
          rfl

theorem key_cost (d a : Fin m → ℕ) (p : Plan d) (tag : Tag p) (x : Input p tag) :
    (key d a p tag x).cost ≤ 32 * (m + 1) := by
  cases p with
  | full => change (weighted _ _).cost ≤ _; rw [weighted_cost]; omega
  | split i b =>
      cases tag with
      | internal => change (weighted _ _).cost ≤ _; rw [weighted_cost]; omega
      | carry j =>
          have hl := weighted_cost (fun j => (a j : ℤ)) x.1.val
          have hs := selector_cost (fun j => (a j : ℤ)) d i j b.s
          simp only [key, Run.cost, List.length_append, List.length_cons, List.length_nil] at *
          omega

def tagTest (d : Fin m → ℕ) (i : Fin m) (b : CorePartition.Scale d i) : CoreFamilyConstruction.Tag m → Run Bool
  | .internal => ⟨decide (2 ≤ b.k), [.read, .compare, .write]⟩
  | .carry j => ⟨decide (i < j), [.read, .read, .compare, .write]⟩

theorem tagTest_value (d : Fin m → ℕ) (i : Fin m) (b : CorePartition.Scale d i) (tag : CoreFamilyConstruction.Tag m) :
    (tagTest d i b tag).value = decide (CoreFamilyConstruction.tagValid d i b tag) := by cases tag <;> rfl

theorem tagTest_cost (d : Fin m → ℕ) (i : Fin m) (b : CorePartition.Scale d i) (tag : CoreFamilyConstruction.Tag m) :
    (tagTest d i b tag).cost ≤ 4 := by cases tag <;> norm_num [tagTest, Run.cost]

def filterTags (d : Fin m → ℕ) (i : Fin m) (b : CorePartition.Scale d i) :
    List (CoreFamilyConstruction.Tag m) → Run (List (CoreFamilyConstruction.Tag m))
  | [] => ⟨[], []⟩
  | tag :: rest =>
      let test := tagTest d i b tag
      let tail := filterTags d i b rest
      ⟨if test.value then tag :: tail.value else tail.value,
        test.trace ++ tail.trace ++ [.compare, .write]⟩

theorem filterTags_value (d : Fin m → ℕ) (i : Fin m) (b : CorePartition.Scale d i) (xs : List (CoreFamilyConstruction.Tag m)) :
    (filterTags d i b xs).value = xs.filter (fun tag => decide (CoreFamilyConstruction.tagValid d i b tag)) := by
  induction xs with
  | nil => rfl
  | cons x xs ih => simp only [filterTags, tagTest_value, ih, List.filter_cons]

theorem filterTags_cost (d : Fin m → ℕ) (i : Fin m) (b : CorePartition.Scale d i) (xs : List (CoreFamilyConstruction.Tag m)) :
    (filterTags d i b xs).cost ≤ 6 * xs.length := by
  induction xs with
  | nil => simp [filterTags, Run.cost]
  | cons x xs ih =>
      have ht := tagTest_cost d i b x
      simp only [filterTags, Run.cost, List.length_append, List.length_cons, List.length_nil] at *
      omega

def tags (p : Plan (m := m) d) : Run (List (Tag p)) := by
  cases p with
  | full => exact ⟨[()], [.write]⟩
  | split i b =>
      let xs : List (CoreFamilyConstruction.Tag m) := CoreFamilyConstruction.Tag.internal :: List.ofFn CoreFamilyConstruction.Tag.carry
      let r := filterTags d i b xs
      exact ⟨r.value, List.replicate (m + 1) .write ++ r.trace⟩

theorem tags_value {d : Fin m → ℕ} (p : Plan d) : (tags p).value = IntegerCoreSchedule.tagList p := by
  cases p with
  | full => rfl
  | split i b => exact filterTags_value d i b _

theorem tags_cost {d : Fin m → ℕ} (p : Plan d) : (tags p).cost ≤ 7 * (m + 1) := by
  cases p with
  | full => simp [tags, Run.cost]; omega
  | split i b =>
      have hf := filterTags_cost d i b (CoreFamilyConstruction.Tag.internal :: List.ofFn CoreFamilyConstruction.Tag.carry)
      simp only [Run.cost, List.length_cons, List.length_ofFn] at hf
      simp only [tags, Run.cost, List.length_append, List.length_replicate]
      omega

end PESS.ClassicalCoreCandidates
