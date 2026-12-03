module

public import PESS.ClassicalCoreCandidates
public import PESS.ClassicalDescriptionTransport
public import PESS.CountedDictionaryCost

@[expose] public section

/-! Concrete core radix/weight arrays, mixed-radix enumeration, and optional
pair transports.  Each value is identified with the original algorithm's
descriptor or coordinate map; costs come from the executed routines. -/

namespace PESS.ClassicalCoreData

open scoped BigOperators
open ClassicalCoordinates ClassicalRecovery ClassicalDescriptionTransport
open CarryCore CoreProductEncoding CoreFamilyUniform

set_option maxHeartbeats 2400000

def pairOption {A B : Type*} (f : A → Run B) : Option (A × A) → Run (Option (B × B))
  | none => ⟨none, [.read, .compare]⟩
  | some xy =>
      let x := f xy.1
      let y := f xy.2
      ⟨some (x.value, y.value), [.read, .compare] ++ x.trace ++ y.trace ++ [.write, .write]⟩

theorem pairOption_value {A B : Type*} (f : A → Run B) (o : Option (A × A)) :
    (pairOption f o).value = o.map (fun xy => ((f xy.1).value, (f xy.2).value)) := by
  cases o <;> rfl

theorem pairOption_cost {A B : Type*} (f : A → Run B) (K : ℕ)
    (hf : ∀x, (f x).cost ≤ K) (o : Option (A × A)) :
    (pairOption f o).cost ≤ 2 * K + 4 := by
  cases o with
  | none => simp [pairOption, Run.cost]
  | some xy =>
      have hx := hf xy.1
      have hy := hf xy.2
      simp only [pairOption, Run.cost, List.length_append, List.length_cons, List.length_nil] at *
      omega

variable {m : ℕ}

def lowRadixRun (d : Fin m → ℕ) (i : Fin m) (t : ℕ) (j : Fin m) : Run ℕ :=
  ⟨if j < i then d j else if j = i then t else 1,
    [.read, .read, .compare, .compare, .read, .write]⟩

theorem lowRadixRun_value (d : Fin m → ℕ) (i : Fin m) (t : ℕ) (j : Fin m) :
    (lowRadixRun d i t j).value = lowRadix d i t j := rfl

def fields (d a : Fin m → ℕ) (hd : ∀j, 1 ≤ d j) (p : Plan d) (tag : Tag p) :
    Run ((Fin (familyDescription d a hd p tag).dimension → ℕ) ×
      (Fin (familyDescription d a hd p tag).dimension → ℤ)) := by
  cases p with
  | full =>
      let ds := collect (fun j => (⟨d j, [.read, .write]⟩ : Run ℕ))
      let as := collect (fun j => (⟨(a j : ℤ), [.read, .write]⟩ : Run ℤ))
      exact ⟨(ds.value, as.value), ds.trace ++ as.trace⟩
  | split i b =>
      cases tag with
      | internal =>
          let ds := collect (lowRadixRun d i (b.t + b.s))
          let as := collect (fun j => (⟨(a j : ℤ), [.read, .write]⟩ : Run ℤ))
          exact ⟨(ds.value, as.value), [.read, .read, .add, .write] ++ ds.trace ++ as.trace⟩
      | carry j =>
          let ds := collect (lowRadixRun d i b.s)
          let as := collect (fun j => (⟨(a j : ℤ), [.read, .write]⟩ : Run ℤ))
          let weight := selector (fun j => (a j : ℤ)) d i j b.s
          exact ⟨(Fin.snoc ds.value 2, Fin.snoc as.value weight.value),
            ds.trace ++ as.trace ++ weight.trace ++ [.write, .write]⟩

theorem fields_value (d a : Fin m → ℕ) (hd : ∀j, 1 ≤ d j) (p : Plan d) (tag : Tag p) :
    (fields d a hd p tag).value =
      ((familyDescription d a hd p tag).radix, (familyDescription d a hd p tag).weight) := by
  cases p with
  | full => rfl
  | split i b =>
      cases tag with
      | internal => rfl
      | carry j => simp only [fields, selector_value]; rfl

theorem fields_cost (d a : Fin m → ℕ) (hd : ∀j, 1 ≤ d j) (p : Plan d) (tag : Tag p) :
    (fields d a hd p tag).cost ≤ 32 * (m + 1) := by
  have hd0 := collect_cost (fun j : Fin m => (⟨d j, [.read, .write]⟩ : Run ℕ))
  have ha0 := collect_cost (fun j : Fin m => (⟨(a j : ℤ), [.read, .write]⟩ : Run ℤ))
  simp only [Run.cost, List.length_cons, List.length_nil] at hd0 ha0
  simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul] at hd0 ha0
  cases p with
  | full => simp only [fields, Run.cost, List.length_append]; omega
  | split i b =>
      have hl (t : ℕ) : (collect (lowRadixRun d i t)).cost = 6 * m := by
        rw [collect_cost]
        simp [lowRadixRun, Run.cost, Nat.mul_comm]
      cases tag with
      | internal =>
          have h := hl (b.t + b.s)
          simp only [fields, Run.cost, List.length_append, List.length_cons, List.length_nil] at *
          omega
      | carry j =>
          have h := hl b.s
          have hs := selector_cost (fun j => (a j : ℤ)) d i j b.s
          simp only [fields, Run.cost, List.length_append, List.length_cons, List.length_nil] at *
          omega

def unrankBox {k : ℕ} (d : Fin k → ℕ) (r : Fin (∏j, d j)) : Run (DigitBox d) :=
  let decoded := ClassicalCoordinates.unrank d r.val
  ⟨⟨decoded.value, by
      rw [show decoded.value = ((MixedRadix.rankEquiv d).symm r).val from unrank_correct d r]
      exact ((MixedRadix.rankEquiv d).symm r).property⟩, decoded.trace⟩

theorem unrankBox_value {k : ℕ} (d : Fin k → ℕ) (r : Fin (∏j, d j)) :
    (unrankBox d r).value = (MixedRadix.rankEquiv d).symm r := by
  apply Subtype.ext
  exact unrank_correct d r

theorem unrankBox_cost {k : ℕ} (d : Fin k → ℕ) (r : Fin (∏j, d j)) :
    (unrankBox d r).cost ≤ 10 * (k + 1) ^ 2 :=
  (coordinate_cost_polynomial d (fun _ => 0) r.val).2

def entry (d a : Fin m → ℕ) (hd : ∀j, 1 ≤ d j) (p : Plan d) (tag : Tag p)
    (r : Fin (∏j, (familyDescription d a hd p tag).radix j)) : Run (Input p tag) :=
  let decoded := unrankBox (familyDescription d a hd p tag).radix r
  let transported := familyDecode d a hd p tag decoded.value
  ⟨transported.value, decoded.trace ++ transported.trace ++ [.write]⟩

theorem entry_value (d a : Fin m → ℕ) (hd : ∀j, 1 ≤ d j) (p : Plan d) (tag : Tag p)
    (r : Fin (∏j, (familyDescription d a hd p tag).radix j)) :
    (entry d a hd p tag r).value =
      (familyDescription d a hd p tag).encode.symm
        ((MixedRadix.rankEquiv (familyDescription d a hd p tag).radix).symm r) := by
  simp only [entry, familyDecode_value, unrankBox_value]

theorem entry_cost (d a : Fin m → ℕ) (hd : ∀j, 1 ≤ d j) (p : Plan d) (tag : Tag p)
    (r : Fin (∏j, (familyDescription d a hd p tag).radix j)) :
    (entry d a hd p tag r).cost ≤ 50 * (m + 1) ^ 2 := by
  have hu := unrankBox_cost (familyDescription d a hd p tag).radix r
  have ht := familyDecode_cost d a hd p tag (unrankBox (familyDescription d a hd p tag).radix r).value
  have hdim := family_dimension d a hd p tag
  have hh : (familyDescription d a hd p tag).dimension + 1 ≤ 2 * (m + 1) := by omega
  have hs := Nat.pow_le_pow_left hh 2
  simp only [entry, Run.cost, List.length_append, List.length_cons, List.length_nil] at *
  nlinarith

def inputs (d a : Fin m → ℕ) (hd : ∀j, 1 ≤ d j) (p : Plan d) (tag : Tag p) : Run (List (Input p tag)) :=
  let all := collect (entry d a hd p tag)
  ⟨List.ofFn all.value, all.trace⟩

theorem inputs_value (d a : Fin m → ℕ) (hd : ∀j, 1 ≤ d j) (p : Plan d) (tag : Tag p) :
    (inputs d a hd p tag).value = CoreAlgorithmLaw.inputs (familyDescription d a hd p tag) := by
  simp only [inputs, collect, entry_value, CoreAlgorithmLaw.inputs]

theorem inputs_cost (d a : Fin m → ℕ) (hd : ∀j, 1 ≤ d j) (p : Plan d) (tag : Tag p) :
    (inputs d a hd p tag).cost ≤ 50 * (m + 1) ^ 2 * Fintype.card (Input p tag) := by
  have h := collect_cost_le (entry d a hd p tag) (50 * (m + 1) ^ 2) (entry_cost d a hd p tag)
  have hc : (∏j, (familyDescription d a hd p tag).radix j) = Fintype.card (Input p tag) := by
    rw [← CoreAlgorithmLaw.inputs_length (familyDescription d a hd p tag), CoreAlgorithmLaw.inputs, List.length_ofFn]
  change (collect (entry d a hd p tag)).cost ≤ _
  conv at h => rhs; rw [hc]
  nlinarith only [h]

def keyWithCost (d a : Fin m → ℕ) (p : Plan d) (tag : Tag p) (x : Input p tag) : ℤ × ℕ :=
  let r := ClassicalCoreCandidates.key d a p tag x
  (r.value, r.cost)

theorem keyWithCost_value (d a : Fin m → ℕ) (p : Plan d) (tag : Tag p) (x : Input p tag) :
    (keyWithCost d a p tag x).1 = CoreFamilyUniform.key d a p tag x := ClassicalCoreCandidates.key_value ..

def preparation (d a : Fin m → ℕ) (hd : ∀j, 1 ≤ d j) (p : Plan d) (tag : Tag p) :=
  CountedDictionaryCost.prepareWithCost (keyWithCost d a p tag) (inputs d a hd p tag).value

theorem preparation_value (d a : Fin m → ℕ) (hd : ∀j, 1 ≤ d j) (p : Plan d) (tag : Tag p) :
    (preparation d a hd p tag).1 =
      (DenseAlgorithmDictionaryCost.prepareWithCost (CoreFamilyUniform.key d a p tag)
        (CoreAlgorithmLaw.inputs (familyDescription d a hd p tag))).1 := by
  simp only [preparation, CountedDictionaryCost.prepare_output, inputs_value, keyWithCost_value]

theorem preparation_cost (d a : Fin m → ℕ) (hd : ∀j, 1 ≤ d j) (p : Plan d) (tag : Tag p) :
    (preparation d a hd p tag).2 ≤ (64 * (m + 1) + 1) *
      (DenseAlgorithmDictionaryCost.prepareWithCost (CoreFamilyUniform.key d a p tag)
        (CoreAlgorithmLaw.inputs (familyDescription d a hd p tag))).2 := by
  have h := CountedDictionaryCost.prepare_overhead (keyWithCost d a p tag) (32 * (m + 1))
    (ClassicalCoreCandidates.key_cost d a p tag) (inputs d a hd p tag).value
  simpa only [preparation, inputs_value, keyWithCost_value,
    show 2 * (32 * (m + 1)) = 64 * (m + 1) by ring] using h

end PESS.ClassicalCoreData
