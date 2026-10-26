module

public import PESS.BooleanCleanup
public import Std.Sat.AIG.Lemmas
import all Std.Sat.AIG.Basic
import all QuantumAlg.Components.QubitPrimitive.Operator

@[expose] public section

/-!+# Native execution of standard-library Boolean graphs

The standard-library bitblasters produce topologically ordered And-Inverter
Graphs. This file translates their literal graph nodes to native reversible
gates. It allocates three fresh bits per graph node, including the two signed
input values of an AND node, so repeated or inverted graph edges need no
unproved distinct-control assumption.
-/

namespace PESS.AIGNative

open Std.Sat QuantumAlg PESS.BooleanCompiler PESS.BooleanCleanup

theorem classicalRun_outside {n k w : ℕ} (p : Program n k) (hw : n + k ≤ w)
    (x : State w) (i : Fin w) (hi : i.val < n ∨ n + k ≤ i.val) :
    read i (classicalRun p hw x) = read i x := by
  induction p generalizing w with
  | nil n => rfl
  | @cons n k op rest ih =>
      rw [classicalRun, ih (by omega) _ i (by omega), read_write]
      rw [ite_eq_right (by intro he; have := congrArg Fin.val he; simp only [fresh] at this; omega)]

theorem compile_outside {n k w : ℕ} (p : Program n k) (hw : n + k ≤ w)
    (x : State w) (i : Fin w) (hi : i.val < n ∨ n + k ≤ i.val) :
    read i (stepList (compile p hw) x) = read i x := by
  induction p generalizing w with
  | nil n => rfl
  | @cons n k op rest ih =>
      rw [compile, stepList_append, ih (by omega) _ i (by omega), emit_read]
      rw [ite_eq_right (by intro he; have := congrArg Fin.val he; simp only [fresh] at this; omega)]

def signedCopy {n : ℕ} (i : Fin n) (invert : Bool) : Op n :=
  if invert then .negate i else .conjunction i i

theorem signedCopy_value {n w : ℕ} (i : Fin n) (invert : Bool) (hn : n < w) (x : State w) :
    evaluate (signedCopy i invert) hn x = (read (old hn i) x ^^ invert) := by
  cases invert <;> simp [signedCopy, evaluate]

theorem evaluate_and {n w : ℕ} (a b : Fin n) (hn : n < w) (x : State w) :
    evaluate (.conjunction a b) hn x = (read (old hn a) x && read (old hn b) x) := rfl

def inputWire {n w : ℕ} (hw : n ≤ w) (i : Fin n) : Fin w := ⟨i.val, lt_of_lt_of_le i.isLt hw⟩
def nodeWire {n w : ℕ} (hw : n + 3 * size ≤ w) (j : Fin size) : Fin w :=
  ⟨n + 3 * j.val + 2, by have := j.isLt; omega⟩

def previous {n j : ℕ} (gate : ℕ) (hgate : gate < j) (extra : ℕ) : Fin (n + 3 * j + extra) :=
  ⟨n + 3 * gate + 2, by omega⟩

def nodeProgram {n : ℕ} (aig : AIG (Fin n)) (j : Fin aig.decls.size) :
    Program (n + 3 * j.val) 3 :=
  match h : aig.decls[j.val] with
  | .false => .cons (.constant false) (.cons (.constant false) (.cons (.constant false) (.nil _)))
  | .atom a => .cons (.constant false) (.cons (.constant false)
      (.cons (.conjunction ⟨a.val, by omega⟩ ⟨a.val, by omega⟩) (.nil _)))
  | .gate l r =>
      have hlr := aig.hdag j.isLt h
      .cons (signedCopy (previous l.gate hlr.1 0) l.invert)
        (.cons (signedCopy (previous r.gate hlr.2 1) r.invert)
          (.cons (.conjunction ⟨n + 3 * j.val, by omega⟩ ⟨n + 3 * j.val + 1, by omega⟩) (.nil _)))

def value {n : ℕ} (aig : AIG (Fin n)) (assignment : Fin n → Bool) (j : Fin aig.decls.size) : Bool :=
  AIG.denote assignment ⟨aig, ⟨j.val, false, j.isLt⟩⟩

theorem value_false {n : ℕ} (aig : AIG (Fin n)) (assignment : Fin n → Bool)
    (j : Fin aig.decls.size) (h : aig.decls[j.val] = .false) : value aig assignment j = false :=
  AIG.denote_idx_false h

theorem value_atom {n : ℕ} (aig : AIG (Fin n)) (assignment : Fin n → Bool)
    (j : Fin aig.decls.size) (a : Fin n) (h : aig.decls[j.val] = .atom a) :
    value aig assignment j = assignment a := by
  simpa only [value, Bool.xor_false] using (AIG.denote_idx_atom (assign := assignment) (invert := false) h)

theorem value_gate {n : ℕ} (aig : AIG (Fin n)) (assignment : Fin n → Bool)
    (j : Fin aig.decls.size) (l r : AIG.Fanin) (h : aig.decls[j.val] = .gate l r) :
    value aig assignment j =
      ((value aig assignment ⟨l.gate, (aig.hdag j.isLt h).1.trans j.isLt⟩ ^^ l.invert) &&
       (value aig assignment ⟨r.gate, (aig.hdag j.isLt h).2.trans j.isLt⟩ ^^ r.invert)) := by
  have hh := AIG.denote_idx_gate (assign := assignment) (invert := false) h
  simpa only [value, AIG.denote, Bool.xor_false] using hh

theorem nodeProgram_correct {n w : ℕ} (aig : AIG (Fin n)) (j : Fin aig.decls.size)
    (hw : n + 3 * aig.decls.size ≤ w) (assignment : Fin n → Bool) (x : State w)
    (hin : ∀i : Fin n, read (inputWire (by omega) i) x = assignment i)
    (hprev : ∀i : Fin aig.decls.size, i.val < j.val → read (nodeWire hw i) x = value aig assignment i) :
    read (nodeWire hw j) (classicalRun (nodeProgram aig j) (by have := j.isLt; omega) x) =
      value aig assignment j := by
  unfold nodeProgram
  split
  · rename_i hd
    rw [value_false aig assignment j hd]
    simp [classicalRun, read_write, nodeWire, fresh, evaluate]
  · rename_i a hd
    rw [value_atom aig assignment j a hd]
    have ha : a.val ≠ n + 3 * j.val := by have := a.isLt; omega
    have hb : a.val ≠ n + 3 * j.val + 1 := by have := a.isLt; omega
    simpa [classicalRun, read_write, nodeWire, fresh, evaluate,
      old, Fin.ext_iff, ha, hb, inputWire] using hin a
  · rename_i l r hd
    have hlr := aig.hdag j.isLt hd
    have hl : l.gate < aig.decls.size := hlr.1.trans j.isLt
    have hr : r.gate < aig.decls.size := hlr.2.trans j.isLt
    rw [value_gate aig assignment j l r hd]
    have hvl := hprev ⟨l.gate, hl⟩ hlr.1
    have hvr := hprev ⟨r.gate, hr⟩ hlr.2
    have hne : 3 * r.gate + 2 ≠ 3 * j.val := by omega
    simp only [classicalRun, read_write, evaluate_and, signedCopy_value, nodeWire, fresh,
      old, previous, Fin.ext_iff]
    simp only [Nat.add_assoc, Nat.add_left_cancel_iff,
      Nat.succ_ne_self, Nat.ne_add_one, ite_false, ite_true]
    simpa only [nodeWire, Nat.add_assoc, hne, ite_false] using
      congrArg₂ (fun a b => (a ^^ l.invert) && (b ^^ r.invert)) hvl hvr

noncomputable def prefixCode {n w : ℕ} (aig : AIG (Fin n)) (hw : n + 3 * aig.decls.size ≤ w) :
    (k : ℕ) → k ≤ aig.decls.size → List (Gate w)
  | 0, _ => []
  | k + 1, hk => prefixCode aig hw k (by omega) ++ compile (nodeProgram aig ⟨k, by omega⟩) (by omega)

noncomputable def computeCode {n w : ℕ} (aig : AIG (Fin n)) (hw : n + 3 * aig.decls.size ≤ w) :=
  prefixCode aig hw aig.decls.size (by rfl)

theorem prefixCode_length {n w : ℕ} (aig : AIG (Fin n)) (hw : n + 3 * aig.decls.size ≤ w)
    (k : ℕ) (hk : k ≤ aig.decls.size) : (prefixCode aig hw k hk).length ≤ 6 * k := by
  induction k with
  | zero => simp [prefixCode]
  | succ k ih =>
      rw [prefixCode, List.length_append]
      have hnode := compile_length (nodeProgram aig ⟨k, by omega⟩) (by omega : n + 3 * k + 3 ≤ w)
      have hprev := ih (by omega)
      omega

theorem prefixCode_outside {n w : ℕ} (aig : AIG (Fin n)) (hw : n + 3 * aig.decls.size ≤ w)
    (k : ℕ) (hk : k ≤ aig.decls.size) (x : State w) (i : Fin w)
    (hi : i.val < n ∨ n + 3 * k ≤ i.val) :
    read i (stepList (prefixCode aig hw k hk) x) = read i x := by
  induction k with
  | zero => rfl
  | succ k ih =>
      rw [prefixCode, stepList_append, compile_outside _ _ _ i (by
        change i.val < n + 3 * k ∨ n + 3 * k + 3 ≤ i.val
        omega)]
      exact ih (by omega) (by omega)

theorem prefixCode_correct {n w : ℕ} (aig : AIG (Fin n)) (hw : n + 3 * aig.decls.size ≤ w)
    (k : ℕ) (hk : k ≤ aig.decls.size) (assignment : Fin n → Bool) (x : State w)
    (hin : ∀i : Fin n, read (inputWire (by omega) i) x = assignment i)
    (hclean : CleanFrom n (3 * aig.decls.size) x)
    (i : Fin aig.decls.size) (hi : i.val < k) :
    read (nodeWire hw i) (stepList (prefixCode aig hw k hk) x) = value aig assignment i := by
  induction k generalizing i with
  | zero => omega
  | succ k ih =>
      have hk' : k < aig.decls.size := by omega
      rw [prefixCode, stepList_append]
      by_cases hik : i.val < k
      · rw [compile_outside _ _ _ (nodeWire hw i) (Or.inl (by simp only [nodeWire]; omega))]
        exact ih (by omega) hin i hik
      · have he : i = (⟨k, hk'⟩ : Fin aig.decls.size) := Fin.ext (by change i.val = k; omega)
        subst i
        have hwork : CleanFrom (n + 3 * k) 3 (stepList (prefixCode aig hw k (by omega)) x) := by
          intro t htl htu
          rw [prefixCode_outside aig hw k (by omega) x t (Or.inr htl)]
          exact hclean t (by omega) (by omega)
        rw [compile_correct _ _ _ hwork]
        apply nodeProgram_correct aig ⟨k, hk'⟩ hw assignment
        · intro t
          rw [prefixCode_outside aig hw k (by omega) x _ (Or.inl (by exact t.isLt))]
          exact hin t
        · intro j hj
          exact ih (by omega) hin j hj

theorem computeCode_correct {n w : ℕ} (aig : AIG (Fin n)) (hw : n + 3 * aig.decls.size ≤ w)
    (assignment : Fin n → Bool) (x : State w)
    (hin : ∀i : Fin n, read (inputWire (by omega) i) x = assignment i)
    (hclean : CleanFrom n (3 * aig.decls.size) x) (i : Fin aig.decls.size) :
    read (nodeWire hw i) (stepList (computeCode aig hw) x) = value aig assignment i :=
  prefixCode_correct aig hw _ (by rfl) assignment x hin hclean i i.isLt

theorem computeCode_length {n w : ℕ} (aig : AIG (Fin n)) (hw : n + 3 * aig.decls.size ≤ w) :
    (computeCode aig hw).length ≤ 6 * aig.decls.size := prefixCode_length aig hw _ _

theorem prefixCode_disjoint {n w : ℕ} (aig : AIG (Fin n)) (hw : n + 3 * aig.decls.size ≤ w)
    (k : ℕ) (hk : k ≤ aig.decls.size) (j : Fin w) (hj : n + 3 * aig.decls.size ≤ j.val) :
    ∀g ∈ prefixCode aig hw k hk, GateDisjoint j g := by
  induction k with
  | zero => simp [prefixCode]
  | succ k ih =>
      intro g hg
      rw [prefixCode, List.mem_append] at hg
      rcases hg with hg | hg
      · exact ih (by omega) g hg
      · apply compile_disjoint _ _ j _ g hg
        change n + 3 * k + 3 ≤ j.val
        omega

/-- Copy any selected uncomplemented graph nodes and then undo the complete
literal graph evaluation. The complete original input/work prefix is restored. -/
noncomputable def cleanupCode {n w : ℕ} (aig : AIG (Fin n)) (hw : n + 3 * aig.decls.size ≤ w)
    (outputs : List (Output w (n + 3 * aig.decls.size))) :=
  computeCode aig hw ++ copyCode outputs ++ (computeCode aig hw).reverse

theorem cleanupCode_action {n w : ℕ} (aig : AIG (Fin n)) (hw : n + 3 * aig.decls.size ≤ w)
    (outputs : List (Output w (n + 3 * aig.decls.size))) (x : State w) :
    stepList (cleanupCode aig hw outputs) x =
      copyConstants outputs (fun i => read i (stepList (computeCode aig hw) x)) x := by
  rw [cleanupCode, stepList_append, stepList_append, copy_exec]
  have hdis : ∀o ∈ outputs, ∀g ∈ (computeCode aig hw).reverse, GateDisjoint o.target g := by
    intro o ho g hg
    exact prefixCode_disjoint aig hw _ (by rfl) o.target o.target_ge g (List.mem_reverse.mp hg)
  rw [list_copy_comm _ _ hdis, stepList_reverse]

theorem cleanupCode_restores {n w : ℕ} (aig : AIG (Fin n)) (hw : n + 3 * aig.decls.size ≤ w)
    (outputs : List (Output w (n + 3 * aig.decls.size))) (x : State w) (i : Fin w)
    (hi : i.val < n + 3 * aig.decls.size) :
    read i (stepList (cleanupCode aig hw outputs) x) = read i x := by
  rw [cleanupCode_action]
  exact copyConstants_prefix outputs _ x i hi

theorem cleanupCode_length {n w : ℕ} (aig : AIG (Fin n)) (hw : n + 3 * aig.decls.size ≤ w)
    (outputs : List (Output w (n + 3 * aig.decls.size))) :
    (cleanupCode aig hw outputs).length ≤ 12 * aig.decls.size + outputs.length := by
  have h := computeCode_length aig hw
  simp only [cleanupCode, List.length_append, List.length_reverse, copyCode, List.length_map]
  omega

def refOutput {n r : ℕ} (aig : AIG (Fin n)) (refs : Fin r → AIG.Ref aig) (j : Fin r) :
    Output (n + 3 * aig.decls.size + r) (n + 3 * aig.decls.size) where
  source := nodeWire (n := n) (size := aig.decls.size) (by omega) ⟨(refs j).gate, (refs j).hgate⟩
  target := ⟨n + 3 * aig.decls.size + j.val, by have := j.isLt; omega⟩
  source_lt := by have := (refs j).hgate; simp only [nodeWire]; omega
  target_ge := by simp

def refOutputs {n r : ℕ} (aig : AIG (Fin n)) (refs : Fin r → AIG.Ref aig) :=
  List.ofFn (refOutput aig refs)

theorem refOutputs_nodup {n r : ℕ} (aig : AIG (Fin n)) (refs : Fin r → AIG.Ref aig) :
    ((refOutputs aig refs).map Output.target).Nodup := by
  rw [refOutputs, List.map_ofFn]
  apply (List.pairwise_ofFn).mpr
  intro i j hij he
  have hh := congrArg Fin.val he
  simp only [Function.comp_apply, refOutput] at hh
  exact (ne_of_lt hij) (Fin.ext (by omega))

theorem refOutputs_mem {n r : ℕ} (aig : AIG (Fin n)) (refs : Fin r → AIG.Ref aig) (j : Fin r) :
    refOutput aig refs j ∈ refOutputs aig refs := List.mem_ofFn.mpr ⟨j, rfl⟩

theorem refOutput_read {n r : ℕ} (aig : AIG (Fin n)) (refs : Fin r → AIG.Ref aig)
    (assignment : Fin n → Bool) (x : State (n + 3 * aig.decls.size + r))
    (hin : ∀i : Fin n, read (inputWire (by omega) i) x = assignment i)
    (hclean : CleanFrom n (3 * aig.decls.size) x) (j : Fin r) :
    read (refOutput aig refs j).target
      (stepList (cleanupCode aig (by omega) (refOutputs aig refs)) x) =
      (read (refOutput aig refs j).target x ^^
        value aig assignment ⟨(refs j).gate, (refs j).hgate⟩) := by
  rw [cleanupCode_action, copyConstants_target _ (refOutputs_nodup aig refs) _ _ _ (refOutputs_mem aig refs j)]
  rw [show (refOutput aig refs j).source = nodeWire (n := n) (size := aig.decls.size)
      (by omega) ⟨(refs j).gate, (refs j).hgate⟩ from rfl,
    computeCode_correct aig (by omega) assignment x hin hclean]

def xCode {w : ℕ} (targets : List (Fin w)) : List (Gate w) := targets.map (fun t => .x (wire t))

theorem xCode_read {w : ℕ} (targets : List (Fin w)) (hd : targets.Nodup) (x : State w) (i : Fin w) :
    read i (stepList (xCode targets) x) = if i ∈ targets then !(read i x) else read i x := by
  induction targets generalizing x with
  | nil => simp [xCode, stepList]
  | cons t ts ih =>
      have htail := (List.nodup_cons.mp hd).2
      have hnot := (List.nodup_cons.mp hd).1
      change read i (stepList (xCode ts) (WireAddress.flipBit (wire t) x)) = _
      rw [ih htail, read_flipBit]
      by_cases hit : i = t
      · subst i; simp [hnot]
      · simp [hit]

theorem refOutput_target_injective {n r : ℕ} (aig : AIG (Fin n)) (refs : Fin r → AIG.Ref aig) :
    Function.Injective (fun j => (refOutput aig refs j).target) := by
  intro i j he
  apply Fin.ext
  have hh := congrArg Fin.val he
  simpa only [refOutput, Nat.add_left_cancel_iff] using hh

def signTargets {n r : ℕ} (aig : AIG (Fin n)) (refs : Fin r → AIG.Ref aig) :
    List (Fin (n + 3 * aig.decls.size + r)) :=
  ((List.ofFn (fun i : Fin r => i)).filter (fun i => (refs i).invert)).map
    (fun i => (refOutput aig refs i).target)

theorem signTargets_nodup {n r : ℕ} (aig : AIG (Fin n)) (refs : Fin r → AIG.Ref aig) :
    (signTargets aig refs).Nodup := by
  apply List.Nodup.map (refOutput_target_injective aig refs)
  apply List.Nodup.filter
  exact List.pairwise_ofFn.mpr (fun _ _ h => ne_of_lt h)

theorem signTargets_mem {n r : ℕ} (aig : AIG (Fin n)) (refs : Fin r → AIG.Ref aig) (j : Fin r) :
    (refOutput aig refs j).target ∈ signTargets aig refs ↔ (refs j).invert = true := by
  rw [signTargets, List.mem_map_of_injective (refOutput_target_injective aig refs)]
  simp

theorem signTargets_length {n r : ℕ} (aig : AIG (Fin n)) (refs : Fin r → AIG.Ref aig) :
    (signTargets aig refs).length ≤ r := by
  simpa only [signTargets, List.length_map, List.length_ofFn] using
    List.length_filter_le (fun i : Fin r => (refs i).invert) (List.ofFn (fun i : Fin r => i))

noncomputable def code {n r : ℕ} (aig : AIG (Fin n)) (refs : Fin r → AIG.Ref aig) :=
  cleanupCode aig (by omega) (refOutputs aig refs) ++ xCode (signTargets aig refs)

theorem code_output {n r : ℕ} (aig : AIG (Fin n)) (refs : Fin r → AIG.Ref aig)
    (assignment : Fin n → Bool) (x : State (n + 3 * aig.decls.size + r))
    (hin : ∀i : Fin n, read (inputWire (by omega) i) x = assignment i)
    (hclean : CleanFrom n (3 * aig.decls.size) x) (j : Fin r) :
    read (refOutput aig refs j).target (stepList (code aig refs) x) =
      (read (refOutput aig refs j).target x ^^ AIG.denote assignment ⟨aig, refs j⟩) := by
  rw [code, stepList_append, xCode_read _ (signTargets_nodup aig refs)]
  simp only [signTargets_mem]
  rw [refOutput_read aig refs assignment x hin hclean]
  have hv : AIG.denote assignment ⟨aig, refs j⟩ =
      (value aig assignment ⟨(refs j).gate, (refs j).hgate⟩ ^^ (refs j).invert) := by
    simp only [value, AIG.denote, Bool.xor_false]
  rw [hv]
  cases (refs j).invert <;> simp

theorem code_restores {n r : ℕ} (aig : AIG (Fin n)) (refs : Fin r → AIG.Ref aig)
    (x : State (n + 3 * aig.decls.size + r)) (i : Fin (n + 3 * aig.decls.size + r))
    (hi : i.val < n + 3 * aig.decls.size) :
    read i (stepList (code aig refs) x) = read i x := by
  have hnot : i ∉ signTargets aig refs := by
    intro hm
    rcases List.mem_map.mp hm with ⟨j, _, hj⟩
    have hh := congrArg Fin.val hj
    simp only [refOutput] at hh
    omega
  rw [code, stepList_append, xCode_read _ (signTargets_nodup aig refs), ite_eq_right hnot,
    cleanupCode_restores aig (by omega) _ x i hi]

theorem code_length {n r : ℕ} (aig : AIG (Fin n)) (refs : Fin r → AIG.Ref aig) :
    (code aig refs).length ≤ 12 * aig.decls.size + 2 * r := by
  have h := cleanupCode_length aig (by omega) (refOutputs aig refs)
  have hs := signTargets_length aig refs
  have hout : (refOutputs aig refs).length = r := List.length_ofFn
  rw [hout] at h
  simp only [code, List.length_append, xCode, List.length_map]
  omega

noncomputable def circuit {n r : ℕ} (aig : AIG (Fin n)) (refs : Fin r → AIG.Ref aig) :=
  nativeProgram (code aig refs)

theorem circuit_event_bound {n r : ℕ} (aig : AIG (Fin n)) (refs : Fin r → AIG.Ref aig) :
    (circuit aig refs).eventCost.card ≤ 12 * aig.decls.size + 2 * r := by
  rw [circuit, nativeProgram_events]
  exact code_length aig refs

/-- The actual native circuit has the specified reversible graph-evaluation
action. On zero work bits, the output relation is `code_output`, and every
input and work bit is restored by `code_restores`. -/
theorem circuit_action {n r : ℕ} (aig : AIG (Fin n)) (refs : Fin r → AIG.Ref aig)
    (x : State (n + 3 * aig.decls.size + r)) :
    (circuit aig refs).applyNormalized OracleModel.emptyInterpretation
      (NormalizedVector.ket ((QubitLayout.canonical _).basisEquiv.symm x)) =
      NormalizedVector.ket ((QubitLayout.canonical _).basisEquiv.symm (stepList (code aig refs) x)) :=
  nativeProgram_action _ x

/-- Complete native graph evaluation, with explicit work cleanup and exact
output bits. The bound concerns this same circuit's actual native event ledger. -/
theorem circuit_refines {n r : ℕ} (aig : AIG (Fin n)) (refs : Fin r → AIG.Ref aig)
    (assignment : Fin n → Bool) (x : State (n + 3 * aig.decls.size + r))
    (hin : ∀i : Fin n, read (inputWire (by omega) i) x = assignment i)
    (hclean : CleanFrom n (3 * aig.decls.size) x) :
    (circuit aig refs).eventCost.card ≤ 12 * aig.decls.size + 2 * r ∧
    ∃y : State (n + 3 * aig.decls.size + r),
      (circuit aig refs).applyNormalized OracleModel.emptyInterpretation
        (NormalizedVector.ket ((QubitLayout.canonical _).basisEquiv.symm x)) =
        NormalizedVector.ket ((QubitLayout.canonical _).basisEquiv.symm y) ∧
      (∀i : Fin (n + 3 * aig.decls.size + r), i.val < n + 3 * aig.decls.size → read i y = read i x) ∧
      (∀j : Fin r, read (refOutput aig refs j).target y =
        (read (refOutput aig refs j).target x ^^ AIG.denote assignment ⟨aig, refs j⟩)) := by
  refine ⟨circuit_event_bound aig refs, stepList (code aig refs) x, circuit_action aig refs x, ?_, ?_⟩
  · exact fun i hi => code_restores aig refs x i hi
  · exact fun j => code_output aig refs assignment x hin hclean j

end PESS.AIGNative
