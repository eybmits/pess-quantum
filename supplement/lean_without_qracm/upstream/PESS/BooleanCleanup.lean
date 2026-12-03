module

public import PESS.BooleanCompiler
import all QuantumAlg.Components.QubitPrimitive.Operator

@[expose] public section

namespace PESS.BooleanCleanup

open QuantumAlg PESS.BooleanCompiler

def GateDisjoint {w : ℕ} (j : Fin w) : Gate w → Prop
  | .x t => t ≠ wire j
  | .cnot c t _ => c ≠ wire j ∧ t ≠ wire j
  | .toffoli a b t _ _ _ => a ≠ wire j ∧ b ≠ wire j ∧ t ≠ wire j

theorem gate_flip_comm {w : ℕ} (g : Gate w) (j : Fin w) (h : GateDisjoint j g) (x : State w) :
    g.applyLabel (flip j x) = flip j (g.applyLabel x) := by
  cases g with
  | x t => exact WireAddress.flipBit_comm t (wire j) x
  | cnot c t hct =>
      change c ≠ wire j ∧ t ≠ wire j at h
      change WireAddress.cnotMap c t (WireAddress.flipBit (wire j) x) =
        WireAddress.flipBit (wire j) (WireAddress.cnotMap c t x)
      simp only [WireAddress.cnotMap, WireAddress.bit_flipBit_of_ne (Ne.symm h.1)]
      split_ifs
      · exact WireAddress.flipBit_comm t (wire j) x
      · rfl
  | toffoli a b t hab hat hbt =>
      change a ≠ wire j ∧ b ≠ wire j ∧ t ≠ wire j at h
      change WireAddress.toffoliMap a b t (WireAddress.flipBit (wire j) x) =
        WireAddress.flipBit (wire j) (WireAddress.toffoliMap a b t x)
      simp only [WireAddress.toffoliMap, WireAddress.bit_flipBit_of_ne (Ne.symm h.1),
        WireAddress.bit_flipBit_of_ne (Ne.symm h.2.1)]
      split_ifs
      · exact WireAddress.flipBit_comm t (wire j) x
      · rfl

theorem list_flip_comm {w : ℕ} (gates : List (Gate w)) (j : Fin w)
    (h : ∀g ∈ gates, GateDisjoint j g) (x : State w) :
    stepList gates (flip j x) = flip j (stepList gates x) := by
  induction gates generalizing x with
  | nil => rfl
  | cons g gs ih =>
      change stepList gs (g.applyLabel (flip j x)) = _
      rw [gate_flip_comm g j (h g (by simp))]
      exact ih (fun g hg => h g (List.mem_cons_of_mem _ hg)) _

theorem emit_disjoint {n w : ℕ} (op : Op n) (hn : n < w) (j : Fin w) (hj : n < j.val) :
    ∀g ∈ emit op hn, GateDisjoint j g := by
  have ht : wire (fresh hn) ≠ wire j := wire_ne (by
    intro he; have hh := congrArg Fin.val he; simp only [fresh] at hh; omega)
  have hc (a : Fin n) : wire (old hn a) ≠ wire j := wire_ne (by
    intro he; have hh := congrArg Fin.val he; simp only [old] at hh; omega)
  cases op with
  | constant b => cases b <;> simp [emit, GateDisjoint, ht]
  | negate a => simp [emit, GateDisjoint, ht, hc a]
  | xor a b => simp [emit, GateDisjoint, ht, hc a, hc b]
  | conjunction a b => by_cases hab : a = b <;> simp [emit, hab, GateDisjoint, ht, hc a, hc b]

/-- Every emitted instruction is physically disjoint from the output register. -/
theorem compile_disjoint {n k : ℕ} (p : Program n k) {w : ℕ} (hw : n + k ≤ w)
    (j : Fin w) (hj : n + k ≤ j.val) : ∀g ∈ compile p hw, GateDisjoint j g := by
  induction p generalizing w with
  | nil n => simp [compile]
  | @cons n k op rest ih =>
      intro g hg
      simp only [compile, List.mem_append] at hg
      rcases hg with hg | hg
      · exact emit_disjoint op (by omega) j (by omega) g hg
      · exact ih (by omega) j (by omega) g hg

/-- One selected computed bit and its separate output bit. -/
structure Output (w bound : ℕ) where
  source : Fin w
  target : Fin w
  source_lt : source.val < bound
  target_ge : bound ≤ target.val

def copyGate {w bound : ℕ} (o : Output w bound) : Gate w :=
  .cnot (wire o.source) (wire o.target) (wire_ne (by
    intro h; have hh := congrArg Fin.val h; have := o.source_lt; have := o.target_ge; omega))

def copyCode {w bound : ℕ} (outputs : List (Output w bound)) : List (Gate w) := outputs.map copyGate

/-- XOR fixed values into the designated output bits; all other bits are retained. -/
def copyConstants {w bound : ℕ} : List (Output w bound) → (Fin w → Bool) → State w → State w
  | [], _, x => x
  | o :: os, values, x => copyConstants os values (if values o.source then flip o.target x else x)

theorem copy_source_preserved {w bound : ℕ} (o : Output w bound) (x : State w)
    (i : Fin w) (hi : i.val < bound) (v : Bool) :
    read i (if v then flip o.target x else x) = read i x := by
  have hn : i ≠ o.target := by intro h; have hh := congrArg Fin.val h; have := o.target_ge; omega
  cases v <;> simp [read_flip, hn]

theorem copy_exec_values {w bound : ℕ} (outputs : List (Output w bound)) (values : Fin w → Bool)
    (x : State w) (hv : ∀i : Fin w, i.val < bound → read i x = values i) :
    stepList (copyCode outputs) x = copyConstants outputs values x := by
  induction outputs generalizing x with
  | nil => rfl
  | cons o os ih =>
      change stepList (copyCode os) (WireAddress.cnotMap (wire o.source) (wire o.target) x) = _
      have hc : WireAddress.cnotMap (wire o.source) (wire o.target) x =
          (if values o.source then flip o.target x else x) := by
        simp only [WireAddress.cnotMap, wire, WireAddress.bitIndex_littleEndianWire]
        rw [show x.val.testBit o.source.val = values o.source from hv o.source o.source_lt]
        rfl
      rw [hc]
      apply ih
      intro i hi
      rw [copy_source_preserved o x i hi]
      exact hv i hi

theorem copy_exec {w bound : ℕ} (outputs : List (Output w bound)) (x : State w) :
    stepList (copyCode outputs) x = copyConstants outputs (fun i => read i x) x :=
  copy_exec_values outputs _ x (fun _ _ => rfl)

theorem list_copy_comm {w bound : ℕ} (gates : List (Gate w)) (outputs : List (Output w bound))
    (h : ∀o ∈ outputs, ∀g ∈ gates, GateDisjoint o.target g)
    (values : Fin w → Bool) (x : State w) :
    stepList gates (copyConstants outputs values x) = copyConstants outputs values (stepList gates x) := by
  induction outputs generalizing x with
  | nil => rfl
  | cons o os ih =>
      simp only [copyConstants]
      rw [ih (fun o ho => h o (List.mem_cons_of_mem _ ho))]
      cases hv : values o.source
      · rfl
      · simp only [ite_true]
        rw [list_flip_comm gates o.target (h o (by simp))]

theorem copyConstants_prefix {w bound : ℕ} (outputs : List (Output w bound)) (values : Fin w → Bool)
    (x : State w) (i : Fin w) (hi : i.val < bound) :
    read i (copyConstants outputs values x) = read i x := by
  induction outputs generalizing x with
  | nil => rfl
  | cons o os ih =>
      rw [copyConstants, ih]
      exact copy_source_preserved o x i hi _

theorem copyConstants_away {w bound : ℕ} (outputs : List (Output w bound)) (values : Fin w → Bool)
    (x : State w) (i : Fin w) (hi : ∀o ∈ outputs, i ≠ o.target) :
    read i (copyConstants outputs values x) = read i x := by
  induction outputs generalizing x with
  | nil => rfl
  | cons o os ih =>
      rw [copyConstants, ih _ (fun o ho => hi o (List.mem_cons_of_mem _ ho))]
      cases values o.source <;> simp [read_flip, hi o (by simp)]

/-- A distinct output target receives exactly its selected computed bit. -/
theorem copyConstants_target {w bound : ℕ} (outputs : List (Output w bound))
    (hd : (outputs.map Output.target).Nodup) (values : Fin w → Bool)
    (x : State w) (o : Output w bound) (ho : o ∈ outputs) :
    read o.target (copyConstants outputs values x) = (read o.target x ^^ values o.source) := by
  induction outputs generalizing x with
  | nil => simp at ho
  | cons a os ih =>
      have hhead : a.target ∉ os.map Output.target := (List.nodup_cons.mp hd).1
      have htail : (os.map Output.target).Nodup := (List.nodup_cons.mp hd).2
      rcases List.mem_cons.mp ho with he | ho
      · subst a
        rw [copyConstants, copyConstants_away os values _ o.target (by
          intro b hb he
          apply hhead
          exact List.mem_map.mpr ⟨b, hb, he.symm⟩)]
        cases values o.source <;> simp [read_flip]
      · have hne : o.target ≠ a.target := by
          intro he
          exact hhead (List.mem_map.mpr ⟨o, ho, he⟩)
        rw [copyConstants, ih htail _ ho]
        cases values a.source <;> simp [read_flip, hne]

noncomputable def cleanCode {n k w : ℕ} (p : Program n k) (hw : n + k ≤ w)
    (outputs : List (Output w (n + k))) : List (Gate w) :=
  compile p hw ++ copyCode outputs ++ (compile p hw).reverse

/-- Bennett's cleanup, proved for the literal native word: every computed
ancilla and every original input bit is restored exactly. -/
theorem cleanCode_action {n k w : ℕ} (p : Program n k) (hw : n + k ≤ w)
    (outputs : List (Output w (n + k))) (x : State w) (hclean : CleanFrom n k x) :
    stepList (cleanCode p hw outputs) x =
      copyConstants outputs (fun i => read i (classicalRun p hw x)) x := by
  rw [cleanCode, stepList_append, stepList_append, copy_exec]
  have hdis : ∀o ∈ outputs, ∀g ∈ (compile p hw).reverse, GateDisjoint o.target g := by
    intro o ho g hg
    exact compile_disjoint p hw o.target o.target_ge g (List.mem_reverse.mp hg)
  rw [list_copy_comm (compile p hw).reverse outputs hdis, stepList_reverse,
    compile_correct p hw x hclean]

theorem cleanCode_prefix {n k w : ℕ} (p : Program n k) (hw : n + k ≤ w)
    (outputs : List (Output w (n + k))) (x : State w) (hclean : CleanFrom n k x)
    (i : Fin w) (hi : i.val < n + k) :
    read i (stepList (cleanCode p hw outputs) x) = read i x := by
  rw [cleanCode_action p hw outputs x hclean]
  exact copyConstants_prefix outputs _ x i hi

theorem cleanCode_workspace {n k w : ℕ} (p : Program n k) (hw : n + k ≤ w)
    (outputs : List (Output w (n + k))) (x : State w) (hclean : CleanFrom n k x) :
    CleanFrom n k (stepList (cleanCode p hw outputs) x) := by
  intro i hi hif
  rw [cleanCode_prefix p hw outputs x hclean i hif]
  exact hclean i hi hif

theorem cleanCode_output {n k w : ℕ} (p : Program n k) (hw : n + k ≤ w)
    (outputs : List (Output w (n + k))) (hd : (outputs.map Output.target).Nodup)
    (x : State w) (hclean : CleanFrom n k x) (o : Output w (n + k)) (ho : o ∈ outputs) :
    read o.target (stepList (cleanCode p hw outputs) x) =
      (read o.target x ^^ read o.source (classicalRun p hw x)) := by
  rw [cleanCode_action p hw outputs x hclean]
  exact copyConstants_target outputs hd _ x o ho

theorem cleanCode_length {n k w : ℕ} (p : Program n k) (hw : n + k ≤ w)
    (outputs : List (Output w (n + k))) :
    (cleanCode p hw outputs).length ≤ 4 * k + outputs.length := by
  have h := compile_length p hw
  simp only [cleanCode, List.length_append, copyCode, List.length_map, List.length_reverse]
  omega

noncomputable def cleanCircuit {n k w : ℕ} (p : Program n k) (hw : n + k ≤ w)
    (outputs : List (Output w (n + k))) := nativeProgram (cleanCode p hw outputs)

theorem cleanCircuit_event_bound {n k w : ℕ} (p : Program n k) (hw : n + k ≤ w)
    (outputs : List (Output w (n + k))) :
    (cleanCircuit p hw outputs).eventCost.card ≤ 4 * k + outputs.length := by
  rw [cleanCircuit, nativeProgram_events]
  exact cleanCode_length p hw outputs

theorem cleanCircuit_action {n k w : ℕ} (p : Program n k) (hw : n + k ≤ w)
    (outputs : List (Output w (n + k))) (x : State w) (hclean : CleanFrom n k x) :
    (cleanCircuit p hw outputs).applyNormalized OracleModel.emptyInterpretation
      (NormalizedVector.ket ((QubitLayout.canonical w).basisEquiv.symm x)) =
      NormalizedVector.ket ((QubitLayout.canonical w).basisEquiv.symm
        (copyConstants outputs (fun i => read i (classicalRun p hw x)) x)) := by
  rw [cleanCircuit, nativeProgram_action, cleanCode_action p hw outputs x hclean]

end PESS.BooleanCleanup
