import Analysis.FiniteAbelianCollisionEvaluator

/-! Exact equality with the target on original list indices. Every test
sees a separately reduced group coordinate. The verified native lowering
implements the final flag using arithmetic gates and no table lookup. -/
namespace PESS.FiniteAbelianCollision

open scoped BigOperators
open RawProgram RawWordLowering NumericSafeTrace FiniteAbelianCoefficients
noncomputable section
open Classical
set_option maxHeartbeats 85000
set_option maxRecDepth 3500

variable {k m : ℕ} (q : Fin k → ℕ) [∀ j, NeZero (q j)]
variable (d : Fin m → ℕ) (a : ∀ i, Fin (d i) → Group q) (target : Group q)

def matchCoordinate (j : Fin k) {n : ℕ} (reg : Fin m → Fin n) (acc : Fin n) : Build n Fin :=
  let v := coordinate q d a j reg
  let t := Build.emit (Op.const (target j).val : Op v.out)
  let eq := equalWord (Fin.castLE t.code.le v.result) t.result
  let previous := Fin.castLE eq.code.le (Fin.castLE t.code.le (Fin.castLE v.code.le acc))
  v.append (t.append (eq.append (Build.emit (.multiply previous eq.result))))

theorem match_coordinate_value (j : Fin k) {n : ℕ} (reg : Fin m → Fin n) (acc : Fin n)
    (v : Fin n → ℤ) (x : ∀ i, Fin (d i)) (data : ∀ i, v (reg i) = (x i).val) :
    let run := matchCoordinate q d a target j reg acc
    run.code.eval v run.result = if FiniteAbelianExcess.value d a x j=target j then v acc else 0 := by
  simp only [matchCoordinate,Build.append,Program.eval_append,Build.emit_value,Op.eval,
    Program.eval_prefix,equal_word_value,coordinate_value q d a j reg v x data,Int.ofNat_inj]
  have vals : (FiniteAbelianExcess.value d a x j).val = (target j).val ↔
      FiniteAbelianExcess.value d a x j = target j :=
    ⟨fun h => ZMod.val_injective (q j) h, congrArg ZMod.val⟩
  simp only [vals]
  split <;> simp

theorem match_coordinate_safe (j : Fin k) {n : ℕ} (reg : Fin m → Fin n) (acc : Fin n)
    (v : Fin n → ℤ) (x : ∀ i, Fin (d i)) (data : ∀ i, v (reg i) = (x i).val) :
    SafeTrace (width q d) (matchCoordinate q d a target j reg acc).code v := by
  simp only [matchCoordinate,Build.append,NumericSafeTrace.safe_append]
  refine ⟨coordinate_safe q d a j reg v x data,by trivial,?_,by trivial⟩
  apply equal_word_safe
  · rw [Program.eval_prefix,coordinate_value q d a j reg v x data]
    exact residue_fits q d j (FiniteAbelianExcess.value d a x j)
  · simp only [Build.emit_value,Op.eval]
    exact residue_fits q d j (target j)

def matchCoordinates : List (Fin k) → {n : ℕ} → (Fin m → Fin n) → Fin n → Build n Fin
  | [],_,_,acc => .pure acc
  | j::js,_,reg,acc =>
    let step := matchCoordinate q d a target j reg acc
    step.append (matchCoordinates js (fun i => Fin.castLE step.code.le (reg i)) step.result)

theorem match_coordinates_value (js : List (Fin k)) {n : ℕ} (reg : Fin m → Fin n) (acc : Fin n)
    (v : Fin n → ℤ) (x : ∀ i, Fin (d i)) (data : ∀ i, v (reg i) = (x i).val) :
    let run := matchCoordinates q d a target js reg acc
    run.code.eval v run.result =
      if ∀ j∈js, FiniteAbelianExcess.value d a x j=target j then v acc else 0 := by
  induction js generalizing n with
  | nil => simp [matchCoordinates,Build.pure,Program.eval]
  | cons j js ih =>
    let step := matchCoordinate q d a target j reg acc
    have tail := ih (fun i => Fin.castLE step.code.le (reg i)) step.result (step.code.eval v)
      (fun i => (Program.eval_prefix ..).trans (data i))
    dsimp only at tail
    simp only [matchCoordinates,Build.append,Program.eval_append]
    rw [tail,match_coordinate_value q d a target j reg acc v x data]
    have both : (∀ i∈j::js, FiniteAbelianExcess.value d a x i=target i) ↔
        (FiniteAbelianExcess.value d a x j=target j ∧
          ∀ i∈js, FiniteAbelianExcess.value d a x i=target i) := by simp
    simp only [both]
    by_cases first : FiniteAbelianExcess.value d a x j=target j
    <;> by_cases rest : ∀ i∈js, FiniteAbelianExcess.value d a x i=target i
    <;> simp [first,rest]

theorem match_coordinates_safe (js : List (Fin k)) {n : ℕ} (reg : Fin m → Fin n) (acc : Fin n)
    (v : Fin n → ℤ) (x : ∀ i, Fin (d i)) (data : ∀ i, v (reg i) = (x i).val) :
    SafeTrace (width q d) (matchCoordinates q d a target js reg acc).code v := by
  induction js generalizing n with
  | nil => trivial
  | cons j js ih =>
    let step := matchCoordinate q d a target j reg acc
    simp only [matchCoordinates,Build.append,NumericSafeTrace.safe_append]
    exact ⟨match_coordinate_safe q d a target j reg acc v x data,
      ih _ _ _ (fun i => (Program.eval_prefix ..).trans (data i))⟩

def coordinateInput (x : ∀ i, Fin (d i)) : Fin m → ℤ := fun i => (x i).val

def predicate : Build m Fin :=
  let sub := matchCoordinates q d a target (List.finRange k) Fin.castSucc (Fin.last m)
  ⟨sub.out,.step (.const 1) sub.code,sub.result⟩

theorem predicate_value (x : ∀ i, Fin (d i)) :
    let p := predicate q d a target
    p.code.eval (coordinateInput d x) p.result =
      if FiniteAbelianExcess.value d a x=target then (1:ℤ) else 0 := by
  let v := extend (coordinateInput d x) 1
  let sub := matchCoordinates q d a target (List.finRange k) Fin.castSucc (Fin.last m)
  have data (i : Fin m) : v i.castSucc = (x i).val := by
    simp [v,coordinateInput]
  have matched := match_coordinates_value q d a target (List.finRange k) Fin.castSucc (Fin.last m) v x data
  have eq : (∀ j ∈ List.finRange k, FiniteAbelianExcess.value d a x j=target j) ↔
      FiniteAbelianExcess.value d a x=target := by simp [funext_iff]
  change sub.code.eval v sub.result = _
  calc
    _ = if ∀ j ∈ List.finRange k, FiniteAbelianExcess.value d a x j=target j then v (Fin.last m) else 0 := matched
    _ = _ := by simp only [eq,v,extend_last]

theorem predicate_safe (x : ∀ i, Fin (d i)) :
    SafeTrace (width q d) (predicate q d a target).code (coordinateInput d x) := by
  let v := extend (coordinateInput d x) 1
  have data (i : Fin m) : v i.castSucc = (x i).val := by
    simp [v,coordinateInput]
  exact ⟨by trivial,match_coordinates_safe q d a target (List.finRange k) Fin.castSucc (Fin.last m) v x data⟩

omit [∀ j, NeZero (q j)] in
theorem match_coordinate_steps (j : Fin k) {n : ℕ} (reg : Fin m → Fin n) (acc : Fin n) :
    (matchCoordinate q d a target j reg acc).code.steps = 9*(List.ofFn d).sum+10 := by
  simp only [matchCoordinate,Build.append,Program.steps_append,coordinate_steps,Build.emit,Program.single,
    Program.steps,equalWord]

omit [∀ j, NeZero (q j)] in
theorem predicate_steps :
    (predicate q d a target).code.steps = 1+k*(9*(List.ofFn d).sum+10) := by
  have work (js : List (Fin k)) {n : ℕ} (reg : Fin m → Fin n) (acc : Fin n) :
      (matchCoordinates q d a target js reg acc).code.steps = js.length*(9*(List.ofFn d).sum+10) := by
    induction js generalizing n with
    | nil => simp [matchCoordinates,Build.pure,Program.steps]
    | cons j js ih =>
      simp only [matchCoordinates,Build.append,Program.steps_append,match_coordinate_steps,ih,List.length_cons]
      rw [Nat.add_mul]
      omega
  simp only [predicate,Program.steps,work,List.length_finRange]
  omega


private instance : NeZero (width q d) := ⟨by unfold width; omega⟩

def outputs : Fin 1 → Fin (predicate q d a target).out × Fin (width q d) :=
  fun _ => ((predicate q d a target).result, ⟨0,NeZero.pos _⟩)

/-- The literal native Boolean computation and cleanup, with one result bit. -/
noncomputable def predicateCircuit :=
  RawWordNative.native (predicate q d a target).code (outputs q d a target)

theorem native_predicate_bit (x : ∀ i, Fin (d i)) :
    let p := predicate q d a target
    let low := RawWordNative.lowered (width q d) p.code
    (low.code.eval (fun i => SignedWord.encode (width q d) (coordinateInput d x i))
      (low.registers p.result)).getLsbD 0 = decide (FiniteAbelianExcess.value d a x=target) := by
  dsimp only
  rw [RawWordNative.source_output _ _ (predicate_safe q d a target x),predicate_value,
    encode_parity (NeZero.pos _)]
  split <;> simp_all

omit [∀ j, NeZero (q j)] in
theorem predicate_gate_bound :
    (predicateCircuit q d a target).eventCost.card ≤
      12*(m*width q d+1+559*(width q d+1)^2*(predicate q d a target).code.steps)+2 := by
  simpa only [predicateCircuit,Nat.mul_one] using
    RawWordNative.native_event_bound (predicate q d a target).code (outputs q d a target)

end
end PESS.FiniteAbelianCollision
