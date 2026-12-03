import Historical.IntegerRunResourcesSchedule

/-! Sizes of the materialized classical tables, their counters, and the raw
and decoded tapes. Head rows are counted in addition to every suffix row.
Mask records count their payload bits as well as their handles. -/
namespace PESS.IntegerPhaseMemory
open IntegerRunResources IntegerHeadlineBudget IntegerHeadlineThreshold IntegerDenseRun
open CorrectionAccess CorrectionRank PivotAccess CountingAutomaton CountingEncoding CountingDigits
open CountingResource ResidueFamily PaperBirthday IntegerHeadlineBatches
open scoped BigOperators

/-- The head, all suffix rows, and one saved reference for each suffix row. -/
def dpWords {p : ℕ} [NeZero p] (ds : List (List (Place p))) :=
  let tab := (rows ds).1
  tab.1.size + (tab.2.map fun r => r.size).sum + tab.2.length

theorem dp_layout {p : ℕ} [NeZero p] (ds : List (List (Place p))) :
    dpWords ds = (bitLength ds+1)*(2*p)+bitLength ds ∧
    ∀ row∈(rows ds).1.1 :: (rows ds).1.2, ∀ i : Fin (2*p), row[i].size ≤ bitLength ds+1 := by
  have entries := compiled_entries (terminal (p:=p)) (boxSteps ds)
  have num := compile_rows (terminal (p:=p)) (boxSteps ds)
  simp only [boxSteps_length] at entries num
  constructor
  · simp only [dpWords,rows,CountingCost.compile_output,Vector.size,entries,num]
  · intro row hr i
    simp only [rows,CountingCost.compile_output] at hr
    have h := all_rows_bounded (terminal (p:=p)) (boxSteps ds) row hr i
    rw [boxSteps_length] at h
    exact counter_size h

private theorem size_mul (x y : ℕ) : (x*y).size ≤ x.size+y.size := by
  apply Nat.size_le.mpr
  rw [pow_add]
  calc
    x*y ≤ 2^x.size*y := Nat.mul_le_mul_right _ (Nat.lt_size_self x).le
    _ < _ := Nat.mul_lt_mul_of_pos_left (Nat.lt_size_self y) (by positivity)

theorem address_bits {ws os : List ℕ} (C : Parameters ws os) (j : Fin C.addressSize) :
    j.val.size ≤ 2*C.w.size+C.T.size+C.d+os.length+18 := by
  apply (Nat.size_le_size j.isLt.le).trans
  have h₁ := size_mul 4000 C.w
  have h₂ := size_mul 8 C.w
  have h₃ := size_mul (2^C.d) (2^os.length)
  have h₄ := size_mul (8*C.w) (2^C.d*2^os.length)
  have h₅ := size_mul C.labels C.corrections
  have h₆ := size_mul (C.labels*C.corrections) C.T
  change ((4000*C.w)*(8*C.w*(2^C.d*2^os.length))*C.T).size ≤ _
  change ((4000*C.w)*(8*C.w*(2^C.d*2^os.length))).size ≤ _ at h₅
  change ((4000*C.w)*(8*C.w*(2^C.d*2^os.length))*C.T).size ≤ _ at h₆
  simp only [Parameters.labels,Parameters.corrections,PivotAccess.correctionCap,
    Nat.size_pow,show (4000:ℕ).size=12 by decide,show (8:ℕ).size=4 by decide] at h₁ h₂ h₃ h₄ h₅ h₆
  omega

theorem dp_both (n : ℕ) (ws os : List ℕ) (p : ℕ) [NeZero (modulus [] p)] [NeZero (modulus ws p)]
    (within : ws.length ≤ 2*budgetBits n) (prime : p ≤ 2*ws.length.choose (IntegerHeadlineBudget.radius ws.length)) :
    dpWords (digits [] ws p)+dpWords (digits ws os p) ≤
      (4*(ws.length+1)+ws.length+4*(2*ws.length+os.length+1)*(ws.length+1)+
       (2*ws.length+os.length))*2^budgetBits n := by
  rw [(dp_layout _).1,(dp_layout _).1,(digit_lengths [] ws p).1,(digit_lengths ws os p).1]
  simp only [List.length_nil,Nat.mul_zero,zero_add]
  let h := ws.length
  let l := 2*h+os.length
  let S := 2^budgetBits n
  have hp : p ≤ 2*S := prime.trans (Nat.mul_le_mul_left _ (integer_headline_parameters n ws 0 within).2.1)
  have hs : 1≤S := Nat.one_le_pow _ _ (by decide)
  have h₁ := Nat.mul_le_mul_left (2*(h+1)) hp
  have h₂ := Nat.mul_le_mul_left (2*(l+1)*(h+1)) hp
  have h₃ := Nat.mul_le_mul_left h hs
  have h₄ := Nat.mul_le_mul_left l hs
  change (h+1)*(2*(1*p))+h+((l+1)*(2*((h+1)*p))+l) ≤ (4*(h+1)+h+4*(l+1)*(h+1)+l)*S
  nlinarith only [h₁,h₂,h₃,h₄]

/-- The slots of the actual table object retain both trie structures, mask
arrays, list and index cells, and two extra words for each label and pointer. -/
def retainedTable {p m : ℕ} (h : ℕ) (t : Tables p m) :=
  (t.rows.toList.map fun row => storedWords h row.2+2).sum

theorem retainedTable_bound (n : ℕ) (ws os : List ℕ) (p r w : ℕ) (hp : 0<p)
    [NeZero (modulus [] p)] [NeZero (modulus ws p)] {t : ℕ} (tape : Fin t → Fin p)
    (within : ws.length ≤ 2*budgetBits n) :
    let h := ws.length
    let M := 8*w*2^810*(h+1)^2
    retainedTable h (IntegerRunResources.build ws os p r (IntegerHeadlineBudget.radius h) w tape) ≤
       (t*((ws.sum.size+r.size+h+5)*M+2*h+8)+2*t)*2^budgetBits n := by
  dsimp only
  let h := ws.length
  let S := 2^budgetBits n
  let M := 8*w*2^810*(h+1)^2
  have B := setup_stored n ws p r w hp tape within
  have hs : 1≤S := Nat.one_le_pow _ _ (by decide)
  have sc := Nat.mul_le_mul_left (2*t) hs
  simp only [retainedTable,IntegerRunResources.build,Array.toList_ofFn,List.map_ofFn,List.sum_ofFn,
    Function.comp_apply,Finset.sum_add_distrib,Finset.sum_const,Finset.card_univ,Fintype.card_fin,
    smul_eq_mul]
  change (∑ i, storedWords h (prepareRow ws r (masksAt ws p (pivotCap h (IntegerHeadlineBudget.radius h) w) (tape i))).1)+t*2 ≤ _
  change (∑ i, storedWords h (prepareRow ws r (masksAt ws p (pivotCap h (IntegerHeadlineBudget.radius h) w) (tape i))).1) ≤
    t*((ws.sum.size+r.size+h+5)*M+2*h+8)*S at B
  change _ ≤ (t*((ws.sum.size+r.size+h+5)*M+2*h+8)+2*t)*S
  nlinarith only [B,sc]

private theorem list_small {A : Type} (xs : List A) (f : A→ℕ) (b : ℕ)
    (ok : ∀ x∈xs,f x≤b) : (xs.map f).sum ≤ xs.length*b := by
  induction xs with
  | nil => simp
  | cons x xs ih =>
    have hx := ok x (by simp)
    have tail := ih (fun y hy => ok y (by simp [hy]))
    rw [List.length_cons,Nat.add_one_mul]
    exact (Nat.add_le_add hx tail).trans_eq (Nat.add_comm ..)

/-- Payload and handles of every retained candidate across the two actual
decoded tapes, before ordinary comparison sorting. -/
theorem retained_mask_words {ws os : List ℕ} (C : Parameters ws os) (k : ℕ) (e : C.flatPlan.History k) :
    let xs := decodedTapes (C.flatPlan.decode e.1.1 e.1.2) e.2
    (xs.map (fun x => x.length+2)).sum ≤ (2*k)*(ws.length+os.length+2) := by
  dsimp only
  let xs := decodedTapes (C.flatPlan.decode e.1.1 e.1.2) e.2
  have len := retained_le_draws (C.flatPlan.decode e.1.1 e.1.2) e.2
  have equal (x : Mask) (hx : x∈xs) : x.length+2 ≤ ws.length+os.length+2 := by
    obtain ⟨a,_,hit⟩ := List.mem_filterMap.mp hx
    obtain ⟨y,hy,rfl⟩ := Option.map_eq_some_iff.mp hit
    obtain ⟨L,R⟩ := C.decode_sound _ _ _ hy
    simp [ResidueFamily.merge,L,R]
  exact (list_small xs _ _ equal).trans (Nat.mul_le_mul_right _ len)

/-- Input and temporary candidate pairs, composite marks, flags, final scan
addresses and prime output. Marks and outputs can all coexist in this bound. -/
def sieveWords (h : ℕ) :=
  3*(PrimeHashSieve.candidates h).length +
    (PrimeHashCost.markWithCost h (PrimeHashSieve.candidates h)).1.length+
    3*(2^h+1)+(PrimeHashCost.sieveWithCost h).1.length

theorem sieve_work_space (h : ℕ) : sieveWords h ≤ 2*(PrimeHashCost.sieveWithCost h).2 := by
  let c := PrimeHashSieve.candidates h
  let ms := PrimeHashCost.markWithCost h c
  let f := (PrimeHashCost.clearWithCost ms.1 (Vector.ofFn fun n : Fin (2^h+1) => decide (2≤n.val))).1
  let sc := PrimeHashCost.scanWithCost f (List.finRange (2^h+1))
  have marks : ms.1.length ≤ c.length := by
    dsimp [ms]; rw [PrimeHashCost.mark_output,List.length_map]; apply List.length_filter_le
  have out : sc.1.length ≤ 2^h+1 := by
    dsimp [sc]; rw [PrimeHashCost.scan_output,List.length_map]
    exact (List.length_filter_le ..).trans_eq List.length_finRange
  change 3*c.length+ms.1.length+3*(2^h+1)+sc.1.length ≤
    2*(3*c.length+ms.2+(PrimeHashCost.clearWithCost ms.1 _).2+sc.2+3*(2^h+1))
  omega

end PESS.IntegerPhaseMemory
