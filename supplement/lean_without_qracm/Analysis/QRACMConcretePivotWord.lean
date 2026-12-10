import Analysis.QRACMConcreteTableWork
import PESS.BinWordPredicateResources
import PESS.TableWordQuantumResources

/-! A captured exact-key pivot row for both the ordinary exact target and the
lifted modular recovery. The query performs a binary search and one payload
read; only the retained representatives occupy storage. -/
namespace PESS.QRACMConcretePivotWord

open PivotAccess TableWordProgram
open PESS.FixedLookupWordExecution PESS.RankRecoveryWordProgram

noncomputable section

variable (row : ExactIndex)

def keys : Vector ℤ row.entries.keys.length :=
  ⟨row.entries.keys.toArray,by simp⟩

@[simp] theorem keys_get (i : Fin row.entries.keys.length) :
    (keys row)[i]=row.entries.keys[i.val] := by simp [keys]

private theorem keys_order : StrictMono (fun i : Fin row.entries.keys.length => (keys row)[i]) := by
  have pair : row.entries.keys.Pairwise (· < ·) := by
    simpa only [Int.compare_eq_lt] using (Std.TreeMap.ordered_keys (t:=row.entries))
  intro i j hij
  simpa only [keys_get] using
    (List.pairwise_iff_getElem.mp pair) i.val j.val i.isLt j.isLt hij

def packed (x : Option Mask) : ℕ := (x.map (fun v => PaddedDense.code v+1)).getD 0

def payload : Vector ℕ row.entries.keys.length :=
  let ks := keys row
  Vector.ofFn fun i => packed row.entries[ks[i]]?

def found (v : ℤ) := (FixedLookup.lookup (fun i : Fin row.entries.keys.length => (keys row)[i]) v).index

/-- This selects the exact representative from the manuscript's row map.
Both missing keys and every possible retained duplicate have the same behavior. -/
theorem lookup_value (v : ℤ) :
    ((found row v).map (fun i => (payload row)[i])).getD 0 = packed row.entries[v]? := by
  have equal (i : Fin row.entries.keys.length) : found row v=some i ↔ (keys row)[i]=v :=
    FixedLookup.lookup_correct _ (keys_order row) v i
  cases h : found row v with
  | none =>
    have missing : row.entries[v]?=none := by
      by_contra hb
      obtain ⟨x,hx⟩ := Option.ne_none_iff_exists'.mp hb
      have mem : v∈row.entries.keys := Std.TreeMap.mem_keys.mpr
        ((Std.TreeMap.getElem?_eq_some_iff.mp hx).1)
      obtain ⟨i,hi,he⟩ := List.getElem_of_mem mem
      let ii : Fin row.entries.keys.length := ⟨i,hi⟩
      have eq : (keys row)[ii] = v := by
        simpa only [keys_get,ii] using he
      have yes := (equal ii).mpr eq
      rw [h] at yes
      contradiction
    simp [missing,packed]
  | some i =>
    have eq := (equal i).mp h
    change (payload row)[i] = _
    simp only [payload,Fin.getElem_fin,Vector.getElem_ofFn]
    exact congrArg (fun k => packed row.entries[k]?) eq

def codeFromTables {m n : ℕ} (w : ℕ) (keys : Vector ℤ m) (payload : Vector ℕ m)
    (target : Fin n) : SignedKeyWordProgram.Code w n :=
  let seek := lookupCode w keys target
  let read := Program.single (.read (rankTable w payload) seek.result)
  ⟨seek.out+1,seek.code.append read,Fin.last seek.out⟩

def code {n : ℕ} (w : ℕ) (target : Fin n) : SignedKeyWordProgram.Code w n :=
  codeFromTables w (keys row) (payload row) target

/-- The arithmetic result is the zero sentinel for a miss and the original
pivot mask rank plus one for a hit. -/
theorem code_value {w n : ℕ} (target : Fin n) (values : Fin n → BitVec w) (v : ℤ)
    (wide : 1<w) (length : row.entries.keys.length+1<2^w)
    (rowsFit : ∀ i : Fin row.entries.keys.length, SignedWord.Fits w (keys row)[i])
    (targetFit : SignedWord.Fits w v) (input : values target=SignedWord.encode w v) :
    (code row w target).code.eval values (code row w target).result =
      BitVec.ofNat w (packed row.entries[v]?) := by
  let seek := lookupCode w (keys row) target
  have h := lookupCode_correct wide length (keys row) rowsFit target values v targetFit input
  change seek.code.eval values seek.result=BitVec.ofNat w (FixedLookupLoop.encodedIndex (found row v)) at h
  simp only [code,codeFromTables,Program.eval_append,Program.single,Program.eval,Op.eval,Fin.snoc_last]
  change (rankTable w (payload row)).read (seek.code.eval values seek.result)=_
  rw [h,rankTable_read (payload row) length,lookup_value]

theorem steps {w n : ℕ} (target : Fin n) :
    (code row w target).code.steps=26*(row.entries.keys.length.log2+1)+4 := by
  simp only [code,codeFromTables,Program.steps_append,lookupCode_steps,Program.single,Program.steps]

theorem records {w n : ℕ} (target : Fin n) :
    (code row w target).code.capturedRecords=row.entries.keys.length*(row.entries.keys.length.log2+2)+1 := by
  simp only [code,codeFromTables,Program.capturedRecords_append,BinWordPredicateResources.lookup_records,
    Program.single,Program.capturedRecords,Op.capturedRecords,rankTable]
  ring

/-- The captured row cannot have more records than the pivot masks
actually enumerated for that sampled label. -/
theorem pivot_row_size (ws : List ℕ) (xs : List Mask) :
    (index ws xs).entries.keys.length≤xs.length := by
  rw [← IntegerHeadlinePrimary.keys_eq ws xs]
  exact IntegerRunResources.keys_length_le ws xs


/-- Every stored key comes from a selected sum of an enumerated pivot word. -/
theorem pivot_key_range (ws : List ℕ) (xs : List Mask)
    (i : Fin (index ws xs).entries.keys.length) :
    0≤(keys (index ws xs))[i] ∧ (keys (index ws xs))[i]≤(ws.sum:ℤ) := by
  let k := (keys (index ws xs))[i]
  have hm : k∈(index ws xs).entries.keys := by
    simpa only [k,keys_get] using List.getElem_mem (l:=(index ws xs).entries.keys) (n:=i.val) (h:=i.isLt)
  rw [← IntegerHeadlinePrimary.keys_eq ws xs] at hm
  unfold IntegerHeadlinePrimary.keys at hm
  rw [IntegerHeadlinePrimary.unique_mem,SortCost.sort_output] at hm
  have pm := List.mergeSort_perm (IntegerHeadlinePrimary.collect ws xs).1
    (fun x y : ℤ => decide (x≤y))
  have raw := pm.mem_iff.mp hm
  rw [IntegerHeadlinePrimary.collect_value] at raw
  obtain ⟨x,_,he⟩ := List.mem_map.mp raw
  change (PESSProof.Integer.selectedSum ws x:ℤ)=k at he
  change 0≤k ∧ k≤(ws.sum:ℤ)
  rw [← he]
  exact ⟨by positivity,by exact_mod_cast PESSProof.Integer.selectedSum_le ws x⟩

end
end PESS.QRACMConcretePivotWord
