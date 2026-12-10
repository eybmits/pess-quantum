import Analysis.QRACMConcreteCapturedWords
import Analysis.QRACMConcretePivotRows

/-! Build the physical lookup arrays directly from the ordered union of
pivot rows. The packed reference tree only specifies the lookup. -/
namespace PESS.QRACMConcreteOrderedCapture

open PivotAccess QRACMConcretePivotWord QRACMConcretePivotRows TableWordProgram
open QRACMConcreteCapturedWords

set_option maxHeartbeats 2500000
set_option maxRecDepth 3500

noncomputable section

private theorem index_length (row : ExactIndex) : row.entries.toList.length=row.entries.keys.length := by
  rw [Std.TreeMap.length_toList,Std.TreeMap.length_keys]

private theorem captureKeys_index (row : ExactIndex) :
    ((prepare row.entries.toList).keys.cast (index_length row))=keys row := by
  apply Vector.ext
  intro i hi
  let j : Fin row.entries.toList.length := ⟨i,by rwa [index_length]⟩
  rw [Vector.getElem_cast]
  change (prepare row.entries.toList).keys[j]=(keys row)[(⟨i,hi⟩:Fin row.entries.keys.length)]
  rw [key_get,keys_get]
  have get := List.getElem_map (Prod.fst : ℤ × Mask → ℤ) (l:=row.entries.toList) (i:=i)
    (h:=by rw [Std.TreeMap.map_fst_toList_eq_keys]; exact hi)
  simpa only [Std.TreeMap.map_fst_toList_eq_keys,j] using get.symm

private theorem capturePayloads_index (row : ExactIndex) :
    ((prepare row.entries.toList).payloads.cast (index_length row))=payload row := by
  apply Vector.ext
  intro i hi
  let j : Fin row.entries.toList.length := ⟨i,by rwa [index_length]⟩
  rw [Vector.getElem_cast]
  change (prepare row.entries.toList).payloads[j]=(payload row)[(⟨i,hi⟩:Fin row.entries.keys.length)]
  rw [payload_get]
  have pick : (row.entries.toList[i]'j.isLt) ∈ row.entries.toList := List.getElem_mem (h:=j.isLt)
  have seen := Std.TreeMap.mem_toList_iff_getElem?_eq_some.mp pick
  have same : (keys row)[(⟨i,hi⟩:Fin row.entries.keys.length)]=(row.entries.toList[i]'j.isLt).1 := by
    rw [← captureKeys_index row,Fin.getElem_fin,Vector.getElem_cast]
    exact key_get row.entries.toList j
  simp only [payload,Fin.getElem_fin,Vector.getElem_ofFn]
  change packed (some (row.entries.toList[i]'j.isLt).2) = packed row.entries[(keys row)[(⟨i,hi⟩:Fin row.entries.keys.length)]]?
  change row.entries[(row.entries.toList[i]'j.isLt).1]?=some (row.entries.toList[i]'j.isLt).2 at seen
  rw [same,seen]

private theorem tables_cast {w m k n : ℕ} (same : m=k) (keys : Vector ℤ m) (payload : Vector ℕ m)
    (target : Fin n) :
    codeFromTables w (keys.cast same) (payload.cast same) target=codeFromTables w keys payload target := by
  subst k
  rfl

theorem prepare_eq {w n : ℕ} (row : ExactIndex) (xs : List (ℤ × Mask))
    (same : row.entries.toList=xs) (target : Fin n) :
    codeFromTables w (prepare xs).keys (prepare xs).payloads target=QRACMConcretePivotWord.code row w target := by
  subst xs
  unfold QRACMConcretePivotWord.code
  rw [← captureKeys_index row,← capturePayloads_index row,tables_cast]

variable {t : ℕ} (width : ℕ) (rows : Fin t → ExactIndex)

def Range : Prop := ∀ i v x, (rows i).entries[v]?=some x → 0≤v ∧ v≤(width:ℤ)

/-- Use the counted forward pass with no construction or query of an
intermediate packed search tree. -/
def codeFromEntries {w n : ℕ} (width : ℕ) (xs : List (ℤ × Mask))
    (slot query : Fin n) : SignedKeyWordProgram.Code w n :=
  let bank := prepare xs
  let packed := packCode (w:=w) width slot query
  let seek := codeFromTables w bank.keys bank.payloads (packOut (n:=n))
  ⟨seek.out,packed.append seek.code,seek.result⟩

def code {w n : ℕ} (slot query : Fin n) : SignedKeyWordProgram.Code w n :=
  codeFromEntries width (entries width rows) slot query

/-- The fast physical program agrees with the existing reference oracle
as a literal fixed-table program, including layout and every resource. -/
theorem code_eq {w n : ℕ} (range : Range width rows) (slot query : Fin n) :
    code (w:=w) width rows slot query=rowCode (w:=w) width rows slot query := by
  let packed := packCode (w:=w) width slot query
  have h := prepare_eq (w:=w) (QRACMConcretePivotRows.index width rows) (entries width rows)
    (toList_index_eq width rows range) (packOut (n:=n))
  exact congrArg (fun seek : SignedKeyWordProgram.Code w (n+6) =>
    (⟨seek.out,packed.append seek.code,seek.result⟩ : SignedKeyWordProgram.Code w n)) h

/-- Immutable array setup, from the already materialized row entries.
The bound includes packed-key construction and both array conversions. -/
def setupWork : ℕ := (prepare (entries width rows)).work+3*(entries width rows).length+2*t

theorem setup_bound (range : Range width rows) (maskBits cap : ℕ)
    (shape : ∀ (i : Fin t) (k : ℤ) (x : Mask), (rows i).entries[k]?=some x → x.length≤maskBits)
    (rowsCap : ∀ i, (rows i).entries.keys.length≤cap) :
    setupWork width rows≤(3*maskBits+10)*(t*cap)+2*t+2 := by
  have each (kv : ℤ × Mask) (mem : kv∈entries width rows) : kv.2.length≤maskBits := by
    obtain ⟨i,_,atRow⟩ := List.mem_flatMap.mp mem
    obtain ⟨⟨k,x⟩,seen,rfl⟩ := List.mem_map.mp atRow
    exact shape i k x (Std.TreeMap.mem_toList_iff_getElem?_eq_some.mp seen)
  have p := QRACMConcreteCapturedWords.work (entries width rows) maskBits each
  have card : (entries width rows).length≤t*cap := by
    rw [← toList_index_eq width rows range,index_length]
    exact cells_bound width rows cap rowsCap
  unfold setupWork
  calc
    _ ≤ (3*maskBits+7)*(entries width rows).length+2+3*(entries width rows).length+2*t := by omega
    _ = (3*maskBits+10)*(entries width rows).length+2*t+2 := by ring
    _ ≤ _ := by gcongr

end
end PESS.QRACMConcreteOrderedCapture
