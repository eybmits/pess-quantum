import Historical.DictionaryAddress
import Historical.BirthdayScan

/-! Actual size-capped access to an ordinary binary pivot class. The
counting automaton uses the empty signed block, with the whole pivot as its
binary suffix. The size test precedes the loop over ranks. -/
namespace PESS.PivotAccess

open DictionaryWords CorrectionAccess CorrectionRank DictionaryAddress
open PESSProof.Integer PESSProof.Dictionary TruncatedLabels CountingEncoding

def bitOf (v : ℕ) : Bool := v != 0

@[simp] theorem bitOf_toNat (x : Bool) : bitOf x.toNat = x := by cases x <;> rfl

def pivotKey (ws : List ℕ) (u : List Bool) : ℤ := selectedSum ws u

theorem label_iff (p : ℕ) (hp : 0<p) (j : Fin p) (v : ℤ) :
    PrimeHash.residueLabel p p hp le_rfl v = j ↔ v ≡ (j.val:ℤ) [ZMOD (p:ℤ)] := by
  have hj : PrimeHash.residueLabel p p hp le_rfl (j.val:ℤ)=j := by
    apply Fin.ext
    change (((j.val:ℤ)%(p:ℤ)).toNat) = j.val
    rw [Int.emod_eq_of_lt (by positivity) (by exact_mod_cast j.isLt)]
    simp
  conv_lhs => rhs; rw [← hj]
  exact PrimeHash.residueLabel_eq_iff .. |>.trans Iff.rfl

variable (ws : List ℕ) (p : ℕ) [NeZero (modulus [] p)]

abbrev pivotBin (j : Fin p) := bin [] ws p 0 (j.val:ℤ)

theorem pivot_size (hp : 0 < p) (j : Fin p) :
    (pivotBin ws p j).size = load (masks ws.length).toFinset
        (fun u => PrimeHash.residueLabel p p hp le_rfl (pivotKey ws u)) j := by
  rw [pivotBin,bin_size [] ws p 0 (by decide)]
  let good := (masks ws.length).toFinset.filter (fun u =>
    PrimeHash.residueLabel p p hp le_rfl (pivotKey ws u) = j)
  have he : fiber [] ws p 0 (j.val:ℤ) = ({([]:List Sign)} ×ˢ good) := by
    ext z
    rcases z with ⟨s,u⟩
    simp only [fiber,domain,List.length_nil,patterns,List.toFinset_cons,List.toFinset_nil,
      Finset.mem_filter,Finset.mem_product,
      Finset.mem_singleton,good,label_iff,cost,value,pivotKey]
    simp [and_assoc]
  rw [he, Finset.card_product,Finset.card_singleton,one_mul]
  rfl

/-- Decode only ranks of an accepted class, using one captured prepared bin. -/
def enumerate {m : ℕ} [NeZero m] (b : PreparedBin m) (cap : ℕ) : List (List Bool) :=
  if b.size ≤ cap then (List.range b.size).filterMap (fun i =>
    (decodePrepared b i).map (List.map bitOf)) else []

theorem enumeration_cap {m : ℕ} [NeZero m] (b : PreparedBin m) (cap : ℕ) :
    (enumerate b cap).length ≤ cap := by
  unfold enumerate
  split
  · next h => exact (List.length_filterMap_le ..).trans (by simpa using h)
  · simp

theorem enumerate_iff (hp : 0 < p) (j : Fin p) (cap : ℕ) (u : List Bool) :
    u ∈ enumerate (pivotBin ws p j) cap ↔
      (pivotBin ws p j).size ≤ cap ∧ u.length=ws.length ∧
      PrimeHash.residueLabel p p hp le_rfl (pivotKey ws u) = j := by
  let B := pivotBin ws p j
  by_cases hcap : B.size ≤ cap
  · simp only [enumerate,show (pivotBin ws p j).size ≤ cap from hcap, ↓reduceIte, true_and,
      List.mem_filterMap, List.mem_range]
    rw [label_iff]
    constructor
    · rintro ⟨i,hi,h⟩
      obtain ⟨⟨s,y⟩,hs,hv,hdec⟩ := total_decode [] ws p 0 (by decide) (j.val:ℤ) ⟨i,hi⟩
      have hs' : s=[] := by simpa [domain,patterns] using (Finset.mem_product.mp hs).1
      subst s
      have hl := (mem_masks_iff ws.length y).mp (List.mem_toFinset.mp (Finset.mem_product.mp hs).2)
      change (decodePrepared (bin [] ws p 0 (j.val:ℤ)) i).map _ = some u at h
      rw [hdec] at h
      have eq : y=u := by simpa [encoded,List.map_map,Function.comp_def] using h
      subst u
      exact ⟨hl,by simpa [pivotKey,cost,value] using hv⟩
    · rintro ⟨hl,hm⟩
      have hmem : (([]:List Sign),u) ∈ domain 0 0 ws.length := by
        simp [domain,patterns,(mem_masks_iff ws.length u).mpr hl]
      have hf : cost [] ws ([],u) ≡ (j.val:ℤ) [ZMOD (p:ℤ)] := by simpa [cost,value,pivotKey] using hm
      obtain ⟨i,hi,hdec⟩ := ((member_rank [] ws p 0 (by decide) (j.val:ℤ) ([],u) hmem).mp hf).exists
      exact ⟨i,hi,by simp [pivotBin,hdec,encoded,List.map_map,Function.comp_def]⟩
  · have hn : ¬(pivotBin ws p j).size ≤ cap := hcap
    simp [enumerate,hn]

/-- One eager pivot suffix table shared by every requested residue. -/
def pivotBins :=
  let ds := digits [] ws p
  let compiled := (rows ds).1
  fun (j : Fin p) => select ds compiled ((target [] 0 (j.val:ℤ) : ℤ) : ZMod (modulus [] p))

theorem pivotBins_eq (j : Fin p) : pivotBins ws p j = pivotBin ws p j := rfl

end PESS.PivotAccess
