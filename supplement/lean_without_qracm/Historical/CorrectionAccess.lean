import Historical.CorrectionRank

/-! The actually compiled table lists exactly the prescribed-residue signed
corrections and it can serve all target residues from the same suffix rows.
This module also relates its true row count to the two truncation tests. -/
namespace PESS.CorrectionAccess
open CountingAutomaton CountingDigits CountingEncoding CountingBitAdditive
open PESSProof.Dictionary PESSProof.Integer CorrectionRank DictionaryWords
open scoped BigOperators

theorem represent (H : ℤ) (ws outside : List ℕ) (xs : List ℕ)
    (valid : List.Forall₂ (fun b x : ℕ => x≤b) (programBounds (program H ws outside)) xs) :
    ∃ s y, s.length=ws.length ∧ y.length=outside.length ∧ encoded s y=xs := by
  induction ws generalizing xs with
  | nil =>
    induction outside generalizing xs with
    | nil => cases valid; exact ⟨[],[],rfl,rfl,rfl⟩
    | cons a os ih =>
      cases valid with
      | cons head tail =>
        obtain ⟨s,y,hs,hy,enc⟩ := ih _ tail
        obtain rfl : s=[] := List.length_eq_zero_iff.mp hs
        rename_i v rest
        have hb : v≤1 := head
        rcases (show v=0 ∨ v=1 by omega) with rfl|rfl
        · exact ⟨[],false::y,rfl,by simp [hy],by simpa [encoded] using congrArg (0::·) enc⟩
        · exact ⟨[],true::y,rfl,by simp [hy],by simpa [encoded] using congrArg (1::·) enc⟩
  | cons a ws ih =>
    cases valid with
    | cons head tail =>
      obtain ⟨s,y,hs,hy,enc⟩ := ih _ tail
      rename_i v rest
      have hb : v≤2 := head
      rcases (show v=0 ∨ v=1 ∨ v=2 by omega) with rfl|rfl|rfl
      · exact ⟨.zero::s,y,by simp [hs],hy,congrArg (0::·) enc⟩
      · exact ⟨.plus::s,y,by simp [hs],hy,congrArg (1::·) enc⟩
      · exact ⟨.minus::s,y,by simp [hs],hy,congrArg (2::·) enc⟩

def target (ws : List ℕ) (d : ℕ) (t : ℤ) : ℤ := (ws.length+1:ℕ)*t + d
abbrev modulus (ws : List ℕ) (p : ℕ) := (ws.length+1)*p
def digits (ws outside : List ℕ) (p : ℕ) := reduced (modulus ws p) (program (ws.length+1:ℕ) ws outside)

variable (ws outside : List ℕ) (p : ℕ) [NeZero (modulus ws p)]

def bin (d : ℕ) (t : ℤ) := select (digits ws outside p) (rows (digits ws outside p)).1
  ((target ws d t : ℤ) : ZMod (modulus ws p))

theorem member_rank (d : ℕ) (hd : d ≤ ws.length) (t : ℤ) (z : Code)
    (hz : z ∈ domain ws.length d outside.length) :
    cost ws outside z ≡ t [ZMOD (p:ℤ)] ↔
    ∃! j, j<(bin ws outside p d t).size ∧ decodePrepared (bin ws outside p d t) j=some (encoded z.1 z.2) := by
  obtain ⟨a,b⟩ := Finset.mem_product.mp hz
  obtain ⟨hlen,hs⟩ := (mem_patterns ..).mp (List.mem_toFinset.mp a)
  have hy := (mem_masks_iff ..).mp (List.mem_toFinset.mp b)
  simpa [hs,bin,target,digits] using
    support_residue_rank ws outside z.1 z.2 p d hd hlen hy t

theorem total_decode (d : ℕ) (hd : d ≤ ws.length) (t : ℤ) (j : Fin (bin ws outside p d t).size) :
    ∃ z ∈ domain ws.length d outside.length, cost ws outside z ≡ t [ZMOD (p:ℤ)] ∧
      decodePrepared (bin ws outside p d t) j = some (encoded z.1 z.2) := by
  let ds := digits ws outside p
  let r : ZMod (modulus ws p) := target ws d t
  let b := bin ws outside p d t
  have eq : b=prepareBin ds r := select_eq _ _
  let C : CountingBox.Certified ds r := ⟨b,eq⟩
  let xs := C.decodedList j
  obtain ⟨valid,hkey⟩ := C.decodedList_spec j
  have hvalid := (CountingBox.valid_iff _ _).mp valid
  change List.Forall₂ _ (CountingBox.bounds (reduced _ _)) xs at hvalid
  rw [reduced_bounds] at hvalid
  obtain ⟨s,y,hs,hy,he⟩ := represent _ _ _ _ hvalid
  have hh : ∃! i, i<b.size ∧ decodePrepared b i=some (encoded s y) := by
    rw [he,eq]
    apply (prepared_bin_bijection ds r xs).1
    exact ⟨valid,hkey⟩
  have h' := (support_residue_rank ws outside s y p d hd hs hy t).mpr (by simpa [b,bin,target,digits] using hh)
  refine ⟨(s,y),Finset.mem_product.mpr ⟨List.mem_toFinset.mpr ((mem_patterns ..).mpr ⟨hs,h'.1⟩),
    List.mem_toFinset.mpr ((mem_masks_iff ..).mpr hy)⟩,h'.2,?_⟩
  rw [he]
  exact C.decodedList_eq j

theorem compiled_resources : let H := 2*ws.length+outside.length
    (rows (digits ws outside p)).2 ≤ 14*H*modulus ws p + 4*modulus ws p+H ∧
    ∀ d t j, let b := bin ws outside p d t
      (CountingCost.unrankWithCost terminal (boxSteps b.digits) b.rows b.start j).2 ≤ 7*H+3 := by
  have B : bitLength (digits ws outside p) = 2*ws.length+outside.length := by
    unfold digits
    rw [CountingRankerCost.reduced_bitLength]
    simp [CountingResource.programBits,program,signedDigit,binaryDigit,List.map_map,Function.comp_def]
    omega
  obtain ⟨hw,hr⟩ := table_resources (digits ws outside p)
  dsimp only
  rw [← B]
  exact ⟨hw,fun d t => hr (target ws d t)⟩
end PESS.CorrectionAccess
