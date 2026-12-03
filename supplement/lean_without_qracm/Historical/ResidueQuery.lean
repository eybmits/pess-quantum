import Historical.ResidueBuckets
import Historical.PivotAccessPair

/-! Residue-target addressing, with exactly the correction rank of the
integer-target lookup plus a bounded rank in the second-prime pivot array. -/
namespace PESS.ResidueQuery
open PivotAccess CorrectionAccess DictionaryWords ResidueBuckets

theorem same_bin (ws os : List ℕ) (p d : ℕ) [NeZero (modulus ws p)] {v s : ℤ}
    (he : v ≡ s [ZMOD (p:ℤ)]) : bin ws os p d v = bin ws os p d s := by
  unfold bin
  congr 1
  apply (ZMod.intCast_eq_intCast_iff ..).mpr
  have H := (Int.ModEq.mul_left' (c:=((ws.length+1:ℕ):ℤ)) he).add_right (d:ℤ)
  simpa only [target,modulus,Nat.cast_mul] using H

def validate (ws os : List ℕ) (Q : ℕ) (v : ℤ) (x : MaskPair) :=
  if x.1.length=ws.length ∧ x.2.length=os.length ∧ fullKey ws os x % (Q:ℤ)=v%(Q:ℤ)
  then some x else none

def read {m : ℕ} [NeZero m] (ws os : List ℕ) (idx : ExactIndex) (t : Bins)
    (b : CountingEncoding.PreparedBin m) (cap rank r T k Q : ℕ) (v : ℤ) : Option MaskPair :=
  (if b.size≤cap ∧ rank<b.size then do
    let digits ← CountingEncoding.decodePrepared b rank
    let z := unpack ws.length digits
    let u ← lookup idx t r T k (v-cost ws os z)
    let x ← restore u z.1
    return (x,z.2)
  else none).bind (validate ws os Q v)

theorem sound {m : ℕ} [NeZero m] (ws os : List ℕ) (idx : ExactIndex) (t : Bins)
    (b : CountingEncoding.PreparedBin m) (cap rank r T k Q : ℕ) (v : ℤ) (x : MaskPair)
    (run : read ws os idx t b cap rank r T k Q v=some x) :
    x.1.length=ws.length ∧ x.2.length=os.length ∧ fullKey ws os x%(Q:ℤ)=v%(Q:ℤ) := by
  obtain ⟨y,_,hy⟩ := Option.bind_eq_some_iff.mp run
  unfold validate at hy
  split at hy
  · next h => exact (Option.some.inj hy) ▸ h
  · simp at hy

/-- One successful ordinary exact lookup is preserved at the product-residue
target for ≥999/1000 of the independently sampled second primes. Both the
source for this bound and the new address are concrete arrays and TreeMaps. -/
theorem from_exact (ws os : List ℕ) (p d cap i T D : ℕ) [NeZero (modulus ws p)]
    (idx : ExactIndex) (j s : ℤ) (x : MaskPair) (R : Finset ℕ)
    (pr : ∀ r∈R,r.Prime) (nonempty : R.Nonempty) (ht : 0<T)
    (exactRun : query ws os idx (bin ws os p d (s-j)) cap i s=some x)
    (bits : ∀ v ∈ idx.entries.keys, ∀ u ∈ others idx v,(v-u).natAbs<2^D)
    (budget : ∀ v ∈ idx.entries.keys,1000*(others idx v).card*D≤T*R.card) :
    (999:ℝ)/1000 ≤ ((R.filter (fun r => let Q := p*r
      let v := s%(Q:ℤ)
      ∃ k : Fin T, read ws os idx (build r idx.entries.keys) (bin ws os p d (v-j))
        cap i r T k Q v=some x)).card:ℝ)/R.card := by
  let b := bin ws os p d (s-j)
  obtain ⟨len,olen,hx⟩ := query_sound ws os idx b cap i s exactRun
  unfold query at exactRun
  split at exactRun
  next good =>
    obtain ⟨out,mk,checkedRun⟩ := Option.bind_eq_some_iff.mp exactRun
    obtain ⟨digits,decode,tail⟩ := Option.bind_eq_some_iff.mp mk
    let z := unpack ws.length digits
    obtain ⟨u,get,tail'⟩ := Option.bind_eq_some_iff.mp tail
    obtain ⟨mask,rest,hout⟩ := Option.bind_eq_some_iff.mp tail'
    change some (mask,z.2)=some out at hout
    have outEq : out=x := by
      unfold checked at checkedRun
      split at checkedRun
      · exact Option.some.inj checkedRun
      · contradiction
    have recover : (mask,z.2)=x := (Option.some.inj hout).trans outEq
    let pivot := s-cost ws os z
    change idx.entries[pivot]?=some u at get
    have mem := Std.TreeMap.mem_keys.mpr ((Std.TreeMap.getElem?_eq_some_iff.mp get).1)
    have H := retained idx pivot u get R pr nonempty D T ht (bits _ mem) (budget _ mem)
    apply H.trans
    apply div_le_div_of_nonneg_right _ (by positivity)
    apply Nat.cast_le.mpr
    apply Finset.card_le_card
    intro r hr
    obtain ⟨rin,k,hk⟩ := Finset.mem_filter.mp hr
    refine Finset.mem_filter.mpr ⟨rin,k,?_⟩
    let Q := p*r
    let v := s%(Q:ℤ)
    have hv : v ≡ s [ZMOD (Q:ℤ)] := by dsimp [v,Int.ModEq]; rw [Int.emod_emod]
    have hp : v ≡ s [ZMOD (p:ℤ)] := hv.of_dvd (by dsimp [Q]; push_cast; apply dvd_mul_right)
    have hr' : v ≡ s [ZMOD (r:ℤ)] := hv.of_dvd (by dsimp [Q]; push_cast; apply dvd_mul_left)
    have hb := same_bin ws os p d (hp.sub_right j)
    have hget : lookup idx (build r idx.entries.keys) r T k (v-cost ws os z)=some u := by
      unfold lookup at hk ⊢
      rw [show (v-cost ws os z)%(r:ℤ)=pivot%(r:ℤ) from hr'.sub_right _]
      exact hk
    have valid : validate ws os Q v x=some x := by
      simp [validate,fullKey,len,olen,hx,hv.symm.eq]
    change read ws os idx _ (bin ws os p d (v-j)) _ _ _ _ _ Q v=some x
    rw [hb]
    simp only [read,good,decode]
    change ((lookup idx _ r T k (v-cost ws os z)).bind _).bind _=some x
    simp [hget,rest]
    change validate ws os Q v (mask,z.2)=some x
    rw [recover,valid]
  · simp_all
end PESS.ResidueQuery
