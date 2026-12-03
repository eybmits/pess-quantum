import Historical.PivotAccess

/-! Integer-target recovery from a prepared signed correction and a
size-capped, ordinary balanced-tree pivot dictionary. -/
namespace PESS.PivotAccess

open DictionaryWords CorrectionAccess CorrectionRank DictionaryAddress DictionaryCoverage
open PESSProof.Integer PESSProof.Dictionary PaperBirthday PaperPivotLabels CountingEncoding

abbrev Mask := List Bool
abbrev MaskPair := Mask × Mask

structure ExactIndex where
  entries : Std.TreeMap Int Mask
  early : Option MaskPair

/-- Insert the accepted pivots once. A second pass over those pivots detects
a repeated integer key via the same map, including when the representative
kept by insertion is the last one checked. -/
def index (ws : List ℕ) (xs : List Mask) : ExactIndex :=
  let key := pivotKey ws
  let t := representativeTable key xs
  ⟨t,xs.findSome? (fun x => (t[key x]?).bind (fun y => if x=y then none else some (x,y)))⟩

private theorem representative_spec (key : Mask → ℤ) (xs : List Mask) (v : ℤ) :
    (∀ x, (representativeTable key xs)[v]? = some x → x ∈ xs ∧ key x=v) ∧
    ((∃ x ∈ xs, key x=v) → ((representativeTable key xs)[v]?).isSome) := by
  induction xs with
  | nil => simp [representativeTable]
  | cons x xs ih =>
    rw [representativeTable,Std.TreeMap.getElem?_insert]
    by_cases hv : key x=v
    · simp [hv]
    · have hc : compare (key x) v ≠ .eq := by simpa using hv
      simp only [hc,↓reduceIte]
      refine ⟨fun y hy => ⟨List.mem_cons_of_mem x (ih.1 y hy).1,(ih.1 y hy).2⟩,?_⟩
      rintro ⟨y,hy,he⟩
      apply ih.2
      exact ⟨y,(List.mem_cons.mp hy).resolve_left (by rintro rfl; exact hv he),he⟩

theorem early_sound (ws : List ℕ) (xs : List Mask) {xy : MaskPair}
    (h : (index ws xs).early = some xy) :
    xy.1 ∈ xs ∧ xy.2 ∈ xs ∧ xy.1 ≠ xy.2 ∧ pivotKey ws xy.1 = pivotKey ws xy.2 :=
  findWitnessPair_sound (pivotKey ws) xs h

theorem exact_lookup (ws : List ℕ) (xs : List Mask) (noEarly : (index ws xs).early = none)
    (u : Mask) (hu : u ∈ xs) : (index ws xs).entries[pivotKey ws u]? = some u := by
  let k := pivotKey ws
  obtain ⟨u',hlook⟩ := Option.isSome_iff_exists.mp
    ((representative_spec k xs (k u)).2 ⟨u,hu,rfl⟩)
  obtain ⟨hu',he⟩ := (representative_spec k xs (k u)).1 u' hlook
  have eq : u=u' := by
    by_contra h
    have F := findWitnessPair_complete k xs hu hu' h he.symm
    change findWitnessPair k xs = none at noEarly
    simp [noEarly] at F
  exact eq ▸ hlook

def signOf : ℕ → Sign | 1 => .plus | 2 => .minus | _ => .zero

@[simp] theorem signOf_code (z : Sign) : signOf (signCode z)=z := by cases z <;> rfl

/-- Interpret only the signed prefix as ternary digits, leaving an ordinary
binary suffix. Downstream verification also checks lengths and sum. -/
def unpack (h : ℕ) (xs : List ℕ) : Code :=
  ((xs.take h).map signOf,(xs.drop h).map bitOf)

theorem unpack_encoded (h : ℕ) (z : Code) (len : z.1.length=h) :
    unpack h (encoded z.1 z.2) = z := by
  have hs : (z.1.map signCode).length=h := by simp [len]
  simp [unpack,encoded,List.take_left' hs,List.drop_left' hs,List.map_map,Function.comp_def]

def checked (ws os : List ℕ) (s : ℤ) (z : MaskPair) : Option MaskPair :=
  if z.1.length=ws.length ∧ z.2.length=os.length ∧ fullValue ws os z.1 z.2=s then some z else none

private theorem checked_sound (ws os : List ℕ) (s : ℤ) (z x : MaskPair)
    (h : checked ws os s z = some x) :
    x.1.length=ws.length ∧ x.2.length=os.length ∧ fullValue ws os x.1 x.2=s := by
  unfold checked at h
  split at h
  · next htrue => exact (Option.some.inj h) ▸ htrue
  · simp at h

/-- Integer-target lookup. No correction ranks are inspected when the class
is too large. Otherwise only the supplied rank and one exact map lookup are
used. The result is verified against the supplied integer target. -/
def query {m : ℕ} [NeZero m] (ws os : List ℕ) (table : ExactIndex) (b : PreparedBin m)
    (cap i : ℕ) (s : ℤ) : Option MaskPair :=
  (if b.size ≤ cap ∧ i<b.size then do
    let digits ← decodePrepared b i
    let z := unpack ws.length digits
    let u ← table.entries[s-cost ws os z]?
    let x ← restore u z.1
    return (x,z.2)
  else none).bind (checked ws os s)

theorem query_sound {m : ℕ} [NeZero m] (ws os : List ℕ) (table : ExactIndex) (b : PreparedBin m)
    (cap i : ℕ) (s : ℤ) {x : MaskPair} (h : query ws os table b cap i s = some x) :
    x.1.length=ws.length ∧ x.2.length=os.length ∧ fullValue ws os x.1 x.2=s := by
  obtain ⟨_,_,hz⟩ := Option.bind_eq_some_iff.mp h
  exact checked_sound ws os s _ x hz

private theorem query_hit {m : ℕ} [NeZero m] (ws os : List ℕ) (table : ExactIndex)
    (b : PreparedBin m) (cap rank : ℕ) (s : ℤ) (u x y : Mask) (z : Code)
    (hcap : b.size≤cap) (hi : rank<b.size)
    (hdec : decodePrepared b rank=some (encoded z.1 z.2)) (hz : z.1.length=ws.length)
    (hlook : table.entries[s-cost ws os z]? = some u) (hr : restore u z.1=some x) (hy : z.2=y)
    (hxlen : x.length=ws.length) (hylen : y.length=os.length) (hval : fullValue ws os x y=s) :
    query ws os table b cap rank s = some (x,y) := by
  unfold query
  rw [ite_eq_left ⟨hcap,hi⟩,hdec]
  change ((table.entries[s-cost ws os (unpack ws.length (encoded z.1 z.2))]?).bind
    (fun a => (restore a (unpack ws.length (encoded z.1 z.2)).1).bind
      (fun x' => some (x',(unpack ws.length (encoded z.1 z.2)).2)))).bind (checked ws os s) = _
  rw [unpack_encoded _ _ hz,hlook,Option.bind_some,hr,Option.bind_some,Option.bind_some,hy]
  simp [checked,hxlen,hylen,hval]

/-- At an accepted label, either an actual pair of distinct same-sum block
masks has already been found, or a bounded correction rank returns the entire
original input at its own target. The pivot and correction cap tests both
use the exact `size` field of the respective rank data structure. -/
theorem accepted_exact (ws os : List ℕ) (x y : Mask) (d p w : ℕ)
    [NeZero (modulus ws p)] [NeZero (modulus [] p)]
    (hx : x.length=ws.length) (hy : y.length=os.length) (hp : 0<p) (hd : d≤ws.length)
    (hR : 0 < x.length.choose d) (j : Fin p)
    (hj : j ∈ acceptable ws x d (domain ws.length d os.length) (cost ws os)
      (fullValue ws os x y) p hp w (2^d*2^os.length)) :
    let s := fullValue ws os x y
    let pivotCap := 8*w*2^ws.length / ws.length.choose d
    let table := index ws (enumerate (pivotBins ws p j) pivotCap)
    let b := bin ws os p d (s-j.val)
    let cap := 8*w*(2^d*2^os.length)
    (∃ ab, table.early=some ab ∧ ab.1.length=ws.length ∧ ab.2.length=ws.length ∧
      ab.1≠ab.2 ∧ pivotKey ws ab.1 = pivotKey ws ab.2) ∨
      (table.early=none ∧ ∃ i < cap, query ws os table b cap i s=some (x,y)) := by
  dsimp only
  let capP := 8*w*2^ws.length / ws.length.choose d
  let xs := enumerate (pivotBins ws p j) capP
  let table := index ws xs
  let s := fullValue ws os x y
  have ok := ((mem_acceptable ..).mp hj).2.1
  have Pcap : (pivotBin ws p j).size ≤ capP := by
    rw [pivot_size ws p hp j]
    apply (Nat.le_div_iff_mul_le (hx ▸ hR)).2
    rw [List.toFinset_card_of_nodup (masks_nodup _),masks_length] at ok
    simpa only [pivotKey,hx,Nat.mul_comm (ws.length.choose d)] using ok
  have member (u : Mask) : u ∈ xs ↔ u.length=ws.length ∧
      PrimeHash.residueLabel p p hp le_rfl (pivotKey ws u)=j := by
    simp only [xs,pivotBins_eq,enumerate_iff ws p hp j capP u,Pcap,true_and]
  cases he : table.early with
  | some ab =>
    left
    have h := early_sound ws xs he
    exact ⟨ab,rfl,((member _).mp h.1).1,((member _).mp h.2.1).1,h.2.2⟩
  | none =>
    right
    obtain ⟨hcap,u,hu,z,hz,i,hi,hdec,htag,hs,restore',hy'⟩ :=
      recoverable_address ws os x y d p w hx hy hp hd j hj
    have hu' : u.length=ws.length := by
      have H : u ∈ masks x.length ∧ dist x u=d := by simpa [sphere] using hu
      exact ((mem_masks_iff ..).mp H.1).trans hx
    have hlookup := exact_lookup ws xs he u ((member u).mpr ⟨hu',htag⟩)
    have hkey : s-cost ws os z = pivotKey ws u := by dsimp [s,pivotKey]; linarith only [hs]
    have hlen : z.1.length=ws.length :=
      ((mem_patterns ..).mp (List.mem_toFinset.mp (Finset.mem_product.mp hz).1)).1
    refine ⟨rfl,i,hi.trans_le hcap,?_⟩
    apply query_hit ws os table _ _ i s u x y z hcap hi hdec hlen _ restore' hy' hx hy rfl
    rw [hkey]
    exact hlookup

end PESS.PivotAccess
