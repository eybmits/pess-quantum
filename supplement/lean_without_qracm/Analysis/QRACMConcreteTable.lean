import Historical.ConcreteDense
import Analysis.QRACMDrawDirect
import Historical.PaddedDenseEncoding

/-! Address decoders for the two QRACM draws on the existing compressed
table. Both return indices of original Boolean masks. The residue decoder
rejects padding labels that only agree modulo the product. -/
namespace PESS.QRACMConcreteTable

open DenseBin DenseAlgorithmLaw DenseAlgorithmSampling PivotAccess CorrectionAccess
open PaperBirthday PrimeHash ResidueFamily PESSProof.Integer
open PESSProof.Dictionary

noncomputable section

variable (ws os : List ℕ)

abbrev BlockSize := 2^ws.length
abbrev Population := 2^(ws.length+os.length)
abbrev Input := Fin (Population ws os)

def inputMask (x : Input ws os) : Mask :=
  PaddedDense.digits (ws.length+os.length) x.val

def split (x : Input ws os) : MaskPair :=
  ((inputMask ws os x).take ws.length,(inputMask ws os x).drop ws.length)

theorem split_length (x : Input ws os) :
    (split ws os x).1.length=ws.length ∧ (split ws os x).2.length=os.length := by
  simp [split,inputMask]

theorem merge_split (x : Input ws os) : merge (split ws os x)=inputMask ws os x :=
  List.take_append_drop ..

def encode (y : MaskPair) : Option (Input ws os) :=
  if h : (merge y).length=ws.length+os.length then
    some ⟨PaddedDense.code (merge y),by
      change _ < 2^(ws.length+os.length)
      rw [← h]
      exact PaddedDense.code_lt _⟩
  else none

theorem encode_split (x : Input ws os) : encode ws os (split ws os x) = some x := by
  have he : (merge (split ws os x)).length=ws.length+os.length := by simp [merge_split,inputMask]
  rw [encode,dite_eq_left he]
  congr 1
  apply Fin.ext
  change PaddedDense.code (merge (split ws os x)) = x.val
  rw [merge_split]
  exact PaddedDense.code_digits _ _ x.isLt

theorem encode_sound (y : MaskPair) (x : Input ws os) (h : encode ws os y=some x) :
    merge y=inputMask ws os x := by
  unfold encode at h
  split at h
  · next hy =>
    have hv := congrArg Fin.val (Option.some.inj h)
    unfold inputMask
    rw [← hv,← hy,PaddedDense.digits_code]
  · contradiction

theorem encode_exists (y : MaskPair) (ha : y.1.length=ws.length) (hb : y.2.length=os.length) :
    ∃ x, encode ws os y=some x := by
  unfold encode
  simp [merge,ha,hb]

def keyNat (x : Input ws os) : ℕ := natKey ws os (split ws os x)

def key (x : Input ws os) : ℤ := keyNat ws os x

theorem key_eq (x : Input ws os) :
    key ws os x = pivotKey (ws++os) (inputMask ws os x) := by
  change (natKey ws os (split ws os x):ℤ) = _
  rw [← intKey,← merge_key ws os _ (split_length ws os x).1,merge_split]

theorem key_bound (x : Input ws os) : keyNat ws os x ≤ ws.sum+os.sum :=
  Nat.add_le_add (selectedSum_le _ _) (selectedSum_le _ _)

variable {ws os} (C : Parameters ws os)

abbrev Address := Fin C.addressSize

def tables : Law C.Settings := primeTableLaw C.P C.R C.primeP C.labels

def early (w : C.Settings) : Option (Input ws os × Input ws os) :=
  (C.earlyPair w).bind fun ab =>
    (encode ws os ab.1).bind fun a => (encode ws os ab.2).map (fun b => (a,b))

theorem early_some (w : C.Settings) (h : C.earlyPair w ≠ none) : (early C w).isSome := by
  obtain ⟨ab,hab⟩ := Option.ne_none_iff_exists'.mp h
  obtain ⟨a,ha⟩ := encode_exists ws os ab.1 (C.early_sound w hab).1 (C.early_sound w hab).2.1
  obtain ⟨b,hb⟩ := encode_exists ws os ab.2 (C.early_sound w hab).2.2.1 (C.early_sound w hab).2.2.2.1
  simp [early,hab,ha,hb]

theorem early_sound (w : C.Settings) (xy : Input ws os × Input ws os) (h : early C w = some xy) :
    xy.1≠xy.2 ∧ key ws os xy.1=key ws os xy.2 := by
  obtain ⟨ab,hab,hnext⟩ := Option.bind_eq_some_iff.mp h
  obtain ⟨a,ha,hrest⟩ := Option.bind_eq_some_iff.mp hnext
  obtain ⟨b,hb,abxy⟩ := Option.map_eq_some_iff.mp hrest
  subst xy
  obtain ⟨al,ar,bl,br,ne,he⟩ := C.early_sound w hab
  have ma := encode_sound ws os ab.1 a ha
  have mb := encode_sound ws os ab.2 b hb
  refine ⟨fun h => merge_distinct al bl ne (ma.trans (by change a=b at h; rw [h]; exact mb.symm)),?_⟩
  rw [key_eq,key_eq,← ma,← mb,merge_key ws os ab.1 al,merge_key ws os ab.2 bl]
  exact he

def readExact (w : C.Settings) (v : ℤ) (a : Address C) : Option (Input ws os) :=
  letI := C.modulusNe w.1
  let pos := C.coordinates.symm a
  (read (C.firstTable w.1) ws os C.corrections v pos.1.1.val pos.1.2.val).bind (encode ws os)

def label (capEq : C.cap=4*BlockSize ws) (w : C.Settings) (val : ℕ) :
    Fin (4*BlockSize ws) :=
  Fin.cast capEq (productLabel C.primeP C.primeR C.upper w (val:ℤ))

/-- The extra guard removes all aliases of the canonical label. -/
def readResidue (capEq : C.cap=4*BlockSize ws) (z : C.Settings × Fin (4*BlockSize ws))
    (a : Address C) : Option (Input ws os) := do
  let ab ← C.decode z.1 (Fin.cast capEq.symm z.2) a
  if label C capEq z.1 (natKey ws os ab)=z.2 then encode ws os ab else none

theorem residue_label_guard (capEq : C.cap=4*BlockSize ws)
    (z : C.Settings × Fin (4*BlockSize ws)) (a : Address C)
    (x : Input ws os) (decoded : readResidue C capEq z a=some x) :
    z.2 = label C capEq z.1 (keyNat ws os x) := by
  obtain ⟨ab,hab,rest⟩ := Option.bind_eq_some_iff.mp decoded
  have len := C.decode_sound z.1 _ a hab
  change (if label C capEq z.1 (natKey ws os ab)=z.2 then encode ws os ab else none)=some x at rest
  split at rest
  next h =>
    have eq := encode_sound ws os ab x rest
    have same : ab=split ws os x := by
      apply Prod.ext
      · simpa only [merge,split,List.take_left' len.1] using congrArg (List.take ws.length) eq
      · simpa only [merge,split,List.drop_left' len.1] using congrArg (List.drop ws.length) eq
    simpa only [same,keyNat] using h.symm
  next => contradiction

theorem residue_retains (capEq : C.cap=4*BlockSize ws) (x : Input ws os) :
    (99:ℝ)/100 ≤ (tables C).mass (fun w => (early C w).isSome ∨
      ∃ a, readResidue C capEq (w,label C capEq w (keyNat ws os x)) a=some x) := by
  have len := split_length ws os x
  apply (C.coverage (split ws os x) len.1 len.2).trans
  apply mass_mono
  intro w got
  rcases got with h | ⟨a,ha⟩
  · exact Or.inl (early_some C w h)
  · refine Or.inr ⟨a,?_⟩
    have labelEq : Fin.cast capEq.symm (label C capEq w (keyNat ws os x)) =
        C.plan.label w (fullKey ws os (split ws os x)) := by
      change Fin.cast capEq.symm (Fin.cast capEq (productLabel C.primeP C.primeR C.upper w
        (natKey ws os (split ws os x):ℤ))) = _
      rw [← intKey]
      rfl
    change C.decode w (C.plan.label w (fullKey ws os (split ws os x))) a=some (split ws os x) at ha
    unfold readResidue
    rw [labelEq,ha]
    simp [keyNat,encode_split]

theorem exact_retains (x : Input ws os) :
    (99:ℝ)/100 ≤ (tables C).mass (fun w => (early C w).isSome ∨
      QRACMDraw.covered (key ws os) (readExact C w) x) := by
  let ab := split ws os x
  have hx := split_length ws os x
  have raw := probabilistic_recovery ws os ab.1 ab.2 C.d C.w hx.1 hx.2 C.shortTest C.distance C.P
    C.primeP (hx.1 ▸ C.short) (hx.1 ▸ C.choosePos) (hx.1 ▸ C.mult)
  let hit (w : C.First) := C.firstHit w ab
  have first : (999:ℝ)/1001 ≤ (firstPrimeLaw C.P C.primeP C.labels).mass hit := by
    refine raw.trans (mass_mono _ _ _ ?_)
    intro w h
    rcases h with ⟨y,hy,_⟩|ha
    · exact Or.inl (hy ▸ Option.some_ne_none y)
    · exact Or.inr ha
  have fresh : (tables C).mass (fun w => hit w.1) = (firstPrimeLaw C.P C.primeP C.labels).mass hit := by
    rw [tables,primeTableLaw,joint_mass (firstPrimeLaw C.P C.primeP C.labels) (fun w (_ : C.R) => hit w)]
    unfold Law.mass Law.restricted
    apply congrArg ((firstPrimeLaw C.P C.primeP C.labels).expect)
    funext w
    by_cases h : hit w <;> simp [h,Law.expect_const]
  apply (by norm_num : (99:ℝ)/100 ≤ 999/1001).trans
  rw [← fresh] at first
  apply first.trans
  apply mass_mono
  intro w got
  rcases got with h | ⟨a,ha⟩
  · exact Or.inl (early_some C w (by cases hh : PivotAccess.early (C.firstTable w.1) <;> simp_all [Parameters.earlyPair]))
  · let slot : (Fin C.labels × Fin C.corrections) × Fin C.T := ((a.1,a.2),⟨0,C.Tpos⟩)
    refine Or.inr ⟨C.coordinates slot,?_⟩
    let _ := C.modulusNe w.1
    obtain hs := intKey ws os ab
    unfold readExact
    rw [Equiv.symm_apply_apply]
    change (PivotAccess.read (C.firstTable w.1) ws os C.corrections (key ws os x) a.1.val a.2.val).bind (encode ws os)=some x
    rw [show key ws os x=fullKey ws os ab from hs.symm,ha]
    exact encode_split ws os x

end
end PESS.QRACMConcreteTable
