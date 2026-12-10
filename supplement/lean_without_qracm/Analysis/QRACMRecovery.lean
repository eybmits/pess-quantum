import Analysis.QRACMNativeTableSeed
import Historical.ModularBranchLaw
import PESS.DenseAlgorithmLaw
import Mathlib.Analysis.SpecialFunctions.Pow.Real

/-! Measured recovery in Lemma 5.2(b). The two capped searches use the
same sampled table and search over all lifts of the measured residue.
The second search excludes the first returned word, including at a different
address of the same word. -/
namespace PESS.QRACMRecovery

open scoped BigOperators
open DenseBin DenseAlgorithmLaw SearchExecution PivotAccess PaperBirthday
open CorrectionAccess DictionaryWords PESSProof.Dictionary

noncomputable section

section Search

variable {A X : Type*} [Fintype A] [Nonempty A] [Fintype X] [DecidableEq X]

def allowed (rd : A → Option X) (skip : Option X) (i : A) : Option X :=
  (rd i).filter (fun x => decide (some x ≠ skip))

omit [Fintype A] [Nonempty A] [Fintype X] in
private theorem allowed_sound (rd : A → Option X) (skip : Option X) (i : A) (x : X)
    (h : allowed rd skip i = some x) : rd i = some x ∧ some x ≠ skip := by
  obtain ⟨hr,hs⟩ := Option.filter_eq_some_iff.mp h
  exact ⟨hr,of_decide_eq_true hs⟩

def find (rd : A → Option X) (skip : Option X) : Law (Option X) :=
  mapLaw (searchLaw (fun i => (allowed rd skip i).isSome) (searchCap A))
    (fun o => o.bind (allowed rd skip))

private theorem find_success (rd : A → Option X) (skip : Option X)
    (h : ∃ i x, rd i = some x ∧ some x ≠ skip) :
    (1:ℝ)/4 ≤ success (find rd skip) := by
  rw [find,recovered_success]
  apply SearchExecution.search_success
  obtain ⟨i,x,hi,hx⟩ := h
  exact ⟨i,by simp [allowed,hi,hx]⟩

private theorem find_sound (rd : A → Option X) (skip : Option X) (x : X)
    (h : (find rd skip).weight (some x) ≠ 0) : ∃ i, rd i = some x ∧ some x ≠ skip := by
  by_contra! hbad
  apply h
  apply map_weight_zero
  intro o hout
  cases o with
  | none => cases hout
  | some i =>
    obtain ⟨hi,hx⟩ := allowed_sound rd skip i x hout
    exact hx (hbad i hi)

/-- Two capped searches, with both failures represented by `none`. -/
def searchPair (rd : A → Option X) : Law (Option (X × X)) :=
  bindLaw (find rd none) fun
    | none => pureLaw none
    | some x => mapLaw (find rd (some x)) (Option.map (Prod.mk x))

theorem searchPair_sound (rd : A → Option X) (x y : X)
    (nz : (searchPair rd).weight (some (x,y)) ≠ 0) :
    x ≠ y ∧ (∃ i, rd i = some x) ∧ (∃ j, rd j = some y) := by
  classical
  have post_sound (z : X) (h :
      (mapLaw (find rd (some z)) (Option.map (Prod.mk z))).weight (some (x,y)) ≠ 0) :
      z = x ∧ ∃ j, rd j = some y ∧ some y ≠ some z := by
    by_contra! hbad
    apply h
    apply map_weight_zero_of_support
    intro o ho
    cases o with
    | none => cases ho
    | some t =>
      simp only [Option.map_some,Option.some.injEq,Prod.mk.injEq] at ho
      obtain ⟨rfl,rfl⟩ := ho
      by_contra hn
      obtain ⟨j,hj,hskip⟩ := find_sound rd (some z) t hn
      exact hskip (hbad rfl j hj)
  change (∑ o, (find rd none).weight o *
    (match o with
      | none => pureLaw (none : Option (X × X))
      | some z => mapLaw (find rd (some z)) (Option.map (Prod.mk z))).weight (some (x,y))) ≠ 0 at nz
  obtain ⟨o,_,ho⟩ := Finset.exists_ne_zero_of_sum_ne_zero nz
  have ho₁ := left_ne_zero_of_mul ho
  have ho₂ := right_ne_zero_of_mul ho
  cases o with
  | none => simp [pureLaw] at ho₂
  | some z =>
    obtain ⟨rfl,j,hj,hskip⟩ := post_sound z ho₂
    obtain ⟨i,hi,_⟩ := find_sound rd none z ho₁
    exact ⟨fun hxy => hskip (by rw [hxy]),⟨i,hi⟩,⟨j,hj⟩⟩

private theorem some_map_success (p : Law (Option X)) (x : X) :
    success (mapLaw p (Option.map (Prod.mk x))) = success p := by
  rw [show Option.map (Prod.mk x) = fun o : Option X => o.bind (fun y => some (x,y)) by
    funext o
    cases o <;> rfl]
  exact mapOption_success p (fun y => some (x,y)) (by simp)

theorem searchPair_success (rd : A → Option X) {x y : X} (ne : x ≠ y)
    (hx : ∃ i, rd i = some x) (hy : ∃ j, rd j = some y) :
    (1:ℝ)/16 ≤ success (searchPair rd) := by
  obtain ⟨i,hi⟩ := hx
  obtain ⟨j,hj⟩ := hy
  rw [searchPair,bind_success]
  have first := find_success rd none ⟨i,x,hi,by simp⟩
  have second (z : X) : (1:ℝ)/4 ≤ success (find rd (some z)) := by
    by_cases hz : x = z
    · exact find_success rd (some z) ⟨j,y,hj,by simpa [← hz] using Ne.symm ne⟩
    · exact find_success rd (some z) ⟨i,x,hi,by simpa using hz⟩
  calc
    _ = (1/4:ℝ)*(1/4) := by norm_num
    _ ≤ (1/4:ℝ)*success (find rd none) := mul_le_mul_of_nonneg_left first (by norm_num)
    _ = (find rd none).expect (fun o => (1/4:ℝ)*(if o.isSome then 1 else 0)) := by
      rw [Law.expect_mul_const,success_expect]
    _ ≤ _ := by
      apply Law.expect_mono
      intro o
      cases o with
      | none => simp [pure_success]
      | some z => simpa only [Option.isSome_some, ite_true, mul_one, some_map_success] using second z

end Search


variable (ws os : List ℕ) (d q : ℕ)

abbrev Addresses (w t : ℕ) :=
  Fin ((ws.sum+os.sum)/q+1) × SmallAddress t d os.length w

private instance addressNonempty (w t : ℕ) [NeZero w] [NeZero t] :
    Nonempty (Addresses ws os d q w t) := by
  have hw : 0 < w := Nat.pos_of_ne_zero (NeZero.ne _)
  have ht : 0 < t := Nat.pos_of_ne_zero (NeZero.ne _)
  have hc : 0 < correctionCap d os.length w := by unfold correctionCap; positivity
  exact ⟨⟨0,Nat.succ_pos _⟩,⟨0,ht⟩,⟨0,hc⟩⟩

def target (r : ℕ) (i : Fin ((ws.sum+os.sum)/q+1)) : ℤ :=
  (r + q*i.val : ℕ)

private theorem target_residue (r : ℕ) (i : Fin ((ws.sum+os.sum)/q+1)) :
    residue q (target ws os q r i) = (r:ℤ) % (q:ℤ) := by
  simp only [residue,target,Nat.cast_add,Nat.cast_mul]
  exact Int.add_mul_emod_self_left ..

abbrev Input := ModularBranchLaw.Word ws × ModularBranchLaw.Word os
abbrev Witnesses := Input ws os × Input ws os

private instance wordDecidableEq (a : List ℕ) : DecidableEq (ModularBranchLaw.Word a) :=
  fun x y => decidable_of_iff (x.val = y.val) Subtype.ext_iff.symm

def masks (x : Input ws os) : MaskPair := (x.1.val,x.2.val)

def witnessMasks (xy : Witnesses ws os) : MaskPair × MaskPair :=
  (masks ws os xy.1,masks ws os xy.2)

private theorem masks_injective : Function.Injective (masks ws os) := by
  intro x y he
  exact Prod.ext (Subtype.ext (congrArg Prod.fst he)) (Subtype.ext (congrArg Prod.snd he))

def pack (x : MaskPair) : Option (Input ws os) :=
  if h : x.1.length = ws.length ∧ x.2.length = os.length then some (⟨x.1,h.1⟩,⟨x.2,h.2⟩)
  else none

theorem pack_eq (x : MaskPair) (y : Input ws os) :
    pack ws os x = some y ↔ x = masks ws os y := by
  constructor
  · intro h
    unfold pack at h
    split at h
    · exact congrArg (masks ws os) (Option.some.inj h)
    · contradiction
  · rintro rfl
    simp [pack,masks,y.1.property,y.2.property]

def packPair (xy : MaskPair × MaskPair) : Option (Witnesses ws os) :=
  (pack ws os xy.1).bind (fun x => (pack ws os xy.2).map (fun y => (x,y)))

private theorem packPair_eq (xy : MaskPair × MaskPair) (u : Witnesses ws os) :
    packPair ws os xy = some u ↔ xy = witnessMasks ws os u := by
  constructor
  · intro h
    obtain ⟨x,hx,hrest⟩ := Option.bind_eq_some_iff.mp h
    obtain ⟨y,hy,hxy⟩ := Option.map_eq_some_iff.mp hrest
    subst u
    exact Prod.ext ((pack_eq ..).mp hx) ((pack_eq ..).mp hy)
  · rintro rfl
    simp [packPair,witnessMasks,(pack_eq ws os _ u.1).mpr rfl,(pack_eq ws os _ u.2).mpr rfl]

private theorem packPair_of_valid (xy : MaskPair × MaskPair) (h : validPair ws os (residue q) xy) :
    ∃ u, packPair ws os xy = some u := by
  refine ⟨((⟨xy.1.1,h.1⟩,⟨xy.1.2,h.2.1⟩),(⟨xy.2.1,h.2.2.1⟩,⟨xy.2.2,h.2.2.2.1⟩)), ?_⟩
  exact (packPair_eq ..).mpr rfl

def reader {p m w t : ℕ} [NeZero m] (F : Family p m) (r : ℕ)
    (a : Addresses ws os d q w t) : Option (Input ws os) :=
  (read F ws os (correctionCap d os.length w) (target ws os q r a.1) a.2.1.val a.2.2.val).bind (pack ws os)

private theorem reader_eq {p m w t : ℕ} [NeZero m] (F : Family p m) (r : ℕ)
    (a : Addresses ws os d q w t) (x : Input ws os) :
    reader ws os d q F r a = some x ↔
      read F ws os (correctionCap d os.length w) (target ws os q r a.1) a.2.1.val a.2.2.val =
        some (masks ws os x) := by
  rw [reader,Option.bind_eq_some_iff]
  constructor
  · rintro ⟨raw,h,e⟩
    rwa [(pack_eq ws os raw x).mp e] at h
  · intro h
    exact ⟨masks ws os x,h,(pack_eq ..).mpr rfl⟩

private theorem target_found (x : MaskPair) {r : ℕ} (hr : natKey ws os x % q = r) :
    ∃ i : Fin ((ws.sum+os.sum)/q+1), target ws os q r i = fullKey ws os x := by
  have hh := mem_lifts ws os x q r hr
  obtain ⟨i,hi,he⟩ := List.mem_map.mp hh
  exact ⟨⟨i,List.mem_range.mp hi⟩,he⟩

private theorem reader_sound {p m w t : ℕ} [NeZero m] (F : Family p m) (r : ℕ)
    (a : Addresses ws os d q w t) (x : Input ws os) (h : reader ws os d q F r a = some x) :
    residue q (fullKey ws os (masks ws os x)) = (r:ℤ) % (q:ℤ) := by
  obtain ⟨_,_,he⟩ := read_sound F ws os _ _ _ _ ((reader_eq ..).mp h)
  exact (congrArg (residue q) he).trans (target_residue ws os q r a.1)

private theorem lift_valid (ab : MaskPair) (h₁ : ab.1.length=ws.length)
    (h₂ : ab.2.length=ws.length) (hne : ab.1≠ab.2) (he : pivotKey ws ab.1=pivotKey ws ab.2) :
    validPair ws os (residue q) (liftEarly os ab) := by
  refine ⟨h₁,by simp [liftEarly],h₂,by simp [liftEarly],fun eq => hne (congrArg Prod.fst eq),?_⟩
  apply congrArg (residue q)
  exact congrArg (fun a : ℤ => a + (PESSProof.Integer.selectedSum os (List.replicate os.length false):ℤ)) he

/-- After table construction, either return its early collision or run the
two searches. All search branches use the same fixed address type and cap. -/
def fromTable {p m w t : ℕ} [NeZero m] [NeZero w] [NeZero t] (F : Family p m) (r : ℕ) :
    Law (Option (Witnesses ws os)) :=
  match early F with
  | some ab => pureLaw (packPair ws os (liftEarly os ab))
  | none => searchPair (fun a : Addresses ws os d q w t => reader ws os d q F r a)

private theorem fromTable_sound {p w t : ℕ} [NeZero (modulus ws p)] [NeZero (modulus [] p)]
    [NeZero w] [NeZero t] (tape : Fin t → Fin p) (hp : 0<p) (r : ℕ) (xy : Witnesses ws os)
    (nz : (fromTable ws os d q (w:=w) (t:=t) (build ws os p d w tape) r).weight (some xy) ≠ 0) :
    validPair ws os (residue q) (witnessMasks ws os xy) := by
  let F := build ws os p d w tape
  change (fromTable ws os d q (w:=w) (t:=t) F r).weight (some xy) ≠ 0 at nz
  cases h : early F with
  | some ab =>
    have he : packPair ws os (liftEarly os ab) = some xy := by
      by_contra hb
      exact nz (by simp [fromTable,h,pureLaw,hb])
    obtain ⟨ha,hb,hn,hkey⟩ := early_valid tape hp h
    rw [← (packPair_eq ..).mp he]
    exact lift_valid ws os q ab ha hb hn hkey
  | none =>
    have hn : (searchPair (fun a : Addresses ws os d q w t =>
      reader ws os d q F r a)).weight (some xy) ≠ 0 := by
      simpa only [fromTable,h] using nz
    obtain ⟨hne,⟨i,hi⟩,⟨j,hj⟩⟩ := searchPair_sound _ xy.1 xy.2 hn
    obtain ha := reader_sound ws os d q F r i xy.1 hi
    obtain hb := reader_sound ws os d q F r j xy.2 hj
    exact ⟨xy.1.1.property,xy.1.2.property,xy.2.1.property,xy.2.2.property,
      fun he => hne (masks_injective ws os he),ha.trans hb.symm⟩

abbrev Seed := FirstDraw (SmallSchedule.P ws d) (4000*SmallSchedule.w ws d)

private instance wNonzero : NeZero (SmallSchedule.w ws d) := by
  unfold SmallSchedule.w ConcretePrimes.multiplicity
  exact ⟨by positivity⟩

private instance tNonzero : NeZero (4000*SmallSchedule.w ws d) := by
  exact ⟨Nat.mul_ne_zero (by decide) (NeZero.ne _)⟩

def seeds (hd : d≤ws.length) : Law (Seed ws d) :=
  QRACMNativeRanks.run (QRACMNativeTableSeed.program ws d hd)

def fromSeed (r : ℕ) (z : Seed ws d) : Law (Option (Witnesses ws os)) :=
  let w := SmallSchedule.w ws d
  let p := z.1.val
  letI : NeZero (modulus ws p) := ⟨Nat.mul_ne_zero (by omega) (SmallSchedule.pr ws d p z.1.property).ne_zero⟩
  letI : NeZero (modulus [] p) := ⟨Nat.mul_ne_zero (by decide) (SmallSchedule.pr ws d p z.1.property).ne_zero⟩
  fromTable ws os d q (w:=w) (t:=4000*w) (build ws os p d w z.2) r

private theorem fromSeed_sound (r : ℕ) (z : Seed ws d) (xy : Witnesses ws os)
    (nz : (fromSeed ws os d q r z).weight (some xy) ≠ 0) :
    validPair ws os (residue q) (witnessMasks ws os xy) := by
  let p := z.1.val
  let hp := (SmallSchedule.pr ws d p z.1.property).pos
  let _ : NeZero (modulus ws p) := ⟨Nat.mul_ne_zero (by omega) hp.ne'⟩
  let _ : NeZero (modulus [] p) := ⟨Nat.mul_ne_zero (by decide) hp.ne'⟩
  exact fromTable_sound ws os d q z.2 hp r xy nz

/-- The measured recovery law, including a deterministic short-relation
test before choosing the prime and label tape. -/
def recover (hd : d≤ws.length) (r : ℕ) : Law (Option (Witnesses ws os)) :=
  match balancedTest ws d with
  | some z => pureLaw (packPair ws os (liftEarly os (pos z,neg z)))
  | none => bindLaw (seeds ws d hd) (fromSeed ws os d q r)

theorem recover_sound (hd : d≤ws.length) (r : ℕ) (xy : Witnesses ws os)
    (nz : (recover ws os d q hd r).weight (some xy) ≠ 0) :
    validPair ws os (residue q) (witnessMasks ws os xy) := by
  cases h : balancedTest ws d with
  | some z =>
    have he : packPair ws os (liftEarly os (pos z,neg z)) = some xy := by
      by_contra hb
      exact nz (by simp [recover,h,pureLaw,hb])
    obtain ⟨ha,hb,hn,hkey⟩ := balancedTest_sound h
    rw [← (packPair_eq ..).mp he]
    exact lift_valid ws os q (pos z,neg z) ha hb hn (by unfold pivotKey; exact_mod_cast hkey)
  | none =>
    have hn : (∑ z, (seeds ws d hd).weight z * (fromSeed ws os d q r z).weight (some xy)) ≠ 0 := by
      simpa only [recover,h,bindLaw] using nz
    obtain ⟨z,_,hz⟩ := Finset.exists_ne_zero_of_sum_ne_zero hn
    exact fromSeed_sound ws os d q r z xy (right_ne_zero_of_mul hz)


private def retained (x : Input ws os) (z : Seed ws d) : Prop :=
  firstRetained ws os x.1.val x.2.val d (SmallSchedule.w ws d)
    (SmallSchedule.P ws d) (SmallSchedule.pr ws d) z

private theorem retained_mass (hd : d≤ws.length) (ok : balancedTest ws d = none)
    (x : Input ws os) :
    (999:ℝ)/1001 ≤ (seeds ws d hd).mass (retained ws os d x) := by
  let R := ws.length.choose d
  have hr : 0<R := Nat.choose_pos hd
  let _ := ConcretePrimes.nonempty hr
  have short (p : ℕ) (hp : p ∈ SmallSchedule.P ws d) :
      p ≤ 2*x.1.val.length.choose d := by
    rw [x.1.property]
    exact ((ConcretePrimes.mem R p).mp hp).1.trans (ConcretePrimes.ceiling hr)
  have size : 0<x.1.val.length.choose d := by rw [x.1.property]; exact hr
  have enough : 1000*((SmallSchedule.P ws d).card+x.1.val.length.choose d*ws.sum.size) ≤
      SmallSchedule.w ws d*(SmallSchedule.P ws d).card := by
    rw [x.1.property]
    exact ConcretePrimes.sufficient hr _
  rw [seeds,QRACMNativeTableSeed.run_eq]
  exact first_retention_law ws os x.1.val x.2.val d (SmallSchedule.w ws d) x.1.property ok
    (SmallSchedule.P ws d) (SmallSchedule.pr ws d) short size enough

private theorem fromSeed_success (hd : d≤ws.length) (z : Seed ws d) (r : ℕ)
    (x y : Input ws os) (ne : x ≠ y)
    (hx : natKey ws os (masks ws os x) % q = r) (hy : natKey ws os (masks ws os y) % q = r)
    (hitx : retained ws os d x z) (hity : retained ws os d y z) :
    (1:ℝ)/16 ≤ success (fromSeed ws os d q r z) := by
  let w := SmallSchedule.w ws d
  let p := z.1.val
  let hp := (SmallSchedule.pr ws d p z.1.property).pos
  let _ : NeZero (modulus ws p) := ⟨Nat.mul_ne_zero (by omega) hp.ne'⟩
  let _ : NeZero (modulus [] p) := ⟨Nat.mul_ne_zero (by decide) hp.ne'⟩
  let F := build ws os p d w z.2
  change _ ≤ success (fromTable ws os d q (w:=w) (t:=4000*w) F r)
  cases he : early F with
  | some ab =>
    obtain ⟨ha,hb,hn,hkey⟩ := early_valid z.2 hp he
    obtain ⟨u,hu⟩ := packPair_of_valid ws os q _ (lift_valid ws os q ab ha hb hn hkey)
    norm_num [fromTable,he,hu,pure_success]
  | none =>
    have found (v : Input ws os) (hr : natKey ws os (masks ws os v) % q = r)
        (hit : retained ws os d v z) :
        ∃ a : Addresses ws os d q w (4000*w), reader ws os d q F r a = some v := by
      obtain ⟨i,hi⟩ := target_found ws os q _ hr
      have count : 0 < v.1.val.length.choose d := by rw [v.1.property]; exact Nat.choose_pos hd
      have recovered := recover_on_tape ws os v.1.val v.2.val p d w z.2
        v.1.property v.2.property hp hd count hit
      change (∃ ab, early F = some ab ∧ _) ∨ _ at recovered
      rcases recovered with ⟨ab,h,_⟩ | ⟨a,ha⟩
      · rw [he] at h; contradiction
      · refine ⟨(i,a),(reader_eq ..).mpr ?_⟩
        rw [hi]
        exact ha
    rw [fromTable,he]
    exact searchPair_success _ ne (found x hx hitx) (found y hy hity)

/-- Two fixed distinct inputs with the measured residue suffice. The guarantee
uses the union bound on their coverage in one table, without assuming
independence between the two coverage events. -/
theorem recover_success (hd : d≤ws.length) (r : ℕ) (x y : Input ws os) (ne : x ≠ y)
    (hx : natKey ws os (masks ws os x) % q = r) (hy : natKey ws os (masks ws os y) % q = r) :
    (997:ℝ)/(16*1001) ≤ success (recover ws os d q hd r) := by
  classical
  cases h : balancedTest ws d with
  | some z =>
    obtain ⟨ha,hb,hn,hkey⟩ := balancedTest_sound h
    have hvalid := lift_valid ws os q (pos z,neg z) ha hb hn (by unfold pivotKey; exact_mod_cast hkey)
    obtain ⟨u,hu⟩ := packPair_of_valid ws os q _ hvalid
    norm_num [recover,h,hu,pure_success]
  | none =>
    let L := seeds ws d hd
    let event (z : Seed ws d) := retained ws os d x z ∧ retained ws os d y z
    have hcov : (997:ℝ)/1001 ≤ L.mass event := by
      have both := intersection_bound L (retained ws os d x) (retained ws os d y)
      have h₁ := retained_mass ws os d hd h x
      have h₂ := retained_mass ws os d hd h y
      change _ ≤ L.mass (retained ws os d x) at h₁
      change _ ≤ L.mass (retained ws os d y) at h₂
      change _ ≤ L.mass event at both
      linarith
    rw [recover,h,bind_success]
    calc
      _ = (1/16:ℝ)*(997/1001) := by norm_num
      _ ≤ (1/16:ℝ)*L.mass event := mul_le_mul_of_nonneg_left hcov (by norm_num)
      _ = L.expect (fun z => (1/16:ℝ)*(if event z then 1 else 0)) := by
        rw [Law.expect_mul_const]
        unfold Law.mass Law.restricted
        congr 2
        funext z
        by_cases h : event z <;> simp [h]
      _ ≤ _ := by
        apply Law.expect_mono
        intro z
        by_cases hz : event z
        · simpa only [hz,ite_true,mul_one] using fromSeed_success ws os d q hd z r x y ne hx hy hz.1 hz.2
        · simpa only [hz,ite_false,mul_zero] using success_nonneg (fromSeed ws os d q r z)

theorem address_bound (w t : ℕ) (hq : 0<q) (reduced : ∀ a ∈ ws++os,a<q) :
    Fintype.card (Addresses ws os d q w t) ≤
      (ws.length+os.length+1)*(t*(8*w*(2^d*2^os.length))) := by
  have bound := lift_length ws os q 0 hq reduced
  simp only [lifts,List.length_map,List.length_range] at bound
  change Fintype.card (Fin ((ws.sum+os.sum)/q+1) × SmallAddress t d os.length w) ≤ _
  rw [Fintype.card_prod,Fintype.card_fin,address_count]
  exact Nat.mul_le_mul_right _ bound

/-- This counts iterations of each capped search, not gates for a decoder
or operations for building the sampled table. -/
theorem search_iterations (w t : ℕ) [NeZero w] [NeZero t] (hq : 0<q)
    (reduced : ∀ a ∈ ws++os,a<q) :
    (searchCap (Addresses ws os d q w t):ℝ) ≤
      32 * Real.sqrt ((ws.length+os.length+1)*(t*(8*w*(2^d*2^os.length))) : ℕ) := by
  apply search_cap_bound.trans
  gcongr
  exact_mod_cast address_bound ws os d q w t hq reduced


/-- The measured sampler's multiplicity predicate provides the two fixed words
needed by the recovery law. -/
theorem recover_multiplicity [NeZero q] (hd : d≤ws.length) (r : ZMod q)
    (many : 2 ≤ ExcessFourier.multiplicity
      (ExcessFourier.boxSum (fun _ : Fin (ws++os).length => 2)
        (residueWeights (q:=q) (ws++os))) r) :
    (3:ℝ)/64 ≤ success (recover ws os d q hd r.val) := by
  obtain ⟨x,y,hne,hxr,hyr⟩ := QuantumCollisionCorrectness.two_witnesses_of_multiplicity
    (ExcessFourier.boxSum (fun _ : Fin (ws++os).length => 2) (residueWeights (q:=q) (ws++os))) r many
  let input (z : BinaryBox (ws++os)) : Input ws os :=
    (⟨(splitBox ws os z).1,(split_lengths ws os z).1⟩,
      ⟨(splitBox ws os z).2,(split_lengths ws os z).2⟩)
  have he (z : BinaryBox (ws++os)) : masks ws os (input z) = splitBox ws os z := rfl
  have ne : input x ≠ input y := by
    intro e
    apply hne
    apply split_injective ws os
    simpa only [he] using congrArg (masks ws os) e
  have residue_eq (z : BinaryBox (ws++os))
      (hz : ExcessFourier.boxSum (fun _ : Fin (ws++os).length => 2)
        (residueWeights (q:=q) (ws++os)) z = r) :
      natKey ws os (masks ws os (input z)) % q = r.val := by
    rw [he]
    simpa only [ZMod.val_natCast] using congrArg ZMod.val ((box_key ws os q z).trans hz)
  exact (by norm_num : (3:ℝ)/64 ≤ 997/(16*1001)).trans
    (recover_success ws os d q hd r.val (input x) (input y) ne (residue_eq x hxr) (residue_eq y hyr))


/-- Return full masks indexed by the original concatenated input. -/
def recoverOriginal (hd : d≤ws.length) (r : ℕ) :
    Law (Option (ModularBranchLaw.Witness (ws++os))) :=
  ModularBranchLaw.push (ws++os) q (recover ws os d q hd r)
    (Option.map (ModularBranchLaw.mergePair ∘ witnessMasks ws os))

theorem recoverOriginal_sound (hd : d≤ws.length) (r : ℕ)
    (xy : ModularBranchLaw.Witness (ws++os))
    (bad : ¬PaddedDense.originalSolution (ws++os) q (ModularBranchLaw.raw xy)) :
    (recoverOriginal ws os d q hd r).weight (some xy) = 0 :=
  ModularBranchLaw.push_invalid _ _ _ _ _ bad

theorem recoverOriginal_success [NeZero q] (hd : d≤ws.length) (r : ZMod q)
    (many : 2 ≤ ExcessFourier.multiplicity
      (ExcessFourier.boxSum (fun _ : Fin (ws++os).length => 2)
        (residueWeights (q:=q) (ws++os))) r) :
    (3:ℝ)/64 ≤ success (recoverOriginal ws os d q hd r.val) := by
  have preserves : success (recoverOriginal ws os d q hd r.val) =
      success (recover ws os d q hd r.val) := by
    apply ModularBranchLaw.push_options_success
    · rfl
    · intro xy nz
      exact ⟨_,rfl,ModularBranchLaw.mergePair_valid (recover_sound ws os d q hd r.val xy nz)⟩
  rw [preserves]
  exact recover_multiplicity ws os d q hd r many


/-- The manuscript's balanced split and tenth radius give exponent 11/40
in the input length for the search cap, up to the displayed polynomial factor. -/
theorem neighbour_search_iterations (w t : ℕ) [NeZero w] [NeZero t] (hq : 0<q)
    (reduced : ∀ a ∈ ws++os,a<q) (short : os.length≤ws.length+1)
    (balanced : ws.length≤os.length+1) :
    let ell := ws.length+os.length
    (searchCap (Addresses ws os (ws.length/10) q w t):ℝ) ≤
      32 * Real.sqrt ((ell+1)*(t*(8*w)) : ℕ) * (2:ℝ) ^ ((11:ℝ)*(ell+1)/40) := by
  intro ell
  let d := ws.length/10
  have hd : (d:ℝ)*10 ≤ ws.length := by
    exact_mod_cast Nat.div_mul_le_self ws.length 10
  have hs : (os.length:ℝ) ≤ ws.length+1 := by exact_mod_cast short
  have hb : (ws.length:ℝ) ≤ os.length+1 := by exact_mod_cast balanced
  have hpow : ((d+os.length:ℕ):ℝ)*(1/2:ℝ) ≤ (11:ℝ)*(ell+1)/40 := by
    dsimp only [ell]
    push_cast
    linarith
  calc
    _ ≤ 32 * Real.sqrt (((ws.length+os.length+1)*(t*(8*w*(2^d*2^os.length)))) : ℕ) :=
      search_iterations ws os d q w t hq reduced
    _ = 32 * Real.sqrt ((ell+1)*(t*(8*w)) : ℕ) *
        (2:ℝ) ^ (((d+os.length:ℕ):ℝ)*(1/2:ℝ)) := by
      have hprod :
          (ws.length+os.length+1)*(t*(8*w*(2^d*2^os.length))) =
            (ell+1)*(t*(8*w))*2^(d+os.length) := by simp only [ell,pow_add]; ac_rfl
      rw [hprod,Nat.cast_mul,Real.sqrt_mul (by positivity),mul_assoc]
      rw [Real.sqrt_eq_rpow ((2^ (d+os.length) : ℕ):ℝ)]
      rw [Nat.cast_pow,Nat.cast_ofNat,← Real.rpow_natCast,← Real.rpow_mul (by norm_num : (0:ℝ)≤2)]
    _ ≤ _ := mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_le (by norm_num) hpow) (by positivity)

theorem balanced_search_iterations (w t : ℕ) [NeZero w] [NeZero t] (hq : 0<q)
    (reduced : ∀ a ∈ ws++os,a<q) (short : os.length≤ws.length)
    (balanced : ws.length≤os.length+1) :
    let ell := ws.length+os.length
    (searchCap (Addresses ws os (ws.length/10) q w t):ℝ) ≤
      32 * Real.sqrt ((ell+1)*(t*(8*w)) : ℕ) * (2:ℝ) ^ ((11:ℝ)*(ell+1)/40) := neighbour_search_iterations ws os q w t hq reduced (short.trans (Nat.le_succ _)) balanced

end
end PESS.QRACMRecovery
