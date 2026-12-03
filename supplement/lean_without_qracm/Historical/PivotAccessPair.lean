import Historical.PivotAccessFamily

/-! Finding both inputs after sampling a measured target. All integer lifts
can be scanned using the same fixed dictionary. The two coverage events
need not be independent. -/
namespace PESS.PivotAccess
open CorrectionAccess DictionaryWords PaperBirthday DenseBin

def fullKey (ws os : List ℕ) (x : MaskPair) := fullValue ws os x.1 x.2

def candidates {p m : ℕ} [NeZero m] (F : Family p m) (ws os : List ℕ)
    (t cap : ℕ) (targets : List ℤ) : List MaskPair :=
  targets.flatMap (fun s => (List.range t).flatMap
    (fun i => (List.range cap).filterMap (fun j => read F ws os cap s i j)))

theorem candidate_iff {p m : ℕ} [NeZero m] (F : Family p m) (ws os : List ℕ)
    (t cap : ℕ) (targets : List ℤ) (x : MaskPair) :
    x ∈ candidates F ws os t cap targets ↔ ∃ s ∈ targets, ∃ i < t, ∃ j < cap,
      read F ws os cap s i j = some x := by
  simp [candidates,List.mem_flatMap,List.mem_filterMap]

private theorem flat_bound {X Y : Type} (xs : List X) (f : X → List Y) (u : ℕ)
    (hf : ∀ x, (f x).length ≤ u) : (xs.flatMap f).length ≤ xs.length*u := by
  induction xs with
  | nil => simp
  | cons a l ih =>
    simpa [Nat.add_mul,Nat.add_comm] using Nat.add_le_add (hf a) ih

theorem candidate_count {p m : ℕ} [NeZero m] (F : Family p m) (ws os : List ℕ)
    (t cap : ℕ) (targets : List ℤ) :
    (candidates F ws os t cap targets).length ≤ targets.length*(t*cap) := by
  apply flat_bound
  intro s
  simpa only [List.length_range] using flat_bound (List.range t)
    (fun i => (List.range cap).filterMap (fun j => read F ws os cap s i j)) cap
    (fun i => (List.length_filterMap_le ..).trans (by simp))

def liftEarly (os : List ℕ) (ab : MaskPair) : MaskPair × MaskPair :=
  ((ab.1,List.replicate os.length false),(ab.2,List.replicate os.length false))

/-- The early pair lifts by using the same empty outside subset. On the scan
branch every returned candidate has already passed its integer-target check. -/
def findPair {p m : ℕ} [NeZero m] (F : Family p m) (ws os : List ℕ)
    (t cap : ℕ) (targets : List ℤ) (post : ℤ → ℤ) : Option (MaskPair × MaskPair) :=
  ((early F).map (liftEarly os)).orElse (fun _ =>
    findWitnessPair (fun x => post (fullKey ws os x)) (candidates F ws os t cap targets))

def validPair (ws os : List ℕ) (post : ℤ → ℤ) (pair : MaskPair × MaskPair) : Prop :=
  pair.1.1.length=ws.length ∧ pair.1.2.length=os.length ∧
  pair.2.1.length=ws.length ∧ pair.2.2.length=os.length ∧ pair.1≠pair.2 ∧
  post (fullKey ws os pair.1)=post (fullKey ws os pair.2)

theorem pair_sound {ws os : List ℕ} {p d w t : ℕ} [NeZero (modulus ws p)] [NeZero (modulus [] p)]
    (tape : Fin t → Fin p) (hp : 0<p) (cap : ℕ) (targets : List ℤ) (post : ℤ → ℤ)
    {xy : MaskPair × MaskPair}
    (h : findPair (build ws os p d w tape) ws os t cap targets post=some xy) :
    validPair ws os post xy := by
  let F := build ws os p d w tape
  cases he : early F with
  | some ab =>
    obtain ⟨h1,h2,hn,hv⟩ := early_valid tape hp he
    have hxy : liftEarly os ab = xy := by simpa only [F,findPair,he,Option.map_some,Option.orElse_some,
      Option.some.injEq] using h
    subst xy
    refine ⟨h1,by simp [liftEarly],h2,by simp [liftEarly],fun eq => hn (congrArg Prod.fst eq),?_⟩
    apply congrArg post
    exact congrArg (fun a : ℤ => a+(PESSProof.Integer.selectedSum os (List.replicate os.length false):ℤ)) hv
  | none =>
    have hs : findWitnessPair (fun x => post (fullKey ws os x)) (candidates F ws os t cap targets) = some xy := by
      change ((early F).map _).orElse _=some xy at h
      simpa [he] using h
    obtain ⟨hx,hy,hn,key⟩ := findWitnessPair_sound _ _ hs
    obtain ⟨s,_,i,_,j,_,hh⟩ := (candidate_iff ..).mp hx
    obtain ⟨s',_,i',_,j',_,hh'⟩ := (candidate_iff ..).mp hy
    obtain ⟨h1,h2,_⟩ := read_sound F ws os cap s i j hh
    obtain ⟨h3,h4,_⟩ := read_sound F ws os cap s' i' j' hh'
    exact ⟨h1,h2,h3,h4,hn,key⟩

/-- A union bound on the same table law, expressed directly in terms of the
two marginal success guarantees. -/
theorem intersection_bound {Ω : Type*} [Fintype Ω] (p : Law Ω) (A B : Ω → Prop) :
    p.mass A+p.mass B-1 ≤ p.mass (fun w => A w ∧ B w) := by
  classical
  have hh : p.mass A+p.mass B ≤ p.mass (fun w => A w ∧ B w)+p.expect (fun _ => 1) := by
    unfold Law.mass Law.restricted
    rw [← p.expect_add,← p.expect_add]
    apply p.expect_mono
    intro w
    by_cases h1 : A w <;> by_cases h2 : B w <;> simp [h1,h2]
  rw [p.expect_const] at hh
  linarith

open PESSProof.Dictionary

/-- Finite-list target version. Take a singleton list and the identity for
exact sums, or the complete list of integer lifts and reduction modulo q for
a measured modular target. The output is an actual checked pair. -/
theorem two_witness_recovery (ws os : List ℕ) (a b : MaskPair) (d w : ℕ)
    (ha : a.1.length=ws.length) (ha' : a.2.length=os.length)
    (hb : b.1.length=ws.length) (hb' : b.2.length=os.length) (hne : a≠b)
    (ok : balancedTest ws d=none) (hd : d≤ws.length)
    (P : Finset ℕ) [Nonempty P] (pr : ∀ p ∈ P, p.Prime)
    (short : ∀ p ∈ P, p ≤ 2*ws.length.choose d) (hR : 0<ws.length.choose d)
    (mult : 1000*(P.card+ws.length.choose d*ws.sum.size) ≤ w*P.card)
    (targets : List ℤ) (post : ℤ → ℤ)
    (hsa : fullKey ws os a ∈ targets) (hsb : fullKey ws os b ∈ targets)
    (same : post (fullKey ws os a)=post (fullKey ws os b)) :
    (997:ℝ)/1001 ≤ (firstPrimeLaw P pr (4000*w)).mass (fun z =>
      let p := z.1.val
      letI : NeZero (modulus ws p) := ⟨Nat.mul_ne_zero (by omega) (pr _ z.1.property).ne_zero⟩
      letI : NeZero (modulus [] p) := ⟨Nat.mul_ne_zero (by decide) (pr _ z.1.property).ne_zero⟩
      let F := build ws os p d w z.2
      ∃ xy, findPair F ws os (4000*w) (correctionCap d os.length w) targets post=some xy ∧
        validPair ws os post xy) := by
  let t := 4000*w
  let cap := correctionCap d os.length w
  let ev (x : MaskPair) (z : FirstDraw P t) := firstRetained ws os x.1 x.2 d w P pr z
  let prob := firstPrimeLaw P pr t
  have cover (x : MaskPair) (hx : x.1.length=ws.length) : (999:ℝ)/1001 ≤ prob.mass (ev x) :=
    first_retention_law ws os x.1 x.2 d w hx ok P pr (hx ▸ short) (hx ▸ hR) (hx ▸ mult)
  have H := intersection_bound prob (ev a) (ev b)
  have hab : (997:ℝ)/1001 ≤ prob.mass (fun z => ev a z ∧ ev b z) := by
    linarith [cover a ha,cover b hb]
  apply hab.trans
  apply DenseAlgorithmSampling.mass_mono
  rintro z ⟨ea,eb⟩
  let p := z.1.val
  let hp := (pr _ z.1.property).pos
  let _ : NeZero (modulus ws p) := ⟨Nat.mul_ne_zero (by omega) hp.ne'⟩
  let _ : NeZero (modulus [] p) := ⟨Nat.mul_ne_zero (by decide) hp.ne'⟩
  let F := build ws os p d w z.2
  have has : (findPair F ws os t cap targets post).isSome := by
    cases he : early F with
    | some u => simp [findPair,he]
    | none =>
      have mem (x : MaskPair) (hx : x.1.length=ws.length) (hy : x.2.length=os.length)
          (evx : ev x z) (hs : fullKey ws os x ∈ targets) : x ∈ candidates F ws os t cap targets := by
        have Hx := recover_on_tape ws os x.1 x.2 p d w z.2 hx hy hp hd (hx ▸ hR) evx
        change (∃ u, early F=some u ∧ _) ∨ _ at Hx
        rcases Hx with ⟨_,hh,_⟩ | ⟨idx,hit⟩
        · rw [he] at hh; contradiction
        · exact (candidate_iff ..).mpr ⟨_,hs,idx.1,idx.1.isLt,idx.2,idx.2.isLt,hit⟩
      simpa [findPair,he] using findWitnessPair_complete (fun x => post (fullKey ws os x))
        (candidates F ws os t cap targets) (mem a ha ha' ea hsa) (mem b hb hb' eb hsb) hne same
  obtain ⟨xy,hxy⟩ := Option.isSome_iff_exists.mp has
  exact ⟨xy,hxy,pair_sound z.2 hp cap targets post hxy⟩

end PESS.PivotAccess
