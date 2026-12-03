import Std

/-! Signed affine decoder for a block whose centered weights have distinct,
ordered two-adic valuations. A word is written in outside/pivot order; the
caller applies the inverse coordinate permutation when using a sorted block. -/
namespace PESSProof.Affine

structure Pivot where
  weight : Int
  level : Nat
  deriving DecidableEq, Repr

def scale (p : Pivot) : Int := 2 ^ p.level

theorem scale_pos (p : Pivot) : 0 < scale p := Int.pow_pos (by decide)

/-- Both tests are executable on negative coefficients. The nonzero residue
at the next power is exactly one current unit. -/
def exactLevel (anchor : Int) (p : Pivot) : Prop :=
  (p.weight - anchor) % scale p = 0 ∧
  (p.weight - anchor) % (scale p * 2) = scale p

instance (a : Int) (p : Pivot) : Decidable (exactLevel a p) := by
  unfold exactLevel; infer_instance

def Certified (anchor : Int) : List Pivot → Prop
  | [] => True
  | p :: ps => exactLevel anchor p ∧ (∀ q ∈ ps, p.level < q.level) ∧ Certified anchor ps

def checkCertificate (anchor : Int) : List Pivot → Bool
  | [] => true
  | p :: ps => decide (exactLevel anchor p) && ps.all (fun q => decide (p.level < q.level)) &&
      checkCertificate anchor ps

@[simp] theorem checkCertificate_iff (a : Int) (ps : List Pivot) :
    checkCertificate a ps = true ↔ Certified a ps := by
  induction ps with
  | nil => simp [Certified, checkCertificate]
  | cons p ps ih => simp [Certified, checkCertificate, List.all_eq_true, ih, and_assoc]

/-- Selection consumes equal-length lists in valid words. -/
def selected {α : Type} (weight : α → Int) : List α → List Bool → Int
  | p :: ps, b :: bs => (if b then weight p else 0) + selected weight ps bs
  | _, _ => 0

def ones : List Bool → Nat
  | [] => 0
  | b :: bs => (if b then 1 else 0) + ones bs

theorem ones_le (bs : List Bool) : ones bs ≤ bs.length := by
  induction bs with
  | nil => simp [ones]
  | cons b bs ih => cases b <;> simp [ones] <;> omega

private theorem exact_of_mem {a : Int} {ps : List Pivot} (H : Certified a ps)
    {p : Pivot} (hp : p ∈ ps) : exactLevel a p := by
  induction ps with
  | nil => simp at hp
  | cons q qs ih =>
    rcases List.mem_cons.mp hp with e | h
    · subst p; exact H.1
    · exact ih H.2.2 h

private theorem next_dvd {p q : Pivot} (h : p.level < q.level) : scale p * 2 ∣ scale q := by
  refine ⟨(2 : Int) ^ (q.level - (p.level + 1)), ?_⟩
  have e : q.level = p.level + 1 + (q.level - (p.level + 1)) := by omega
  calc scale q = (2 : Int) ^ (p.level + 1 + (q.level - (p.level + 1))) := congrArg (fun n => (2 : Int)^n) e
       _ = scale p * 2 * 2^(q.level-(p.level+1)) := by rw [Int.pow_add, Int.pow_succ]; rfl

private theorem selected_dvd {α : Type} {z : Int} {f : α → Int} (ps : List α) (bs : List Bool)
    (H : ∀ p ∈ ps, z ∣ f p) : z ∣ selected f ps bs := by
  induction ps generalizing bs with
  | nil => simp [selected]
  | cons p ps ih =>
    cases bs with
    | nil => simp [selected]
    | cons b bs =>
      have ht := ih bs (fun q h => H q (List.mem_cons_of_mem _ h))
      cases b with
      | false => simpa [selected] using ht
      | true => simpa [selected] using Int.dvd_add (H p (by simp)) ht

/-- The residual for the tail must vanish modulo twice the current unit. -/
theorem tail_zero (a : Int) (p : Pivot) (ps : List Pivot) (bs : List Bool)
    (H : Certified a (p :: ps)) :
    selected (fun q => q.weight-a) ps bs % (scale p * 2) = 0 := by
  apply Int.emod_eq_zero_of_dvd
  apply selected_dvd
  intro q hq
  exact Int.dvd_trans (next_dvd (H.2.1 q hq))
    (Int.dvd_of_emod_eq_zero (exact_of_mem H.2.2 hq).1)

/-- Nonzero parity is read by residue modulo twice the unit. -/
def decodeResidual (a : Int) : List Pivot → Int → Option (List Bool)
  | [], r => if r = 0 then some [] else none
  | p :: ps, r =>
    let s := r % (scale p * 2)
    if s = 0 then (decodeResidual a ps r).map (false :: ·)
    else if s = scale p then (decodeResidual a ps (r-(p.weight-a))).map (true :: ·)
    else none

theorem decodeResidual_complete (a : Int) (ps : List Pivot) (bs : List Bool)
    (H : Certified a ps) (hlen : bs.length = ps.length) :
    decodeResidual a ps (selected (fun p => p.weight-a) ps bs) = some bs := by
  induction ps generalizing bs with
  | nil => cases bs <;> simp_all [selected, decodeResidual]
  | cons p ps ih =>
    cases bs with
    | nil => simp at hlen
    | cons b bs =>
      have hl : bs.length = ps.length := by simpa using hlen
      have htail := tail_zero a p ps bs H
      have hi := ih bs H.2.2 hl
      cases b with
      | false => simpa [selected, decodeResidual, htail] using congrArg (Option.map (false :: ·)) hi
      | true =>
        let t := selected (fun q => q.weight-a) ps bs
        have hmod : (p.weight - a + t) % (scale p * 2) = scale p := by
          rw [Int.add_emod, H.1.2, show t % (scale p * 2) = 0 from htail, Int.add_zero]
          have hp := scale_pos p
          apply Int.emod_eq_of_lt <;> omega
        have hn : scale p ≠ 0 := by have hp := scale_pos p; omega
        have hc : p.weight-a+t-(p.weight-a) = t := by omega
        change (if (p.weight-a+t)%(scale p*2) = 0 then _ else if (p.weight-a+t)%(scale p*2) = scale p then _ else _) = _
        simp only [hmod, hn, ↓reduceIte]
        change (decodeResidual a ps (p.weight-a+t-(p.weight-a))).map (true :: ·) = some (true :: bs)
        rw [hc, show decodeResidual a ps t = some bs from hi]; rfl

private theorem recenter (a : Int) (ps : List Pivot) (bs : List Bool)
    (hl : bs.length = ps.length) :
    selected Pivot.weight ps bs = selected (fun p => p.weight-a) ps bs + (ones bs : Int)*a := by
  induction ps generalizing bs with
  | nil => cases bs <;> simp_all [selected,ones]
  | cons p ps ih =>
    cases bs with
    | nil => simp at hl
    | cons b bs =>
      have hx := ih bs (by simpa using hl)
      cases b <;> simp [selected, ones, Int.add_mul] <;> omega

structure Word where
  outside : List Bool
  inside : List Bool
  deriving DecidableEq, Repr

structure Address where
  outside : List Bool
  count : Nat
  deriving DecidableEq, Repr

def addressOf (w : Word) : Address := ⟨w.outside, ones w.inside⟩

def total (outside : List Int) (ps : List Pivot) (w : Word) : Int :=
  selected id outside w.outside + selected Pivot.weight ps w.inside

def Fits (outside : List Int) (ps : List Pivot) (target : Int) (excluded : Option Word)
    (w : Word) : Prop := w.outside.length = outside.length ∧ w.inside.length = ps.length ∧
      total outside ps w = target ∧ excluded ≠ some w

instance (o : List Int) (p : List Pivot) (t : Int) (e : Option Word) (w : Word) :
    Decidable (Fits o p t e w) := by unfold Fits; infer_instance

/-- The executable wrapper checks dimensions, true cardinality, original
sum, and the excluded full word. It may be used even on an invalid certificate. -/
def decode (a : Int) (outside : List Int) (ps : List Pivot) (target : Int)
    (excluded : Option Word) (addr : Address) : Option Word := do
  let r := target - selected id outside addr.outside - (addr.count : Int)*a
  let bs ← decodeResidual a ps r
  let w : Word := ⟨addr.outside, bs⟩
  if addressOf w = addr ∧ Fits outside ps target excluded w then some w else none

theorem decode_sound (a : Int) (o : List Int) (ps : List Pivot) (t : Int) (e : Option Word)
    (addr : Address) (w : Word) (h : decode a o ps t e addr = some w) :
    addressOf w = addr ∧ Fits o ps t e w := by
  unfold decode at h
  cases hc : decodeResidual a ps (t-selected id o addr.outside-(addr.count : Int)*a) with
  | none => simp [hc] at h
  | some bs =>
    simp [hc] at h
    exact h.2 ▸ h.1

theorem decode_complete (a : Int) (o : List Int) (ps : List Pivot) (t : Int) (e : Option Word)
    (w : Word) (H : Certified a ps) (F : Fits o ps t e w) :
    decode a o ps t e (addressOf w) = some w := by
  obtain ⟨wo, wi⟩ := w
  obtain ⟨ho,hi,hs,he⟩ := F
  change selected id o wo + selected Pivot.weight ps wi = t at hs
  have ha := recenter a ps wi hi
  have hr : t-selected id o wo-(ones wi : Int)*a = selected (fun p => p.weight-a) ps wi := by omega
  have hc := decodeResidual_complete a ps wi H hi
  simp [decode, addressOf, hr, hc, Fits, total, ho, hi, hs, he]

theorem decode_iff (a : Int) (o : List Int) (ps : List Pivot) (t : Int) (e : Option Word)
    (addr : Address) (w : Word) (H : Certified a ps) :
    decode a o ps t e addr = some w ↔ addressOf w = addr ∧ Fits o ps t e w := by
  constructor
  · exact decode_sound a o ps t e addr w
  · rintro ⟨rfl,h⟩; exact decode_complete a o ps t e w H h

/-- The residue certificate is equivalent to a signed odd multiple of the
specified power of two, including when the odd factor is negative. -/
theorem exactLevel_iff_odd (a : Int) (p : Pivot) : exactLevel a p ↔
    ∃ z : Int, p.weight - a = scale p * (2*z+1) := by
  constructor
  · intro h
    let d := p.weight-a
    let u := scale p
    refine ⟨d/(u*2), ?_⟩
    have he := Int.emod_add_mul_ediv d (u*2)
    rw [show d%(u*2) = u from h.2] at he
    change d = u * (2 * (d / (u*2)) + 1)
    rw [Int.mul_add, Int.mul_one, ← Int.mul_assoc]
    omega
  · rintro ⟨z,h⟩
    constructor
    · exact Int.emod_eq_zero_of_dvd ⟨_,h⟩
    · rw [h, Int.mul_emod_mul_of_pos _ _ (scale_pos p)]
      have hm : (2*z+1)%2 = 1 := by omega
      rw [hm,Int.mul_one]

/-- Compute the finite valuation of one candidate; a zero difference has none. -/
def pivotAt (a w : Int) : Option Pivot :=
  if w = a then none else some ⟨w, (w-a).trailingZeros⟩

theorem pivotAt_exact {a w : Int} {p : Pivot} (h : pivotAt a w = some p) :
    p.weight = w ∧ exactLevel a p := by
  unfold pivotAt at h
  split at h
  · contradiction
  next hn =>
    cases h
    constructor
    · rfl
    apply (exactLevel_iff_odd _ _).2
    let d := w-a
    let u : Int := 2^d.trailingZeros
    have hd : d ≠ 0 := by dsimp [d]; omega
    have hm : d % u = 0 := Int.emod_eq_zero_of_dvd (Int.two_pow_trailingZeros_dvd hd)
    have odd := Int.shiftRight_trailingZeros_mod_two hd
    rw [Int.shiftRight_eq_div_pow] at odd
    have ho : (d/u)%2 = 1 := by simpa [u] using odd
    have hq := Int.emod_add_mul_ediv (d/u) 2
    rw [ho] at hq
    refine ⟨(d/u)/2, ?_⟩
    change d = u * (2 * ((d / u) / 2) + 1)
    have he : 2*((d/u)/2)+1 = d/u := by omega
    rw [he, Int.mul_ediv_cancel_of_emod_eq_zero hm]

/-- Replacing an arbitrary offset by a higher-valuation input anchor
preserves every lower centered valuation. -/
theorem reanchor_level (a : Int) (p top : Pivot) (hp : exactLevel a p)
    (ht : exactLevel a top) (hlt : p.level < top.level) : exactLevel top.weight p := by
  have hd := Int.dvd_trans (next_dvd hlt) (Int.dvd_of_emod_eq_zero ht.1)
  have hsmall := Int.dvd_trans (Int.dvd_mul_right (scale p) 2) hd
  have e : p.weight-top.weight = (p.weight-a) - (top.weight-a) := by omega
  constructor
  · rw [e]; exact Int.emod_eq_zero_of_dvd (Int.dvd_sub (Int.dvd_of_emod_eq_zero hp.1) hsmall)
  · rw [e, Int.sub_emod, hp.2, Int.emod_eq_zero_of_dvd hd, Int.sub_zero]
    have hs := scale_pos p
    apply Int.emod_eq_of_lt <;> omega

theorem reanchor_certificate (a : Int) (ps : List Pivot) (top : Pivot)
    (hc : Certified a ps) (ht : exactLevel a top) (hl : ∀ p ∈ ps, p.level < top.level) :
    Certified top.weight ps := by
  induction ps with
  | nil => trivial
  | cons p ps ih =>
    exact ⟨reanchor_level a p top hc.1 ht (hl p (by simp)), hc.2.1,
      ih hc.2.2 (fun q hq => hl q (List.mem_cons_of_mem _ hq))⟩

/-- Explicit addresses give one outside bit per unselected coordinate and
one of `h+1` cardinalities. -/
def prepend (b : Bool) (a : Address) : Address := ⟨b::a.outside, a.count⟩

def addresses : Nat → Nat → List Address
  | 0, h => (List.range (h+1)).map (fun k => ⟨[],k⟩)
  | n+1, h => (addresses n h).map (prepend false) ++ (addresses n h).map (prepend true)

theorem addresses_length (n h : Nat) : (addresses n h).length = (h+1)*2^n := by
  induction n with
  | zero => simp [addresses]
  | succ n ih =>
    simp only [addresses, List.length_append, List.length_map, ih, Nat.pow_succ]
    rw [← Nat.mul_assoc]; omega

theorem addressOf_mem (w : Word) (h : Nat) (hw : w.inside.length ≤ h) :
    addressOf w ∈ addresses w.outside.length h := by
  obtain ⟨o,i⟩ := w
  change i.length ≤ h at hw
  induction o with
  | nil =>
    apply List.mem_map.mpr
    exact ⟨ones i,List.mem_range.mpr (by have := ones_le i; omega),rfl⟩
  | cons b bs ih =>
    cases b with
    | false =>
      apply List.mem_append.mpr; left
      exact List.mem_map.mpr ⟨_,ih,rfl⟩
    | true =>
      apply List.mem_append.mpr; right
      exact List.mem_map.mpr ⟨_,ih,rfl⟩

/-- Each actual non-excluded exact witness is returned at an enumerated address. -/
theorem witness_covered (a : Int) (o : List Int) (ps : List Pivot) (t : Int) (e : Option Word)
    (w : Word) (H : Certified a ps) (hw : Fits o ps t e w) :
    ∃ addr ∈ addresses o.length ps.length, decode a o ps t e addr = some w := by
  refine ⟨addressOf w, ?_, decode_complete a o ps t e w H hw⟩
  rw [← hw.1]; exact addressOf_mem w _ (by exact Nat.le_of_eq hw.2.1)

/-- Positive raw weights may yield negative coefficients at the anchor. -/
example : checkCertificate 10 [⟨7,0⟩,⟨12,1⟩,⟨2,3⟩] = true := by decide
example : checkCertificate 10 [⟨12,0⟩] = false := by decide
example : pivotAt 10 2 = some ⟨2,3⟩ := by decide
example : decode 10 [5] [⟨7,0⟩,⟨12,1⟩,⟨2,3⟩] 14 none ⟨[true],2⟩ =
    some ⟨[true],[true,false,true]⟩ := by decide
example : decode 10 [5] [⟨7,0⟩,⟨12,1⟩,⟨2,3⟩] 14
    (some ⟨[true],[true,false,true]⟩) ⟨[true],2⟩ = none := by decide

end PESSProof.Affine
