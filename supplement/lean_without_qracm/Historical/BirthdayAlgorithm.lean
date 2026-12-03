module

public import Historical.BirthdayBudget

@[expose] public section

/-! A fixed trial for a dense *integer* instance. Sample one block exponent
uniformly before sampling its dictionary, padded target, and two address
sequences. The tier exists only inside the success proof. -/
namespace PESS.PaperBirthday

open scoped BigOperators
open DenseBin PrimeHash

noncomputable section

/-- Interface for a single compressed-address dictionary. -/
structure DensePlan (W : Type) where
  Table : Type
  Target : Type
  Address : Type
  tables : Fintype Table
  targets : Fintype Target
  addresses : Fintype Address
  targetNonempty : Nonempty Target
  addressNonempty : Nonempty Address
  targetDec : DecidableEq Target
  addressDec : DecidableEq Address
  tableLaw : @Law Table tables
  early : Table → Option (W × W)
  label : Table → Int → Target
  decode : Table → Target → Address → Option W

namespace DensePlan
variable {W : Type}
instance (B : DensePlan W) : Fintype B.Table := B.tables
instance (B : DensePlan W) : Fintype B.Target := B.targets
instance (B : DensePlan W) : Fintype B.Address := B.addresses
instance (B : DensePlan W) : Nonempty B.Target := B.targetNonempty
instance (B : DensePlan W) : Nonempty B.Address := B.addressNonempty
instance (B : DensePlan W) : DecidableEq B.Target := B.targetDec
instance (B : DensePlan W) : DecidableEq B.Address := B.addressDec

abbrev History (B : DensePlan W) (k : ℕ) :=
  (B.Table × B.Target) × ((Fin k → B.Address) × (Fin k → B.Address))

def trialLaw (B : DensePlan W) (k : ℕ) : Law (B.History k) :=
  HashMoments.withUniformLabel (HashMoments.withUniformLabel B.tableLaw)

def run [DecidableEq W] (B : DensePlan W) (k : ℕ) (key : W → Int)
    (h : B.History k) : Option (W × W) :=
  (B.early h.1.1).orElse (fun _ => findWitnessPair key (decodedTapes (B.decode h.1.1 h.1.2) h.2))

def valid [DecidableEq W] (B : DensePlan W) (k : ℕ) (key : W → Int) (h : B.History k) : Prop :=
  ∃ z, B.run k key h = some z ∧ z.1 ≠ z.2 ∧ key z.1 = key z.2

def validIn [DecidableEq W] (B : DensePlan W) (domain : Finset W) (k : ℕ) (key : W → Int)
    (h : B.History k) : Prop :=
  ∃ z, B.run k key h = some z ∧ z.1 ∈ domain ∧ z.2 ∈ domain ∧ z.1 ≠ z.2 ∧ key z.1 = key z.2

theorem run_members [DecidableEq W] (B : DensePlan W) (domain : Finset W) (k : ℕ) (key : W → Int)
    (earlyIn : ∀ w z, B.early w = some z → z.1 ∈ domain ∧ z.2 ∈ domain)
    (decodeIn : ∀ w t a x, B.decode w t a = some x → x ∈ domain)
    (h : B.History k) (z : W × W) (ok : B.run k key h = some z) :
    z.1 ∈ domain ∧ z.2 ∈ domain := by
  cases he : B.early h.1.1 with
  | some y =>
    have hz : y=z := by simpa [run,he] using ok
    exact hz ▸ earlyIn _ _ he
  | none =>
    have hz : findWitnessPair key (decodedTapes (B.decode h.1.1 h.1.2) h.2) = some z := by
      simpa [run,he] using ok
    obtain ⟨hx,hy,_⟩ := findWitnessPair_sound key _ hz
    obtain ⟨a,_,hd⟩ := List.mem_filterMap.mp hx
    obtain ⟨b,_,hb⟩ := List.mem_filterMap.mp hy
    exact ⟨decodeIn _ _ a _ hd,decodeIn _ _ b _ hb⟩

end DensePlan

/-- Distribution of the actual tagged trial when the possible block sizes
have different table, target, or address types. -/
def mixedTrial {H : Type} [Fintype H] (T : H → Type) [∀ i, Fintype (T i)]
    (p : Law H) (s : ∀ i, Law (T i)) : Law (Σ i, T i) where
  weight z := p.weight z.1 * (s z.1).weight z.2
  weight_nonneg z := mul_nonneg (p.weight_nonneg _) ((s z.1).weight_nonneg _)
  weight_sum := by
    rw [Fintype.sum_sigma]
    calc
      _ = ∑ i, p.weight i := by
        apply Finset.sum_congr rfl
        intro i _
        change (∑ y, p.weight i * (s i).weight y) = p.weight i
        rw [← Finset.mul_sum, (s i).weight_sum, mul_one]
      _ = _ := p.weight_sum

theorem mixedTrial_mass {H : Type} [Fintype H] (T : H → Type) [∀ i, Fintype (T i)]
    (p : Law H) (s : ∀ i, Law (T i)) (ev : ∀ i, T i → Prop) :
    (mixedTrial T p s).mass (fun z => ev z.1 z.2) = p.expect (fun i => (s i).mass (ev i)) := by
  classical
  simp only [Law.mass, Law.restricted, Law.expect, mixedTrial, Fintype.sum_sigma, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro i _
  apply Finset.sum_congr rfl
  intro x _
  ring

variable {W : Type} [DecidableEq W]

/-- All probability bounds here concern the same execution. The two
hypotheses `cap₁` and `cap₂` are the squared forms of the two familiar
birthday budget terms. No tier, favorable exponent, or true excess is
an input to the trial. -/
theorem integer_dense_birthday (domain : Finset W) (key : W → Int) (n h₀ Δ k : ℕ)
    (B : Fin (h₀+1) → DensePlan W) (hn : domain.card ≤ 2^n) (hΔ : 0 < Δ)
    (deficit : Δ ≤ domain.card - (domain.image key).card)
    (H c d : ℝ) (hc : 0 < c) (hd : 0 ≤ d)
    (addresses : ∀ i, (Fintype.card (B i).Address : ℝ)*((2^i.val : ℕ):ℝ) ≤ H*domain.card)
    (targets : ∀ i, (Fintype.card (B i).Target : ℝ) ≤ c*((2^i.val : ℕ):ℝ))
    (coverage : ∀ i x, x ∈ domain → (B i).tableLaw.mass
      (fun w => ¬((B i).early w ≠ none ∨ ∃ a, (B i).decode w ((B i).label w (key x)) a = some x))
        ≤ (1:ℝ)/100)
    (earlySound : ∀ i w z, (B i).early w = some z →
      z.1 ∈ domain ∧ z.2 ∈ domain ∧ z.1 ≠ z.2 ∧ key z.1 = key z.2)
    (decodeIn : ∀ i w t a x, (B i).decode w t a = some x → x ∈ domain)
    (hash : ∀ i, ∀ v ∈ domain.image key, ∀ w ∈ domain.image key, v ≠ w →
      (B i).tableLaw.mass (fun x => (B i).label x v = (B i).label x w) ≤ d/((2^i.val:ℕ):ℝ))
    (cap₁ : 100*c*(H*domain.card)^2*(2*((n:ℝ)+1))^2 ≤ (k:ℝ)^2*((2^h₀:ℕ):ℝ)*Δ)
    (cap₂ : 100*c*(H*domain.card)^2*(2*((n:ℝ)+1))^2 ≤ (k:ℝ)^2*(Δ:ℝ)^2) :
    (1/(25*c*(1+d)))/((h₀:ℝ)+1) ≤
      (mixedTrial (fun i => (B i).History k) (uniformLaw (Fin (h₀+1)))
        (fun i => (B i).trialLaw k)).mass (fun h => (B h.1).validIn domain k key h.2) := by
  classical
  obtain ⟨j,m,values,reps,hm,hb,htier,_,own⟩ :=
    integer_tier_representatives domain key n hn (hΔ.trans_le deficit)
  let b := 2^(j:ℕ)
  let i : Fin (h₀+1) := ⟨min h₀ m.log2,by omega⟩
  let K : ℕ := 2^(i:ℕ)
  let t : ℝ := Fintype.card (B i).Target
  let η := d/(K:ℝ)
  have hK : (0:ℝ) < K := by exact_mod_cast (show 0 < K by dsimp [K]; positivity)
  have ht : 0 < t := by dsimp [t]; exact_mod_cast Fintype.card_pos
  have hη : 0 ≤ η := by dsimp [η]; positivity
  have hp := adaptive_block m h₀ hm
  have hKm : K ≤ m := hp.1
  have valMem (v : Fin m) : values v ∈ domain.image key := by
    let l : Fin b := ⟨0,by dsimp [b]; positivity⟩
    exact Finset.mem_image.mpr ⟨_,(own v l).1,(own v l).2⟩
  have budget : (Fintype.card (B i).Address : ℝ)^2 ≤
      ((m:ℝ)*(24/25/t)/2)*((k*(((3*b+3)/4)/2) : ℕ):ℝ)^2 := by
    have step := adaptive_sample_budget
      (m:=(m:ℝ)) (b:=(b:ℝ)) (K:=(K:ℝ)) (K₀:=((2^h₀:ℕ):ℝ)) (Δ:=(Δ:ℝ))
      (H:=H) (M:=(domain.card:ℝ)) (L:=(Fintype.card (B i).Address:ℝ))
      (t:=t) (c:=c) (D:=2*((n:ℝ)+1)) (k:=(k:ℝ)) (a:=((((3*b+3)/4)/2:ℕ):ℝ))
      hK (by exact_mod_cast hm) (by exact_mod_cast (show 1 ≤ b by omega))
      (by exact_mod_cast (show 1 ≤ 2*(n+1) by omega)) (by exact_mod_cast hΔ) (by positivity) ht hc
      (by exact_mod_cast half_width b hb)
      (addresses i) (targets i)
      (by exact_mod_cast deficit.trans htier)
      (hp.2.elim (fun he => Or.inl (by exact_mod_cast he))
        (fun hl => Or.inr (by exact_mod_cast hl.le)))
      cap₁ cap₂
    simpa only [Nat.cast_mul] using step
  have per := coverage_to_collision (B i).tableLaw hm (b:=b) (k:=k) (by omega)
    (fun v l => reps v l) (fun v => (reps v).injective) values values.injective key
    (fun v l => (own v l).2) (B i).early (fun w z hz => (earlySound i w z hz).2.2) (fun w v => (B i).label w (values v))
    (B i).decode (fun v l => by simpa only [(own v l).2] using coverage i _ (own v l).1)
    η hη (fun v w hne => hash i _ (valMem v) _ (valMem w) (fun h => hne (values.injective h))) budget
  have hp' := adaptive_probability (η:=η) hK (show (K:ℝ) ≤ m by exact_mod_cast hKm)
    ht hc hd hη (targets i) (by dsimp [η]; rw [div_mul_cancel₀ _ hK.ne'])
  have raw : 1/(25*c*(1+d)) ≤ ((B i).trialLaw k).mass ((B i).valid k key) := hp'.trans per
  have here : 1/(25*c*(1+d)) ≤ ((B i).trialLaw k).mass ((B i).validIn domain k key) := by
    apply raw.trans
    apply DenseAlgorithmSampling.mass_mono
    rintro h ⟨z,hz,hne,heq⟩
    have hz' := (B i).run_members domain k key
      (fun w z hh => ⟨(earlySound i w z hh).1,(earlySound i w z hh).2.1⟩) (decodeIn i) h z hz
    exact ⟨z,hz,hz'.1,hz'.2,hne,heq⟩
  rw [mixedTrial_mass (fun i => (B i).History k) (uniformLaw (Fin (h₀+1)))
    (fun i => (B i).trialLaw k) (fun i => (B i).validIn domain k key)]
  have hcard : (0:ℝ) < (h₀:ℝ)+1 := by positivity
  let f := fun l : Fin (h₀+1) => ((B l).trialLaw k).mass ((B l).validIn domain k key)
  have sum := Finset.single_le_sum (f:=f)
    (fun z _ => ((B z).trialLaw k).mass_nonneg _) (Finset.mem_univ i)
  have hx : 1/(25*c*(1+d)) ≤ ∑ l, f l := here.trans sum
  calc
    _ ≤ (∑ l, f l)/((h₀:ℝ)+1) := div_le_div_of_nonneg_right hx hcard.le
    _ = _ := by
      simp only [Law.expect, uniformLaw, Fintype.card_fin, Nat.cast_add, Nat.cast_one, ← Finset.mul_sum]
      dsimp only [f]
      ring

end
end PESS.PaperBirthday
