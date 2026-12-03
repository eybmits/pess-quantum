import Historical.PivotLabels
import Historical.Birthday

/-! A pointwise coverage calculation for the *two* truncations of the
compressed dictionary. The load functions count all pivots and all corrections,
including repetitions of a key. The energy is that of the actual radius-d
pivot sums of one specific binary input. -/
namespace PESS.TruncatedLabels
open scoped BigOperators
open PESSProof.Dictionary PESSProof.Integer PaperPivotLabels

def load {W : Type*} {p : ℕ} (words : Finset W) (tag : W → Fin p) (i : Fin p) : ℕ :=
  (words.filter (fun x => tag x = i)).card

def heavy {p : ℕ} (weight : Fin p → ℕ) (scale cutoff : ℕ) :=
  Finset.univ.filter (fun i => cutoff < scale*weight i)

theorem heavy_bound {p : ℕ} (weight : Fin p → ℕ) (scale cutoff : ℕ) :
    (heavy weight scale cutoff).card * cutoff ≤ scale*(∑ i, weight i) := by
  let bad := heavy weight scale cutoff
  calc
    bad.card * cutoff = ∑ _ ∈ bad, cutoff := by simp
    _ ≤ ∑ i ∈ bad, scale*weight i := Finset.sum_le_sum
      (fun i hi => (Finset.mem_filter.mp hi).2.le)
    _ ≤ ∑ i, scale*weight i := Finset.sum_le_sum_of_subset (Finset.subset_univ _)
    _ = _ := (Finset.mul_sum ..).symm

theorem load_sum {W : Type*} {p : ℕ} (words : Finset W) (tag : W → Fin p) :
    ∑ i, load words tag i = words.card := by
  simpa only [load] using (Finset.card_eq_sum_card_fiberwise (f:=tag)
    (s:=words) (t:=Finset.univ) (by simp)).symm

def eligible {p : ℕ} (occ : Finset (Fin p)) (piv corr : Fin p → ℕ) (R w K L : ℕ) :=
  occ \ (heavy piv R (8*w*K) ∪ heavy corr 1 (8*w*L))

theorem survive {p : ℕ} (occ : Finset (Fin p)) (piv corr : Fin p → ℕ) (R w K L : ℕ)
    (hK : 0<K) (hL : 0<L) (hs : R ≤ occ.card*w)
    (pivcap : ∑ i, piv i ≤ K) (corrcap : ∑ i, corr i ≤ R*L) (pp : p ≤ 2*R) :
    p ≤ 4*w*(eligible occ piv corr R w K L).card := by
  let b := heavy piv R (8*w*K)
  let c := heavy corr 1 (8*w*L)
  let g := eligible occ piv corr R w K L
  have bg := heavy_bound piv R (8*w*K)
  have cg := heavy_bound corr 1 (8*w*L)
  have bg' : (8*w*b.card)*K ≤ R*K := by
    calc _ = b.card*(8*w*K) := by ring
         _ ≤ _ := bg.trans (Nat.mul_le_mul_left R pivcap)
  have cg' : (8*w*c.card)*L ≤ R*L := by
    calc _ = c.card*(8*w*L) := by ring
         _ ≤ _ := cg.trans (by simpa using corrcap)
  have hb := Nat.le_of_mul_le_mul_right bg' hK
  have hc := Nat.le_of_mul_le_mul_right cg' hL
  have size := Finset.card_sdiff_add_card_inter occ (b ∪ c)
  have hi := (Finset.card_le_card (Finset.inter_subset_right : occ ∩ (b ∪ c) ⊆ b ∪ c)).trans
    (Finset.card_union_le b c)
  change g.card + (occ ∩ (b∪c)).card = occ.card at size
  have hg : occ.card ≤ g.card + b.card + c.card := by omega
  have hw := Nat.mul_le_mul_right (8*w) hg
  change p ≤ 4*w*g.card
  nlinarith only [hw,hs,hb,hc,pp]

def labels (v : Finset ℤ) (p : ℕ) (hp : 0<p) :=
  v.image (PrimeHash.residueLabel p p hp le_rfl)

theorem label_count (v : Finset ℤ) (p : ℕ) (hp : 0<p) : (labels v p hp).card =
    (v.image (fun u => u%(p:ℤ))).card := by
  let cast (i : Fin p) : ℤ := (i.val:ℤ)
  have inj : Function.Injective cast := by
    intro i j h; apply Fin.ext; dsimp [cast] at h; exact_mod_cast h
  have eq : (labels v p hp).image cast = v.image (fun u => u%(p:ℤ)) := by
    unfold labels
    rw [Finset.image_image]
    apply Finset.image_congr
    intro u hu
    exact Int.toNat_of_nonneg (Int.emod_nonneg _ (by exact_mod_cast hp.ne'))
  rw [← eq,Finset.card_image_of_injective _ inj]

/-- After the short-relation test, low energy of the *actual* Hamming-sphere
pivots implies many surviving uniform labels, even when both truncations
depend on the same label and target. -/
theorem pointwise {Z : Type*} (ws : List ℕ) (x : List Bool) (d : ℕ)
    (hx : x.length = ws.length) (ok : balancedTest ws d = none)
    (corrections : Finset Z) (corrValue : Z → ℤ) (target : ℤ) (p w L : ℕ)
    (hp : 0<p) (hL : 0<L) (hR : 0<x.length.choose d) (hpR : p ≤ 2*x.length.choose d)
    (hZ : corrections.card ≤ x.length.choose d * L)
    (henergy : PaperPrimeLabels.energy (values ws x d) p ≤ w*x.length.choose d) :
    let R := x.length.choose d
    let pivots := (masks ws.length).toFinset
    let tag := PrimeHash.residueLabel p p hp le_rfl
    let piv := load pivots (fun u => tag (selectedSum ws u))
    let corr := load corrections (fun z => tag (target-corrValue z))
    p ≤ 4*w*(eligible (labels (values ws x d) p hp) piv corr R w pivots.card L).card := by
  dsimp only
  have occ := PaperPrimeLabels.occupancy (values ws x d) p
  rw [card_eq ws x d hx ok,← label_count _ _ hp] at occ
  have bound := Nat.mul_le_mul_left (labels (values ws x d) p hp).card henergy
  have H : (x.length.choose d)*(x.length.choose d) ≤
      ((labels (values ws x d) p hp).card*w)*(x.length.choose d) := by
    simpa only [pow_two,Nat.mul_assoc] using occ.trans bound
  have hP : 0 < (masks ws.length).toFinset.card := by
    rw [List.toFinset_card_of_nodup (masks_nodup _), masks_length]; positivity
  apply survive _ _ _ _ _ _ _ hP hL (Nat.le_of_mul_le_mul_right H hR) _ _ hpR
  · exact (load_sum ..).le
  · exact (load_sum ..).le.trans hZ

/-- Amplification by independent uniform label draws. An explicit 4000w draws
suffice for 1000/1001 probability with this elementary occupancy bound. -/
theorem draw_labels {p : ℕ} [NeZero p] (good : Finset (Fin p)) (w : ℕ)
    (h : p ≤ 4*w*good.card) :
    (1000:ℝ)/1001 ≤ PaperBirthday.freq (PaperBirthday.seen (4000*w) good) := by
  have hp : 0 < p := NeZero.pos p
  have pp : (0:ℝ) < p := by exact_mod_cast hp
  have H : (p:ℝ) ≤ 4*(w:ℝ)*good.card := by exact_mod_cast h
  have eq : PaperBirthday.freq good = (good.card:ℝ)/p := by simp [PaperBirthday.freq]
  have scale : (1000:ℝ) ≤ ((4000*w:ℕ):ℝ)*PaperBirthday.freq good := by
    rw [eq]; push_cast
    rw [← mul_div_assoc]
    apply (le_div_iff₀ pp).mpr
    linarith
  have bound := PaperBirthday.occupancy_lower (PaperBirthday.freq good)
    (PaperBirthday.freq_nonneg _) (PaperBirthday.freq_le_one _) (4000*w)
  rw [PaperBirthday.seen_freq]
  apply le_trans _ bound
  apply (le_div_iff₀ (by positivity)).mpr
  linarith
end PESS.TruncatedLabels
