import Historical.BirthdayPrimes
import Historical.DictionaryWords
import Historical.DictionarySecondPrime


/-! Literal first-prime label tapes and second-prime thresholds on the same
table law that supplies the birthday scanner. -/
namespace PESS.PaperBirthday

open scoped BigOperators
open DenseBin PrimeHash DictionaryCoverage DictionaryWords PESSProof.Dictionary

noncomputable section

/-- The first draw retains a label whose pivot is on x's sphere and whose
pivot and correction lists both fit in their cutoffs. -/
def firstRetained (ws outside : List ℕ) (x y : List Bool) (d w : ℕ)
    (P : Finset ℕ) (hp : ∀ p ∈ P, p.Prime) (z : FirstDraw P (4000*w)) : Prop :=
  ∃ i, z.2 i ∈ acceptable ws x d (domain ws.length d outside.length) (cost ws outside)
    (fullValue ws outside x y) z.1.val (hp _ z.1.property).pos w (2^d*2^outside.length)

theorem first_retention_law (ws outside : List ℕ) (x y : List Bool) (d w : ℕ)
    (hx : x.length = ws.length) (ok : balancedTest ws d = none)
    (P : Finset ℕ) [Nonempty P] (pr : ∀ p ∈ P, p.Prime)
    (short : ∀ p ∈ P, p ≤ 2*x.length.choose d) (hR : 0 < x.length.choose d)
    (mult : 1000*(P.card + x.length.choose d * ws.sum.size) ≤ w*P.card) :
    (999:ℝ)/1001 ≤ (firstPrimeLaw P pr (4000*w)).mass (firstRetained ws outside x y d w P pr) := by
  classical
  let s := 4000*w
  let f := fun (p : ℕ) => hit ws x d (domain ws.length d outside.length) (cost ws outside)
    (fullValue ws outside x y) p w (2^d*2^outside.length)
  have nonempty : P.Nonempty := Finset.nonempty_coe_sort.mp inferInstance
  have H : (999:ℝ)/1001 ≤ (∑ p ∈ P, f p)/P.card := word_retention ws outside x y d w hx ok
    P nonempty pr short hR mult
  let tape := fun p : P => Fin s → Fin p.val
  let lookup := fun (p : P) => acceptable ws x d (domain ws.length d outside.length)
    (cost ws outside) (fullValue ws outside x y) p.val (pr _ p.property).pos w
    (2^d*2^outside.length)
  let stage := fun p : P =>
    (letI : NeZero p.val := ⟨(pr _ p.property).ne_zero⟩; uniformLaw (tape p))
  have hh (p : P) :
      (stage p).mass (fun t => ∃ i, t i ∈ lookup p) = f p.val := by
    let _ : NeZero p.val := ⟨(pr _ p.property).ne_zero⟩
    have eq : (fun t : tape p => ∃ i, t i ∈ lookup p) = (fun t => t ∈ seen s (lookup p)) := by
      funext t; exact propext (mem_seen s (lookup p) t).symm
    rw [eq]
    change (uniformLaw (tape p)).mass _ = _
    rw [freq_mass]
    dsimp [f,hit]
    rw [dite_eq_left (pr p.val p.property).pos]
  apply H.trans_eq
  change _ = (mixedTrial tape (uniformLaw P) stage).mass
    (fun z => ∃ i, z.2 i ∈ lookup z.1)
  rw [mixedTrial_mass tape (uniformLaw P) stage (fun p t => ∃ i, t i ∈ lookup p)]
  simp only [Law.expect, hh, uniformLaw, Fintype.card_coe, ← Finset.mul_sum, Finset.sum_coe_sort]
  ring

/-- The supplied predicate succeeds whenever an admissible retained pivot
has fewer than T competing entries after the independent prime. The bound
holds on the same full table law as `product_hash`. -/
theorem two_stage_law {P R : Finset ℕ} [Nonempty P] [Nonempty R] {s D T : ℕ}
    (hp : ∀ p ∈ P, p.Prime) (hr : ∀ p ∈ R, p.Prime)
    (first : FirstDraw P s → Prop) (eligible : PrimeSettings P R s → Prop)
    (mass₁ : (999:ℝ)/1001 ≤ (firstPrimeLaw P hp s).mass first)
    (v : FirstDraw P s → ℤ) (others : FirstDraw P s → Finset ℤ) (hT : 0 < T)
    (fresh : ∀ z, first z → v z ∉ others z)
    (bits : ∀ z, first z → ∀ u ∈ others z, (v z-u).natAbs < 2^D)
    (budget : ∀ z, first z → 1000*(others z).card*D ≤ T*R.card)
    (success : ∀ z, first z → ∀ r : R,
      (DictionarySecondPrime.competitors (v z) (others z) r.val).card < T → eligible (z,r)) :
    (99:ℝ)/100 ≤ (primeTableLaw P R hp s).mass eligible := by
  classical
  have nonempty : R.Nonempty := Finset.nonempty_coe_sort.mp inferInstance
  have per (z) (hz : first z) : (999:ℝ)/1000 ≤ (uniformLaw R).mass (fun r => eligible (z,r)) := by
    have hh := DictionarySecondPrime.retention (v z) (others z) (fresh z hz) R nonempty hr
      D T hT (bits z hz) (budget z hz)
    apply hh.trans
    let ev := fun p => (DictionarySecondPrime.competitors (v z) (others z) p).card < T
    have eq : ((R.filter ev).card : ℝ)/R.card = (uniformLaw R).mass (fun r => ev r.val) := by
      simp only [Law.mass,Law.restricted,Law.expect,uniformLaw,Fintype.card_coe,← Finset.mul_sum]
      rw [Finset.sum_coe_sort R (fun r => if ev r then (1:ℝ) else 0),Finset.sum_boole]
      ring
    apply eq.le.trans
    exact DenseAlgorithmSampling.mass_mono (uniformLaw R) _ _ (success z hz)
  have h := conditional_hit (firstPrimeLaw P hp s) first (fun z r => eligible (z,r))
    ((999:ℝ)/1001) ((999:ℝ)/1000) (by norm_num) mass₁ per
  apply le_trans _ h
  norm_num

end
end PESS.PaperBirthday
