module

public import Historical.BirthdayAlgorithm

@[expose] public section

/-! The probability interface for actual two-prime representation dictionaries.
All retained labels are drawn after their first prime. The independent second
prime and padded target retain the double-prime collision bound. -/
namespace PESS.PaperBirthday

open scoped BigOperators
open DenseBin PrimeHash

noncomputable section

variable {H R : Type} [Fintype H] [Fintype R] [Nonempty R]

/-- Marginalizing out an arbitrary first-stage procedure does not change the
joint law of the first prime and the fresh second prime. -/
theorem forget_intermediate (T : H → Type) [∀ i, Fintype (T i)]
    (p : Law H) (s : ∀ i, Law (T i)) (ev : H → R → Prop) :
    (HashMoments.withUniformLabel (T:=R) (mixedTrial T p s)).mass
      (fun z => ev z.1.1 z.2) =
    (HashMoments.withUniformLabel (T:=R) p).mass (fun z => ev z.1 z.2) := by
  rw [joint_mass (mixedTrial T p s) (fun x t => ev x.1 t), joint_mass p ev]
  unfold Law.expect
  simp only [mixedTrial,Fintype.sum_sigma]
  apply Finset.sum_congr rfl
  intro h _
  change (∑ y, p.weight h * (s h).weight y * (uniformLaw R).mass (ev h)) = _
  rw [← Finset.sum_mul,← Finset.mul_sum,(s h).weight_sum,mul_one]

theorem uniform_with_label_eq {H : Type} [Fintype H] [Nonempty H] :
    HashMoments.withUniformLabel (T:=R) (uniformLaw H) = uniformLaw (H × R) := by
  have extLaw {X : Type} [Fintype X] (p q : Law X) (he : p.weight = q.weight) : p = q := by
    cases p; cases q; simp_all
  apply extLaw
  funext x
  simp only [HashMoments.withUniformLabel, uniformLaw, Fintype.card_prod, Nat.cast_mul]
  ring

abbrev FirstDraw (P : Finset ℕ) (s : ℕ) := Σ p : P, Fin s → Fin p.val
abbrev PrimeSettings (P R : Finset ℕ) (s : ℕ) := FirstDraw P s × R

def firstPrimeLaw (P : Finset ℕ) [Nonempty P] (prime : ∀ p ∈ P, p.Prime) (s : ℕ) :
    Law (FirstDraw P s) :=
  mixedTrial (fun p : P => Fin s → Fin p.val) (uniformLaw P) (fun p =>
    letI : NeZero p.val := ⟨(prime p.val p.property).ne_zero⟩
    uniformLaw _)

def primeTableLaw (P R : Finset ℕ) [Nonempty P] [Nonempty R]
    (prime : ∀ p ∈ P, p.Prime) (s : ℕ) : Law (PrimeSettings P R s) :=
  HashMoments.withUniformLabel (firstPrimeLaw P prime s)

def productLabel {P R : Finset ℕ} {s cap : ℕ} (hp : ∀ p ∈ P, p.Prime) (hr : ∀ r ∈ R, r.Prime)
    (maxQ : ∀ p ∈ P, ∀ r ∈ R, p*r ≤ cap) (z : PrimeSettings P R s) (v : ℤ) : Fin cap :=
  residueLabel (z.1.1.val*z.2.val) cap
    (Nat.mul_pos (hp _ z.1.1.property).pos (hr _ z.2.property).pos)
    (maxQ _ z.1.1.property _ z.2.property) v

/-- Collision bound for the actual table settings, including the entire
first-label tape, and the integer key reduced modulo the product. -/
theorem product_hash {P R : Finset ℕ} [Nonempty P] [Nonempty R] {s cap L : ℕ}
    (hp : ∀ p ∈ P, p.Prime) (hr : ∀ r ∈ R, r.Prime)
    (maxQ : ∀ p ∈ P, ∀ r ∈ R, p*r ≤ cap) {v w : ℤ} (hne : v ≠ w)
    (len : (w-v).natAbs < 2^L) :
    (primeTableLaw P R hp s).mass (fun z => productLabel hp hr maxQ z v = productLabel hp hr maxQ z w)
      ≤ ((L:ℝ)/P.card)*((L:ℝ)/R.card) := by
  simp only [productLabel, residueLabel_eq_iff]
  unfold primeTableLaw firstPrimeLaw
  rw [forget_intermediate (fun p : P => Fin s → Fin p.val) (uniformLaw P) _
    (fun (p : P) (r : R) => v % ((p.val*r.val:ℕ):ℤ) = w % ((p.val*r.val:ℕ):ℤ)),
    uniform_with_label_eq]
  exact double_prime_collision P R hp hr hne len

/-- Instantiate the table and hash components of the dense procedure with
actual prime choices and label tapes; only the decoder and early answer
are provided by the representation data structure. -/
def primePlan {W : Type} (P R : Finset ℕ) [Nonempty P] [Nonempty R]
    (hp : ∀ p ∈ P, p.Prime) (hr : ∀ r ∈ R, r.Prime)
    (s cap L : ℕ) [NeZero cap] [NeZero L] (maxQ : ∀ p ∈ P, ∀ r ∈ R, p*r ≤ cap)
    (early : PrimeSettings P R s → Option (W×W))
    (decode : PrimeSettings P R s → Fin cap → Fin L → Option W) : DensePlan W where
  Table := PrimeSettings P R s
  Target := Fin cap
  Address := Fin L
  tables := inferInstance
  targets := inferInstance
  addresses := inferInstance
  targetNonempty := inferInstance
  addressNonempty := inferInstance
  targetDec := inferInstance
  addressDec := inferInstance
  tableLaw := primeTableLaw P R hp s
  early := early
  label := productLabel hp hr maxQ
  decode := decode

end
end PESS.PaperBirthday
