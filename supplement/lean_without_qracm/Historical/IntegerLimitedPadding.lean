import Historical.IntegerLimitedMean

/-! Equalize the number of address draws between block sizes. Independent
uniform padding leaves exactly one enabled copy of each genuine address. -/
namespace PESS.IntegerLimitedPadding
open DenseBin PaperBirthday IntegerLimitedMean
open scoped BigOperators
noncomputable section
open Classical
variable {W : Type}

/-- Padding is an ordinary extra address coordinate. A nonzero coordinate
can be rejected before touching the dictionary. -/
abbrev plan (B : DensePlan W) (s : ℕ) : DensePlan W where
  Table := B.Table
  Target := B.Target
  Address := B.Address × Fin (2^s)
  tables := B.tables
  targets := B.targets
  addresses := inferInstance
  targetNonempty := inferInstance
  addressNonempty := inferInstance
  targetDec := inferInstance
  addressDec := inferInstance
  tableLaw := B.tableLaw
  early := B.early
  label := B.label
  decode := fun t v u => if u.2 = 0 then B.decode t v u.1 else none

theorem address_count (B : DensePlan W) (s : ℕ) :
    Fintype.card (plan B s).Address = Fintype.card B.Address * 2^s := by
  change Fintype.card (_ × Fin (2^s))=_
  simp

theorem witness (B : DensePlan W) (s : ℕ) (t : B.Table) (v : B.Target) (x : W) :
    (∃ u, (plan B s).decode t v u=some x) ↔ (∃ a, B.decode t v a=some x) := by
  constructor
  · rintro ⟨⟨a,i⟩,yes⟩
    by_cases z : i=0
    · exact ⟨a,by simpa [plan,z] using yes⟩
    · simp [z] at yes
  · rintro ⟨a,yes⟩
    exact ⟨(a,0),by simpa [plan] using yes⟩

theorem valid_pairs_count (B : DensePlan W) (s : ℕ) (t : B.Table) :
    (validPairs (plan B s) t).card=(validPairs B t).card := by
  let lift : B.Target × B.Address ↪ B.Target × (B.Address × Fin (2^s)) :=
    ⟨fun p => (p.1,(p.2,0)),fun a b eq => by
      exact congrArg (fun z : B.Target × (B.Address × Fin (2^s)) => (z.1,z.2.1)) eq⟩
  have eq : validPairs (plan B s) t = (validPairs B t).map lift := by
    ext u
    obtain ⟨v,a,i⟩ := u
    by_cases z : i=0
    · subst i
      simp only [validPairs,Finset.mem_filter,Finset.mem_univ,true_and,Finset.mem_map]
      change (B.decode t v a).isSome=true ↔ _
      constructor
      · intro yes; exact ⟨(v,a),yes,rfl⟩
      · rintro ⟨⟨w,b⟩,yes,eq⟩
        obtain rfl : w=v := congrArg Prod.fst eq
        obtain rfl : b=a := congrArg (fun z => z.2.1) eq
        exact yes
    · simp only [validPairs,Finset.mem_filter,Finset.mem_univ,true_and,Finset.mem_map]
      rw [ite_eq_right z]
      constructor
      · simp
      · rintro ⟨p,_,eq⟩
        exact False.elim (z ((congrArg (fun z => z.2.2) eq).symm))
  rw [eq,Finset.card_map]

theorem frequency_scale (B : DensePlan W) (s : ℕ) (t : B.Table) :
    frequency (plan B s) t = frequency B t / (2:ℝ)^s := by
  rw [frequency_count (plan B s) t,frequency_count B t,valid_pairs_count]
  change (if (B.early t).isSome then 0 else _) = _
  split
  next _ => simp
  next h =>
    simp only [Fintype.card_prod,Fintype.card_fin,
      Nat.cast_mul,Nat.cast_pow,Nat.cast_ofNat]
    change _ / ((Fintype.card B.Target:ℝ)*((Fintype.card B.Address:ℝ)*2^s))=_
    ring
end
end PESS.IntegerLimitedPadding
