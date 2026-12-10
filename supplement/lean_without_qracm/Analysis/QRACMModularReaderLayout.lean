import Analysis.QRACMRecovery
import Analysis.QRACMConcreteTable
import Analysis.QRACMConcretePayload

/-! The first-prime table of measured modular recovery is exactly the
primary table of the shared word reader. Its secondary address is fixed at
zero. Both table settings and addresses here have explicit binary values. -/
namespace PESS.QRACMModularReaderLayout
open QRACMConcreteTable QRACMConcretePayload ResidueFamily PivotAccess
open PESSProof.Dictionary WindowCappedPivot
noncomputable section
set_option maxHeartbeats 1500000
set_option maxRecDepth 3500

variable (ws os : List ℕ) (d : ℕ) (hd : d≤ws.length) (ok : balancedTest ws d=none)
abbrev C := ConcreteDictionary.make ws os d hd ok
abbrev seed := WindowCappedPivot.Settings ws d
variable (q : ℕ) [NeZero q]
abbrev domain := QRACMRecovery.Addresses ws os d q (SmallSchedule.w ws d) (4000*SmallSchedule.w ws d)
abbrev slots := (C ws os d hd ok).labels*(C ws os d hd ok).corrections

def complete (z : seed ws d) : (C ws os d hd ok).Settings :=
  ⟨z,2,by
    let B := ConcreteDictionary.otherScale ws.length d
    have pos : 0<B := Nat.div_pos (Nat.choose_le_two_pow ws.length d) (Nat.choose_pos hd)
    exact (ConcretePrimes.mem B 2).mpr ⟨by simpa using Nat.pow_le_pow_right (by decide : 0<2) (Nat.size_pos.mpr pos),Nat.prime_two⟩⟩

def addr (a : domain ws os d q) : Address (C ws os d hd ok) :=
  (C ws os d hd ok).coordinates (a.2,⟨0,(C ws os d hd ok).Tpos⟩)

def rank := (Equiv.prodCongr (Equiv.refl (Fin ((ws.sum+os.sum)/q+1)))
    (finProdFinEquiv : (Fin (4000*SmallSchedule.w ws d) × Fin (correctionCap d os.length (SmallSchedule.w ws d))) ≃ _)).trans finProdFinEquiv

omit [NeZero q] in
theorem positions (a : domain ws os d q) :
    let N := slots ws os d hd ok
    let i := (rank ws os d q a).val
    i/N=a.1.val ∧ (i%N)*(C ws os d hd ok).T=(addr ws os d hd ok q a).val := by
  intro N i
  have pos : 0<N := by
    have h := (C ws os d hd ok).wpos
    dsimp only [N,slots,Parameters.labels,Parameters.corrections,correctionCap]
    positivity
  let off := (finProdFinEquiv a.2).val
  have below : off<N := (finProdFinEquiv a.2).isLt
  have rep : i=off+N*a.1.val := by simp only [i,rank,Equiv.trans_apply,Equiv.prodCongr_apply,finProdFinEquiv_apply_val]; rfl
  rw [rep,Nat.add_mul_div_left _ _ pos,Nat.div_eq_of_lt below,zero_add,Nat.add_mul_mod_self_left,Nat.mod_eq_of_lt below]
  refine ⟨rfl,?_⟩
  change off*(C ws os d hd ok).T = 0 + (C ws os d hd ok).T*off
  rw [Nat.zero_add,Nat.mul_comm]

def wordRank (x : QRACMRecovery.Input ws os) : QRACMConcreteTable.Input ws os :=
  ⟨PaddedDense.code (x.1.val++x.2.val),
    (PaddedDense.code_lt _).trans_le (Nat.pow_le_pow_right (by decide) (by simp [x.1.property,x.2.property]))⟩

theorem wordRank_inj : Function.Injective (wordRank ws os) := by
  intro x y he
  have E := congrArg (PaddedDense.digits (ws.length+os.length)) (congrArg Fin.val he)
  change PaddedDense.digits _ (PaddedDense.code (x.1.val++x.2.val))=
    PaddedDense.digits _ (PaddedDense.code (y.1.val++y.2.val)) at E
  have digits (z : QRACMRecovery.Input ws os) : PaddedDense.digits (ws.length+os.length)
    (PaddedDense.code (z.1.val++z.2.val))=z.1.val++z.2.val := by
    simpa only [List.length_append,z.1.property,z.2.property] using PaddedDense.digits_code (z.1.val++z.2.val)
  rw [digits,digits] at E
  apply Prod.ext
  · exact Subtype.ext (by simpa only [List.take_left' x.1.property,List.take_left' y.1.property] using congrArg (List.take ws.length) E)
  · exact Subtype.ext (by simpa only [List.drop_left' x.1.property,List.drop_left' y.1.property] using congrArg (List.drop ws.length) E)

omit [NeZero q] in
/-- Agreement on every legal lift, even when it exceeds all attainable sums. -/
theorem reader (z : seed ws d) (v : ℕ) (a : domain ws os d q) :
    let c := C ws os d hd ok
    letI := c.modulusNe z
    QRACMConcreteTable.readExact c (complete ws os d hd ok z) (v+q*a.1.val:ℕ)
      (addr ws os d hd ok q a) =
      (QRACMRecovery.reader ws os d q (c.firstTable z) v a).map (wordRank ws os) := by
  intro c
  let _ := c.modulusNe z
  unfold readExact QRACMRecovery.reader
  simp only [c,addr,Equiv.symm_apply_apply,complete]
  let o := read (c.firstTable z) ws os c.corrections ((v+q*a.1.val:ℕ):ℤ) a.2.1.val a.2.2.val
  change o.bind (encode ws os) = (o.bind (QRACMRecovery.pack ws os)).map (wordRank ws os)
  cases E : o with
  | none => rfl
  | some xy =>
    obtain ⟨hx,hy,_⟩ := read_sound _ _ _ _ _ _ _ E
    have h : (merge xy).length=ws.length+os.length := by simp [merge,hx,hy]
    simp only [Option.bind_some,encode,dite_eq_left h,QRACMRecovery.pack,dite_eq_left (And.intro hx hy),Option.map_some]
    rfl

end
end PESS.QRACMModularReaderLayout
