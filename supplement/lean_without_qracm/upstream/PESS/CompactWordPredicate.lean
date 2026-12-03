module

public import PESS.CompactWordWidth
public import PESS.CompactBoundaryWord

@[expose] public section

/-!
# Complete concrete compact witness predicate

The literal program decodes mixed-radix coordinates, evaluates the modular
right key, executes fixed-round binary lookup, reads the retained left
boundary digit, checks the partial decoder, and validates rank, tag, and
the excluded first witness.  All arithmetic widths are computed from the
instance and every range premise is discharged.
-/

namespace PESS.CompactWordPredicate

open scoped BigOperators
open CarryCore CompactBoxSplit CompactWordArithmetic CompactWordKey
open PESS.TableWordProgram

set_option maxRecDepth 4000
set_option maxHeartbeats 4000000

variable {m q : ℕ} [NeZero q]

def rankRegister : Fin 2 := 0
def tagRegister : Fin 2 := 1

def inputs (w r t : ℕ) : Fin 2 → BitVec w := ![BitVec.ofNat w r, BitVec.ofNat w t]

def code (d : Fin m → ℕ) (a : Fin m → ZMod q) (i : Fin m) (h : ℕ)
    (table : SortedDictionary.Prepared (LowDigits d i h)) (target : ZMod q)
    (excluded : Option ℕ) : Code (CompactWordWidth.width (q := q) d i h table.data.size) 2 :=
  let w := CompactWordWidth.width (q := q) d i h table.data.size
  let k := keyCode (items d a i h) q target.val (w := w) rankRegister
  let l := FixedLookupWordExecution.lookupCode w (keys d a i h table) k.result
  let kl := k.code.append l.code
  let digit := digitCode (w := w) (KernelStructure.place (rightRadix d i h) i) (rightRadix d i h i)
    (Fin.castLE kl.le rankRegister)
  let before := kl.append digit
  let finish := CompactBoundaryWord.code (w := w) (boundaryDigits d i h table) h (d i)
    digitResult (Fin.castLE digit.le l.result)
  let body := before.append finish
  let guarded := CompactBoundaryWord.guardCode (Fintype.card (Right d i h)) excluded
    (Fin.castLE body.le rankRegister) (Fin.castLE body.le tagRegister) CompactBoundaryWord.result
  ⟨l.out + 4 + 9 + 11, body.append guarded, CompactBoundaryWord.guardResult⟩

def marker (d : Fin m → ℕ) (a : Fin m → ZMod q) (i : Fin m) (h : ℕ)
    (table : SortedDictionary.Prepared (LowDigits d i h)) (target : ZMod q)
    (excluded : Option ℕ) (r t : ℕ) : Bool :=
  ((decide (r < Fintype.card (Right d i h)) && decide (t = 0)) &&
    (!(excluded.map (fun e => decide (r = e))).getD false && accepts d a i h table target r))

theorem code_output (d : Fin m → ℕ) (a : Fin m → ZMod q) (hd : ∀ j, 1 ≤ d j)
    (i : Fin m) (h : ℕ) (table : SortedDictionary.Prepared (LowDigits d i h))
    (target : ZMod q) (excluded : Option ℕ) (r t : ℕ)
    (hr : r < 2 * Fintype.card (Right d i h)) (ht : t < 4)
    (he : ∀ e ∈ excluded, e < Fintype.card (Right d i h)) :
    (((code d a i h table target excluded).code.eval
      (inputs (CompactWordWidth.width (q := q) d i h table.data.size) r t))
      (code d a i h table target excluded).result).getLsbD 0 =
      marker d a i h table target excluded r t := by
  let w := CompactWordWidth.width (q := q) d i h table.data.size
  let k := keyCode (items d a i h) q target.val (w := w) rankRegister
  let l := FixedLookupWordExecution.lookupCode w (keys d a i h table) k.result
  let kl := k.code.append l.code
  let digit := digitCode (w := w) (KernelStructure.place (rightRadix d i h) i) (rightRadix d i h i)
    (Fin.castLE kl.le rankRegister)
  let before := kl.append digit
  let finish := CompactBoundaryWord.code (w := w) (boundaryDigits d i h table) h (d i)
    digitResult (Fin.castLE digit.le l.result)
  let body := before.append finish
  let initial := inputs w r t
  let idx := (FixedLookup.lookup (fun j : Fin table.data.size => (keys d a i h table)[j])
    (lookupKey d a i h r target)).index
  have hw : 1 < w := CompactWordWidth.width_large d i h table.data.size
  have hr' : r < 2 ^ w := CompactWordWidth.rank_fit d i h table.data.size r
    (by simpa only [KernelDomain.digitBox_card] using hr)
  have hk : k.code.eval initial k.result = SignedWord.encode w (lookupKey d a i h r target) :=
    keyCode_rank d a i h target rankRegister initial r hr'
      (CompactWordWidth.items_fit d a hd i h table.data.size)
      (CompactWordWidth.sum_fit d a hd i h table.data.size r)
      (CompactWordWidth.target_fit d i h table.data.size target) rfl
  have hl : l.code.eval (k.code.eval initial) l.result =
      BitVec.ofNat w (FixedLookupLoop.encodedIndex idx) :=
    FixedLookupWordExecution.lookupCode_correct hw (CompactWordWidth.table_fit d i h table.data.size)
      (keys d a i h table) (CompactWordWidth.keys_fit d a i h table) k.result (k.code.eval initial)
      (lookupKey d a i h r target) (CompactWordWidth.lookupKey_fit d a i h table.data.size r target) hk
  have hi : (⟨KernelStructure.place (rightRadix d i h) i, rightRadix d i h i,
      (rightWeights a i h i).val⟩ : Item) ∈ items d a i h := by
    simp only [items, List.mem_ofFn]
    exact ⟨i, rfl⟩
  have hfit := CompactWordWidth.items_fit d a hd i h table.data.size _ hi
  have hcoord : digit.eval (kl.eval initial) digitResult =
      BitVec.ofNat w (CompactRightRank.digit d i h r i) :=
    digitCode_value _ _ _ (kl.eval initial) r hr' hfit.1 hfit.2
      (kl.eval_prefix initial rankRegister)
  have hfound : before.eval initial (Fin.castLE digit.le l.result) =
      BitVec.ofNat w (FixedLookupLoop.encodedIndex idx) := by
    rw [Program.eval_append, Program.eval_prefix]
    simpa only [kl, Program.eval_append] using hl
  have hbound : ∀ j : Fin table.data.size,
      (boundaryDigits d i h table)[j] + h * CompactRightRank.digit d i h r i < 2 ^ w := by
    intro j
    simpa only [boundaryDigits, Fin.getElem_fin, Vector.getElem_ofFn] using
      CompactWordWidth.boundary_fit d hd i h table.data.size r table.data[j.val]
  have hb := CompactBoundaryWord.code_correct (by omega : 0 < w) (boundaryDigits d i h table)
    h (d i) (CompactRightRank.digit d i h r i) (CompactWordWidth.table_fit d i h table.data.size)
    (CompactWordWidth.digit_fit d i h table.data.size) hbound idx digitResult
    (Fin.castLE digit.le l.result) (before.eval initial)
    (by simpa only [before, Program.eval_append] using hcoord) hfound
  have hb' : (body.eval initial CompactBoundaryWord.result).getLsbD 0 = accepts d a i h table target r := by
    rw [show body = before.append finish from rfl, Program.eval_append]
    rw [hb]
    have heq (o : Option (Fin table.data.size)) :
        (o.map (fun j => decide ((boundaryDigits d i h table)[j] +
          h * CompactRightRank.digit d i h r i < d i))).getD false =
        (match o with | none => false | some j => decide ((boundaryDigits d i h table)[j] +
          h * CompactRightRank.digit d i h r i < d i)) := by
      cases o <;> rfl
    exact heq idx
  have hpop : 0 < Fintype.card (Right d i h) := right_population_pos d hd i h
  have hcard : Fintype.card (Right d i h) = StabilityProfile.boxPopulation (rightRadix d i h) :=
    KernelDomain.digitBox_card _
  have hsize : Fintype.card (Right d i h) < 2 ^ w :=
    CompactWordWidth.rank_fit d i h table.data.size _
      (by rw [← hcard]; omega)
  have htag : t < 2 ^ w := by
    have hp := CompactWordWidth.parameter_pos (q := q) d i h table.data.size
    have h2 : 2 ≤ w := by dsimp [w, CompactWordWidth.width]; omega
    have hpow : (2 : ℕ) ^ 2 ≤ 2 ^ w := Nat.pow_le_pow_right (by decide) h2
    norm_num at hpow
    omega
  have hex : ∀ e ∈ excluded, e < 2 ^ w := fun e he' => (he e he').trans hsize
  have hg := CompactBoundaryWord.guard_correct (by omega : 0 < w)
    (Fintype.card (Right d i h)) r t excluded hsize hr' htag hex
    (Fin.castLE body.le rankRegister) (Fin.castLE body.le tagRegister) CompactBoundaryWord.result
    (body.eval initial) (body.eval_prefix initial rankRegister) (body.eval_prefix initial tagRegister)
  rw [hb'] at hg
  simpa only [code, Program.eval_append, marker, w, k, l, kl, digit, before, finish, body, initial] using hg

theorem code_steps (d : Fin m → ℕ) (a : Fin m → ZMod q) (i : Fin m) (h : ℕ)
    (table : SortedDictionary.Prepared (LowDigits d i h)) (target : ZMod q) (excluded : Option ℕ) :
    (code d a i h table target excluded).code.steps =
      7 * m + 26 * (table.data.size.log2 + 1) + 33 := by
  simp only [code, Program.steps_append, keyCode_steps, items_length,
    FixedLookupWordExecution.lookupCode_steps, digitCode, CompactBoundaryWord.code,
    CompactBoundaryWord.guardCode, Program.steps]
  omega

end PESS.CompactWordPredicate
