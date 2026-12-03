import Historical.PivotAccessLifts
import Historical.SimpleSampler
import Mathlib.Data.List.OfFn

/-! An actual native Fourier sample at a correct excess guess, followed by
the retained ordinary-map decoder, all modular lifts, and a witnessed output.
The table law is independent of the sample and is shared by both recovered
inputs. -/
namespace PESS.PivotAccess

open scoped BigOperators
open PESSProof.Integer PESSProof.Dictionary DenseBin PaperBirthday PaperSimpleSampler

abbrev BinaryBox (ns : List ℕ) := Fin ns.length → Fin 2

def boxBits {ns : List ℕ} (x : BinaryBox ns) : List Bool :=
  List.ofFn (fun i => bitOf (x i).val)

def splitBox (ws os : List ℕ) (x : BinaryBox (ws++os)) : MaskPair :=
  ((boxBits x).take ws.length,(boxBits x).drop ws.length)

theorem split_lengths (ws os : List ℕ) (x : BinaryBox (ws++os)) :
    (splitBox ws os x).1.length=ws.length ∧ (splitBox ws os x).2.length=os.length := by
  simp [splitBox,boxBits]

theorem split_injective (ws os : List ℕ) : Function.Injective (splitBox ws os) := by
  intro x y h
  have he := congrArg (fun z : MaskPair => z.1 ++ z.2) h
  change (boxBits x).take ws.length ++ (boxBits x).drop ws.length =
    (boxBits y).take ws.length ++ (boxBits y).drop ws.length at he
  simp only [List.take_append_drop] at he
  have hf := List.ofFn_injective he
  funext i
  have hi := congrFun hf i
  apply Fin.ext
  change bitOf (x i).val = bitOf (y i).val at hi
  have xl := (x i).isLt
  have yl := (y i).isLt
  simp only [bitOf] at hi
  by_cases hx : (x i).val=0 <;> by_cases hy : (y i).val=0 <;> simp_all [bitOf]
  omega

private theorem split_sum (ws os : List ℕ) (x : List Bool) :
    selectedSum ws (x.take ws.length)+selectedSum os (x.drop ws.length) = selectedSum (ws++os) x := by
  induction ws generalizing x with
  | nil => simp [selectedSum]
  | cons a ws ih =>
    cases x with
    | nil => cases os <;> simp [selectedSum]
    | cons b x => simp [selectedSum,ih,Nat.add_assoc]

private theorem boxBits_sum (ns : List ℕ) (x : BinaryBox ns) :
    selectedSum ns (boxBits x) = ∑ i : Fin ns.length, ns[i] * (x i).val := by
  induction ns with
  | nil => simp [selectedSum]
  | cons a ns ih =>
    let y : BinaryBox ns := fun i => x i.succ
    have hb : boxBits x = bitOf (x 0).val :: boxBits y := List.ofFn_succ
    have hs := Fin.sum_univ_succ (fun i : Fin (ns.length+1) => (a::ns)[i] * (x i).val)
    rw [hb,selectedSum,ih y]
    apply Eq.trans _ hs.symm
    have h : (x 0).val=0 ∨ (x 0).val=1 := by have := (x 0).isLt; omega
    rcases h with h|h <;> simp [h,bitOf,y]

def residueWeights {q : ℕ} (ns : List ℕ) (i : Fin ns.length) : ZMod q := ns[i]

theorem box_key (ws os : List ℕ) (q : ℕ) [NeZero q] (x : BinaryBox (ws++os)) :
    (natKey ws os (splitBox ws os x) : ZMod q) =
      ExcessFourier.boxSum (fun _ : Fin (ws++os).length => 2) (residueWeights (ws++os)) x := by
  change ((selectedSum ws ((boxBits x).take ws.length) + selectedSum os ((boxBits x).drop ws.length):ℕ):ZMod q)=_
  rw [split_sum,boxBits_sum]
  simp only [ExcessFourier.boxSum,residueWeights,Nat.cast_sum,Nat.cast_mul]

noncomputable def afterSample {q : ℕ} (ws os : List ℕ) (d w : ℕ)
    (P : Finset ℕ) (pr : ∀ p ∈ P, p.Prime) (z : FirstDraw P (4000*w)) (o : Option (ZMod q)) :
    Option (MaskPair × MaskPair) :=
  let p := z.1.val
  let _ : NeZero (CorrectionAccess.modulus ws p) := ⟨Nat.mul_ne_zero (by omega) (pr _ z.1.property).ne_zero⟩
  let _ : NeZero (CorrectionAccess.modulus [] p) := ⟨Nat.mul_ne_zero (by decide) (pr _ z.1.property).ne_zero⟩
  o.bind (fun r => findPair (build ws os p d w z.2) ws os (4000*w) (correctionCap d os.length w)
    (lifts q r.val ((ws.sum+os.sum)/q)) (residue q))

/-- One correct-guess attempt returns a valid modular pair with probability
at least 997/(32·1001). This is the full output law for this branch. The
gate bound for the native sampler is separate from the dictionary costs. -/
theorem small_deficit_pair (ws os : List ℕ) (q : ℕ) [NeZero q] (d w B : ℕ)
    (hq : q < 2^(ws++os).length) (hB : 0 < B)
    (hFB : binaryExcess (residueWeights (q:=q) (ws++os)) ≤ B)
    (hBF : B ≤ 2*binaryExcess (residueWeights (q:=q) (ws++os)))
    (ok : balancedTest ws d=none) (hd : d≤ws.length)
    (P : Finset ℕ) [Nonempty P] (pr : ∀ p ∈ P, p.Prime)
    (short : ∀ p ∈ P, p ≤ 2*ws.length.choose d) (hR : 0<ws.length.choose d)
    (mult : 1000*(P.card+ws.length.choose d*ws.sum.size) ≤ w*P.card) :
    let E := NativeSmallExecution.sample (fun _ : Fin (ws++os).length => 2)
      (residueWeights (q:=q) (ws++os)) B hB
    (997:ℝ)/(32*1001) ≤
      (mixedTrial (fun _ : Option (ZMod q) => FirstDraw P (4000*w)) E.output
        (fun _ => firstPrimeLaw P pr (4000*w))).mass (fun h =>
        ∃ xy, afterSample ws os d w P pr h.2 h.1 = some xy ∧ validPair ws os (residue q) xy) := by
  classical
  let weights := residueWeights (q:=q) (ws++os)
  let box := ExcessFourier.boxSum (fun _ : Fin (ws++os).length => 2) weights
  let E := NativeSmallExecution.sample (fun _ : Fin (ws++os).length => 2) weights B hB
  let tables := firstPrimeLaw P pr (4000*w)
  let good : Option (ZMod q) → Prop := fun o => match o with
    | none => False
    | some r => 2 ≤ ExcessFourier.multiplicity box r
  let success := fun (o : Option (ZMod q)) (z : FirstDraw P (4000*w)) =>
    ∃ xy, afterSample ws os d w P pr z o=some xy ∧ validPair ws os (residue q) xy
  have sampler := (correct_guess weights hq B hB hFB hBF).1
  have hmass : (1:ℝ)/32 ≤ E.output.mass good := by
    rw [DenseAlgorithmRejection.mass_eq_sum, Fintype.sum_option]
    simp only [good,↓reduceIte,zero_add]
    apply sampler.trans_eq
    apply Finset.sum_congr rfl
    intro r _
    by_cases h : 2 ≤ ExcessFourier.multiplicity box r
    · simp only [show 2 ≤ ExcessFourier.multiplicity (ExcessFourier.boxSum (fun _ : Fin (ws++os).length => 2) weights) r from h,h,↓reduceIte]; rfl
    · simp only [show ¬2 ≤ ExcessFourier.multiplicity (ExcessFourier.boxSum (fun _ : Fin (ws++os).length => 2) weights) r from h,h,↓reduceIte]
  have recovered (o : Option (ZMod q)) (ho : good o) : (997:ℝ)/1001 ≤ tables.mass (success o) := by
    cases o with
    | none => exact False.elim ho
    | some r =>
      obtain ⟨x,hx,y,hy,hne⟩ := Finset.one_lt_card.mp ho
      have hxr := (Finset.mem_filter.mp hx).2
      have hyr := (Finset.mem_filter.mp hy).2
      have target (z : BinaryBox (ws++os)) (hz : box z=r) :
          natKey ws os (splitBox ws os z)%q=r.val := by
        have hcast := (box_key ws os q z).trans hz
        simpa only [ZMod.val_natCast] using congrArg ZMod.val hcast
      have lx := split_lengths ws os x
      have ly := split_lengths ws os y
      exact modular_witness_recovery ws os _ _ d w q r.val lx.1 lx.2 ly.1 ly.2
        (fun h => hne (split_injective ws os h)) (target _ hxr) (target _ hyr) ok hd P pr short hR mult
  change _ ≤ (mixedTrial (fun _ : Option (ZMod q) => FirstDraw P (4000*w)) E.output
    (fun _ => tables)).mass (fun z => success z.1 z.2)
  rw [mixedTrial_mass (fun _ : Option (ZMod q) => FirstDraw P (4000*w)) E.output (fun _ => tables) success]
  calc
    _ = (997/1001:ℝ)*(1/32) := by norm_num
    _ ≤ (997/1001:ℝ)*E.output.mass good := mul_le_mul_of_nonneg_left hmass (by norm_num)
    _ = E.output.expect (fun o => (997/1001:ℝ)*(if good o then 1 else 0)) := by
      rw [E.output.expect_mul_const]; rfl
    _ ≤ _ := by
      apply E.output.expect_mono
      intro o
      by_cases h : good o
      · simpa [h] using recovered o h
      · simpa [h] using tables.mass_nonneg (success o)

end PESS.PivotAccess
