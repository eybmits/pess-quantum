import Analysis.QRACMConcretePolynomialDraw
import Analysis.QRACMConcretePairs

/-! The concrete measured QRACM draw driven by a promised lower bound on
the actual surplus. The short-relation test and both subsequent table
branches are part of the law. -/
namespace PESS.QRACMConcreteSurplusDraw

open DenseBin DenseAlgorithmLaw QRACMConcreteTable QRACMConcretePolynomialDraw
open PESSProof.Dictionary PivotAccess ResidueFamily

noncomputable section

variable (ws os : List ℕ)

/-- Surplus of the original binary input under its integer key. -/
def surplus : ℕ :=
  Population ws os - (Finset.univ.image (key ws os)).card

def shortOutput (z : List Sign) : Option (Input ws os × Input ws os) :=
  let ab := liftEarly os (pos z,neg z)
  (encode ws os ab.1).bind fun a => (encode ws os ab.2).map fun b => (a,b)

private theorem shortOutput_some_sound {d : ℕ} (z : List Sign) (hit : balancedTest ws d=some z) :
    ∃ xy, shortOutput ws os z=some xy ∧
      xy.1≠xy.2 ∧ key ws os xy.1=key ws os xy.2 := by
  obtain ⟨hl,hr,ne,he⟩ := balancedTest_sound hit
  let ab := liftEarly os (pos z,neg z)
  obtain ⟨a,ha⟩ := encode_exists ws os ab.1 hl (by simp [ab,liftEarly])
  obtain ⟨b,hb⟩ := encode_exists ws os ab.2 hr (by simp [ab,liftEarly])
  have ma := encode_sound ws os ab.1 a ha
  have mb := encode_sound ws os ab.2 b hb
  refine ⟨(a,b),by simp [shortOutput,← show ab=liftEarly os (pos z,neg z) from rfl,ha,hb], ?_,?_⟩
  · intro equality
    change a=b at equality
    have same : merge ab.1=merge ab.2 := by rw [ma,mb,equality]
    have al : ab.1.1.length=ws.length := hl
    have ar : ab.2.1.length=ws.length := hr
    have np : ab.1≠ab.2 := fun h => ne (congrArg Prod.fst h)
    exact merge_distinct al ar np same
  · rw [key_eq,key_eq,←ma,←mb,merge_key ws os ab.1 hl,merge_key ws os ab.2 hr]
    change DictionaryWords.fullValue ws os (pos z) (List.replicate os.length false) =
      DictionaryWords.fullValue ws os (neg z) (List.replicate os.length false)
    unfold DictionaryWords.fullValue
    rw [show (PESSProof.Integer.selectedSum ws (pos z):ℤ)=PESSProof.Integer.selectedSum ws (neg z) by exact_mod_cast he]

/-- Detect a short relation first. Otherwise execute the concrete draw. -/
def draw (d : ℕ) (hd : d≤ws.length) (T Δ : ℕ) : Law (Option (Input ws os × Input ws os)) :=
  let test := balancedTest ws d
  if h : test = none then QRACMConcreteDraw.run ws os d hd h T (overhead ws os) Δ
  else pureLaw (test.bind (shortOutput ws os))

theorem draw_sound (d : ℕ) (hd : d≤ws.length) (T Δ : ℕ) (xy : Input ws os × Input ws os)
    (invalid : ¬(xy.1≠xy.2 ∧ key ws os xy.1=key ws os xy.2)) :
    (draw ws os d hd T Δ).weight (some xy) = 0 := by
  cases h : balancedTest ws d with
  | none =>
    rw [draw,dite_eq_left h]
    exact QRACMConcreteDraw.run_sound ws os d hd h T (overhead ws os) Δ xy invalid
  | some z =>
    obtain ⟨out,hout,valid⟩ := shortOutput_some_sound ws os z h
    have ne : out≠xy := fun he => invalid (he ▸ valid)
    rw [draw,dite_eq_right (by rw [h]; simp : balancedTest ws d≠none)]
    simp [h,hout,pureLaw,ne]

/-- Success under the integer surplus promise alone and the numerical draw
budget. The algorithm never receives the fixed pairs. -/
theorem draw_success (d : ℕ) (hd : d≤ws.length) (T Δ : ℕ)
    (hΔ : 0<Δ) (deficit : Δ≤surplus ws os)
    (hT : T*BlockSize ws≤Population ws os)
    (hscale : 4096*(overhead ws os)^2*Population ws os≤T*Δ) :
    (5:ℝ)/(72*overhead ws os) ≤ success (draw ws os d hd T Δ) := by
  let P := overhead ws os
  have Ppos : 0<P := by dsimp [P,overhead]; positivity
  cases h : balancedTest ws d with
  | some z =>
    obtain ⟨xy,he,_⟩ := shortOutput_some_sound ws os z h
    rw [draw,dite_eq_right (by rw [h]; simp : balancedTest ws d≠none)]
    simp only [h,Option.bind_some]
    rw [he,pure_success]
    norm_num
    apply (div_le_iff₀ (by dsimp only [P] at Ppos; positivity)).2
    have hP : (1:ℝ)≤P := by exact_mod_cast Ppos
    dsimp only [P] at hP
    linarith
  | none =>
    obtain ⟨D,l,r,enough,il,ir,sep,same⟩ := QRACMConcretePairs.enough (key ws os)
    have ΔD : Δ≤2*D := by
      apply deficit.trans
      simpa only [surplus,Fintype.card_fin] using enough
    have hDK : BlockSize ws≤D := by
      by_contra bad
      have Hd : Δ≤2*BlockSize ws := ΔD.trans (Nat.mul_le_mul_left _ (le_of_not_ge bad))
      have hcap : T*Δ≤2*Population ws os := calc
        _ ≤ T*(2*BlockSize ws) := Nat.mul_le_mul_left _ Hd
        _ = 2*(T*BlockSize ws) := by ring
        _ ≤ _ := Nat.mul_le_mul_left _ hT
      have factor : 4096≤4096*P^2 := by
        simpa using Nat.mul_le_mul_left 4096 (Nat.one_le_pow 2 P Ppos)
      have hlarge : 4096*Population ws os≤2*Population ws os :=
        ((Nat.mul_le_mul_right _ factor).trans hscale).trans hcap
      have Mpos : 0<Population ws os := by unfold Population; positivity
      omega
    rw [draw,dite_eq_left h]
    exact success_bound ws os d hd h l r il ir (fun i => ⟨sep i i,same i⟩) T Δ hΔ hDK ΔD hT hscale

end
end PESS.QRACMConcreteSurplusDraw
