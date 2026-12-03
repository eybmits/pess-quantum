import Historical.WindowFactorsNative

/-! The two compiled register outputs from the half evaluators discharge the
numerical hypotheses of the near-tie sampler. This endpoint uses the ideal
controlled rotation for a specified complex amplitude and the ideal QFT. -/
namespace PESS.PaperWindowFactorsSource
open scoped BigOperators
open QuantumPreparation QuantumAmplification QuantumExcessExecution PaperWindowFactors
variable {m n q : ℕ} [NeZero q]

theorem loaded_profile (p : ℕ) (hp : 2≤p) (d : Fin m → ℕ) (e : Fin n → ℕ)
    (a : Fin m → ZMod q) (b : Fin n → ZMod q)
    (ha : Function.Injective (ExcessFourier.boxSum d a))
    (hb : Function.Injective (ExcessFourier.boxSum e b)) [Nonempty (∀j,Fin (e j))]
    (hQ : q ≤ Fintype.card (∀i,Fin (d i)) * Fintype.card (∀j,Fin (e j)))
    (hsize : Fintype.card (∀i,Fin (d i)) ≤ Fintype.card (∀j,Fin (e j)))
    {B : ℝ} (hB : 1≤B)
    (hF : (ExcessProfile.excess (ExcessFourier.multiplicity (PaperWindowHalves.combined
      (ExcessFourier.boxSum d a) (ExcessFourier.boxSum e b))):ℝ)≤B) :
    let left := ExcessFourier.boxSum d a
    let right := ExcessFourier.boxSum e b
    let l := digits p d a
    let r := digits p e b
    let z := PaperWindowCompare.approxLoad left right l r (bits p)
    let spectrum := fun k => PaperWindowCompare.post left right l r B z ((false,k),true)
    let c : ℂ := (Real.sqrt q:ℂ) / ((4*Real.sqrt (2*B)*
      Real.sqrt ((q:ℝ)*((Fintype.card (∀i,Fin (d i)):ℝ)+Fintype.card (∀j,Fin (e j)))):ℝ):ℂ)
    mass (inverseQFT spectrum - c • ExcessFourier.excessProfile (PaperWindowHalves.combined left right))
      ≤ ((1/2:ℝ)^p)^2/(32*B) := by
  intro left right l r z spectrum c
  let ε := (1/2:ℝ)^p
  have hep : ε ≤ (1/2:ℝ)^2 :=
    pow_le_pow_of_le_one (by norm_num) (by norm_num) hp
  have hs : (1:ℝ) ≤ Real.sqrt (2*B) := (Real.le_sqrt_of_sq_le (by linarith : (1:ℝ)^2≤2*B))
  have slack : 3*ε ≤ Real.sqrt (2*B) := by linarith
  let model := fun k => PaperWindowHalves.afterReset left right B ((false,k),true)
  have hh := PaperWindowCompare.numerical_spectrum left right l r ha hb hQ hsize
    (bits p) (by positivity : 0 ≤ ε) (two_halves p d e a b) (by linarith : 0<B) hF slack
  change mass (spectrum-model) ≤ _ at hh
  have ref : inverseQFT model = c • ExcessFourier.excessProfile (PaperWindowHalves.combined left right) :=
    PaperWindowHalves.measured_amplitude left right hQ hsize B (by linarith) hF
  rw [←ref]
  let u := QuantumQFT.inverseFourierUnitary (q:=q)
  change mass (u spectrum-u model) ≤ _
  have sub : u (spectrum-model)=u spectrum-u model := u.toLinearEquiv.map_sub _ _
  rw [←sub,u.mass_preserved]
  exact hh

end PESS.PaperWindowFactorsSource
