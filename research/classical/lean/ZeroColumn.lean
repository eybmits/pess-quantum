import SparseCount
import Mathlib.Data.Fintype.Prod
import Mathlib.Tactic.IntervalCases

/-! The exact zero-column mass of the rational tilt in SparseCount.
The table is only a witness. Lean validates every row by the independent
one-coordinate recurrence before using the central coefficient. -/
namespace PESS.ClassicalTree
open Finset
noncomputable section
set_option maxHeartbeats 2000000
set_option maxRecDepth 8192

def coefficient (n : ℕ) (d : ℤ) :=
  ∑ z : Fin n → Fin 3, if ∑ i, sign (z i) = d then ∏ i, digitWeight (z i) else 0

theorem next_coeff (n : ℕ) (d : ℤ) :
    coefficient (n+1) d =
      97 * coefficient n (d+1) + 3076 * coefficient n d + 97 * coefficient n (d-1) := by
  let e : (Fin 3 × (Fin n → Fin 3)) ≃ (Fin (n+1) → Fin 3) := Fin.consEquiv (fun _ : Fin (n+1) => Fin 3)
  unfold coefficient
  rw [← Equiv.sum_comp e, Fintype.sum_prod_type, Fin.sum_univ_three]
  simp only [e, Fin.consEquiv_apply, Fin.sum_univ_succ, Fin.prod_univ_succ, Fin.cons_zero,
    Fin.cons_succ, mul_sum, mul_ite, mul_zero]
  have v₀ : sign 0 = -1 := rfl
  have v₁ : sign 1 = 0 := rfl
  have v₂ : sign 2 = 1 := rfl
  simp only [v₀, v₁, v₂, zero_add, show digitWeight 0 = 97 from rfl,
    show digitWeight 1 = 3076 from rfl, show digitWeight 2 = 97 from rfl,
    show ∀ x : ℤ, -1 + x = d ↔ x = d + 1 from fun _ => by omega,
    show ∀ x : ℤ, 1 + x = d ↔ x = d - 1 from fun _ => by omega]

private def coeffs : ℕ → List ℕ
  | 0 => [1]
  | 1 => [3076, 97]
  | 2 => [9480594, 596744, 9409]
  | 3 => [29278075480, 2756114835, 86826252, 912673]
  | 4 => [90594046454470, 11326204700464, 534509219428, 11229528592, 88529281]
  | 5 => [280864570605839736, 43678875558995370, 2743881479178960, 86398011573765, 1361580341780, 8587340257]
  | 6 => [872413121042008129716, 161866241071716571632, 12685410966299687055, 532048860374412920, 12569661225975414, 158487951783192, 832972004929]
  | 7 => [2714944811093130021903024, 583755115141406032566819, 54772958255750662882724, 2868286415381683401413, 90288390718741396328, 1706846876889191863, 17935553210131228, 80798284478113]
  | 8 => [8464418731259900717691664710, 2064293357801806382599752800, 225384089545697447476177528, 14144583938421590357814432, 556116436289930076652700, 14009974641690452343520, 220741746166209645000, 1988284184437404704, 7837433594376961]
  | 9 => [26437024928769005045843912691160, 7192677242216499454898120309886, 894889939791367461813606097632, 65424940174837587563261724948, 3083997767594963154369026544, 97059388267341171179544420, 2038162015017125173597728, 27528671760510446999721]
  | 10 => [82715668065883460415266110778126044, 24775870939308308456509397395722160, 3456717366490206005657406413694930, 288350587921019774566486652985120, 15842011090743284750079928778040, 597900163482509529663913190304, 15686817301285540151761393005]
  | 11 => [259239913932883336077921379848285810384, 84569300396252602455052487556847998638, 13064092107465118511816542881250210840, 1223804668070408907736039119802107210, 76758029459323065448572465840267168, 3377337599952522631398670919966469]
  | 12 => [813828419534422146651966346999355664476956, 286548656604786805246946030229629437869216, 48507078513802036644538172990360708811096, 5039085622266248633190772521179058144736, 355144353166902808065450370624702955631]
  | 13 => [2558926657869211163319356013234566134877744560, 965070211027001958719366927425342639094649460, 177491784504479210944972689985177964416284640, 20239862992186967922597367741162367794580455]
  | 14 => [8058482020544931918361896280630041902868304261800, 3233988558029305991324412552972669135486662571360, 641539806315639378751006531025558404212746854395]
  | 15 => [25415284475453895943198128994494706705507316448140640, 10791650921703620645133844585674523490543836027774275]
  | 16 => [80270995325306686326433410636686575383306009583868817990]
  | _ => []

private def val (n : ℕ) (d : ℤ) := (coeffs n)[d.natAbs]?.getD 0

private theorem certificate :
    ∀ n : Fin 16, ∀ j : Fin 33,
    let d := (j.val : ℤ) - 16
    d.natAbs + n.val < 16 →
      val (n.val+1) d = 97 * val n.val (d+1) + 3076 * val n.val d + 97 * val n.val (d-1) := by
  decide +kernel

theorem coefficient_eq (n : ℕ) (d : ℤ) (h : d.natAbs + n ≤ 16) :
    coefficient n d = val n d := by
  induction n generalizing d with
  | zero =>
    by_cases hz : d = 0
    · subst d; simp [coefficient,val,coeffs]
    · have hpos : d.natAbs ≠ 0 := by omega
      obtain ⟨k,hk⟩ := Nat.exists_eq_succ_of_ne_zero hpos
      simp [coefficient,val,coeffs,hk,Ne.symm hz]
  | succ n ih =>
    rw [next_coeff, ih _ (by omega), ih d (by omega), ih (d-1) (by omega)]
    let j : Fin 33 := ⟨(d+16).toNat, by omega⟩
    have hj : (j.val:ℤ)-16 = d := by simp only [j]; omega
    have hh := certificate ⟨n,by omega⟩ j
    simp only [hj] at hh
    exact (hh (by omega)).symm

theorem zero_digit_sum : 2 * coefficient 16 0 ≤ 3270^16 := by
  rw [coefficient_eq _ _ (by decide)]
  decide +kernel

#print axioms next_coeff
#print axioms coefficient_eq
#print axioms zero_digit_sum
end
end PESS.ClassicalTree
