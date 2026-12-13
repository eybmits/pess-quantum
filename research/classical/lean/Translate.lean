import Boundary

/-! Inject the matching offsets, once for each translation, into a
slightly larger box. Points staying inside the old box are charged only
once against the subtracted term. -/
namespace PESS.Grid
open Module Submodule Finset Classical
noncomputable section
set_option maxHeartbeats 600000
variable {m : ℕ}

theorem translate {ι : Type} {N U H : ℕ}
    (S T : Finset ι) (x : ι → Vec m) (shift : Fin N → Vec m) (E : Rows m) (c : Vec m)
    (hu : 0 < U) (hf : 4*m*H ≤ U)
    (hx : Function.Injective x) (hb : ∀ i ∈ S, box c U (x i))
    (he : ∀ i ∈ S, null E (x i))
    (ht : ∀ y, box c U y → null E y → ∃ i ∈ T, x i = y)
    (hd : ∀ g j, (shift g j).natAbs ≤ H) (hn : ∀ g, null E (shift g))
    (hs : ∀ i ∈ S, ∀ j ∈ S, ∀ g h, x i + shift g = x j + shift h → g = h) :
    N*S.card ≤ 2*U^(m-finrank ℚ E) ∧
    N*S.card ≤ T.card + 4*m*H*U^(m-(finrank ℚ E+1)) := by
  let f (z : Fin N × ι) := x z.2 + shift z.1
  let Y := (univ ×ˢ S).image f
  have hc : Y.card = N*S.card := by
    have hi : Set.InjOn f (↑((univ : Finset (Fin N)) ×ˢ S)) := by
      rintro ⟨g,i⟩ h₁ ⟨h,j⟩ h₂ h₃
      change x i + shift g = x j + shift h at h₃
      obtain rfl := hs _ (mem_product.mp h₁).2 _ (mem_product.mp h₂).2 _ _ h₃
      rw [hx (add_right_cancel h₃)]
    unfold Y
    rw [card_image_of_injOn hi,card_product,card_univ,Fintype.card_fin]
  have info (y : Vec m) (hy : y ∈ Y) :
      box (lower c H) (U+2*H) y ∧ null E y ∧
      ∀ j, outside c U j y → basis j ∉ E := by
    obtain ⟨⟨g,i⟩,hp,rfl⟩ := mem_image.mp hy
    have hi : i ∈ S := (mem_product.mp hp).2
    refine ⟨?_, null_add (he i hi) (hn g), ?_⟩
    · intro j
      have hh := hd g j
      have hi' := hb i hi j
      change c j - (H:ℤ) ≤ x i j + shift g j ∧
        x i j + shift g j < c j - H + ((U+2*H:ℕ):ℤ)
      omega
    · intro j ho hj
      have hh : form (shift g) (basis j) = 0 := hn g hj
      rw [eval,Int.cast_eq_zero] at hh
      have hi' := hb i hi j
      change x i j + shift g j < c j ∨ c j + (U:ℤ) ≤ x i j + shift g j at ho
      omega
  have hbox := fun y h => (info y h).1
  have hnull := fun y h => (info y h).2.1
  rw [← hc]
  constructor
  · apply (count_null Y E _ _ (by omega) hbox hnull).trans
    apply expand
    exact (Nat.mul_le_mul_right (2*H)
      (Nat.mul_le_mul_left 2 (Nat.sub_le m (finrank ℚ E)))).trans (by
        rw [show 2*m*(2*H) = 4*m*H by ring]; exact hf)
  · have h := compare Y (T.image x) E c U H hu hbox hnull (fun y hy => (info y hy).2.2)
      (fun y hy h => mem_image.mpr (ht y h (hnull _ hy))) hf
    exact h.trans (Nat.add_le_add_right card_image_le _)

set_option pp.fullNames true
#print axioms translate
end
end PESS.Grid
