import Analysis.IntegerKey
import Mathlib.Data.Fin.Tuple.Sort

/-! The small-distance reduction in the original, unordered input coordinates. -/
namespace PESS.IntegerPermutation
open IntegerStructure IntegerKey

variable {n : ℕ}

def sorted (a : Fin n → ℕ) : ℕ → ℕ :=
  fun i => if h : i<n then a ((Tuple.sort a) ⟨i,h⟩) else 0

def back (a : Fin n → ℕ) (s : Finset (Fin n)) := s.map (Tuple.sort a).toEmbedding

theorem entire (a : Fin n → ℕ) : weights (sorted a) n = a ∘ Tuple.sort a := by
  funext i
  simp [weights,sorted,i.isLt]

theorem back_value (a : Fin n → ℕ) (s : Finset (Fin n)) :
    value a (back a s) = value (weights (sorted a) n) s := by
  simp [entire,back,value,Finset.sum_map]

theorem back_injective (a : Fin n → ℕ) : Function.Injective (back a) :=
  Finset.map_injective _

theorem total_invariant (a : Fin n → ℕ) : total (weights (sorted a) n)=total a := by
  rw [entire]
  exact Equiv.sum_comp (Tuple.sort a) a

theorem support_invariant (a : Fin n → ℕ) : support (weights (sorted a) n) = support a := by
  ext z
  constructor
  · rintro h
    obtain ⟨s,_,rfl⟩ := Finset.mem_image.mp h
    exact Finset.mem_image.mpr ⟨back a s, Finset.mem_univ _,back_value ..⟩
  · intro h
    obtain ⟨s,_,rfl⟩ := Finset.mem_image.mp h
    let s' := s.map (Tuple.sort a).symm.toEmbedding
    have h' : back a s'=s := by ext x; simp [s',back]
    exact Finset.mem_image.mpr ⟨s',Finset.mem_univ _,(back_value a s').symm.trans (congrArg (value a) h')⟩

theorem original_structure (a : Fin n → ℕ) (hp : total a+1<2^n) :
    distance (weights (sorted a) n) ≤ (2*(n:ℤ)+1)*(deficit a:ℤ) := by
  have hm : Monotone (weights (sorted a) n) := entire a ▸ Tuple.monotone_sort a
  have hs := pess_distance _ hm ((total_invariant a).symm ▸ hp)
  simpa only [deficit,support_invariant] using hs

theorem from_input (a : Fin n → ℕ) (hp : total a+1<2^n)
    (hsmall : 8*distance (weights (sorted a) n) ≤ 2^n) :
    ∃ l ≤ n, ∃ (q : ℕ)
      (lift : Finset (Fin l) → Finset (Fin l) → Finset (Fin n) × Finset (Fin n)),
      8*distance (weights (sorted a) n) ≤ (2:ℤ)^l ∧
      (2:ℤ)^l < 16*distance (weights (sorted a) n) ∧
      0<q ∧ q<2^l ∧ (0≤spanError (weights (sorted a) l) →
        (2:ℤ)^l*2^l < 48*n*2^n*(CarryDeficit.residueDeficit (weights (sorted a) l) q:ℤ)) ∧
      ∀ s t,s≠t → value (weights (sorted a) l) s %q = value (weights (sorted a) l) t %q →
        (lift s t).1≠(lift s t).2 ∧ value a (lift s t).1=value a (lift s t).2 := by
  have hm : Monotone (weights (sorted a) n) := entire a ▸ Tuple.monotone_sort a
  obtain ⟨l,hl,q,g,hlo,hhi,hq,hp',hf,hg⟩ :=
    from_sorted_input (sorted a) n hm ((total_invariant a).symm ▸ hp) hsmall
  refine ⟨l,hl,q,fun s t => (back a (g s t).1,back a (g s t).2),hlo,hhi,hq,hp',hf,?_⟩
  intro s t hst he
  obtain ⟨ne,eq⟩ := hg s t hst he
  exact ⟨fun e => ne (back_injective a e), (back_value ..).trans (eq.trans (back_value ..).symm)⟩
end PESS.IntegerPermutation
