import Mathlib.Data.Fintype.Powerset
import Mathlib.Data.Fintype.Sum
import Mathlib.Tactic

/-! Exact counts for the fixed middle subset in the random-input algorithm.
L and R have two k-blocks each. The middle block of x is the parameter z. -/
namespace PESSAnalysis.RandomPairCount
open Finset
open Classical

abbrev Small (k : ℕ) := Fin k
abbrev Wide (k : ℕ) := Small k ⊕ Small k
abbrev Xfree (k : ℕ) := Wide k ⊕ Wide k
abbrev J (k : ℕ) := Wide k ⊕ Small k
abbrev Full (k : ℕ) := J k ⊕ Wide k
abbrev Pair (k : ℕ) := (Finset (Wide k) × Finset (Wide k)) ×
  ((Finset (Wide k) × Finset (Small k)) × Finset (Wide k))

def xWord {k : ℕ} (z : Finset (Small k)) (a : Pair k) : Finset (Full k) :=
  (a.1.1.disjSum z).disjSum a.1.2
def yWord {k : ℕ} (a : Pair k) : Finset (Full k) :=
  (a.2.1.1.disjSum a.2.1.2).disjSum a.2.2

def balanced {k : ℕ} (z : Finset (Small k)) (a : Pair k) : Prop :=
  (xWord z a).card = (yWord a).card

def admissible {k : ℕ} (z : Finset (Small k)) (a : Pair k) : Prop :=
  a.2.1.2 ≠ z ∧ (a.2.1.1.disjSum a.2.1.2) ≠ ∅ ∧
    a.1.2 ≠ ∅ ∧ a.2.2 ≠ ∅ ∧ a.1.2 ≠ a.2.2

/-- The fixed-z representation parametrizes each of the original ordered
subset pairs with x_T=z exactly once. -/
def fixedPairs (k : ℕ) (z : Finset (Small k)) :
    Pair k ≃ {a : Finset (Full k) × Finset (Full k) // a.1.toLeft.toRight = z} where
  toFun a := ⟨(xWord z a,yWord a),by simp [xWord]⟩
  invFun a := ((a.val.1.toLeft.toLeft,a.val.1.toRight),
              ((a.val.2.toLeft.toLeft,a.val.2.toLeft.toRight),a.val.2.toRight))
  left_inv a := by simp [xWord,yWord]
  right_inv a := by
    apply Subtype.ext
    rcases a with ⟨⟨x,y⟩,hx⟩
    change x.toLeft.toRight=z at hx
    simp [xWord,yWord,←hx,toLeft_disjSum_toRight]

private def complement (α : Type*) [Fintype α] [DecidableEq α] : Finset α ≃ Finset α where
  toFun s := sᶜ
  invFun s := sᶜ
  left_inv := compl_compl
  right_inv := compl_compl

/-- Store the free bits of x and the complementary bits of y together.
Balance becomes a single specified Hamming weight on these 9k bits. -/
private def encode (k : ℕ) : Pair k ≃ Finset (Xfree k ⊕ Full k) :=
  let joinX := (@Finset.sumEquiv (Wide k) (Wide k)).symm.toEquiv
  let joinJ := (@Finset.sumEquiv (Wide k) (Small k)).symm.toEquiv
  let joinY := (joinJ.prodCongr (Equiv.refl _)).trans
    ((@Finset.sumEquiv (J k) (Wide k)).symm.toEquiv)
  (joinX.prodCongr (joinY.trans (complement _))).trans Finset.sumEquiv.symm.toEquiv

theorem balanced_count {k : ℕ} (z : Finset (Small k)) (hz : 2*z.card=k) :
    (univ.filter (balanced z)).card = (9*k).choose (9*k/2) := by
  classical
  have cards (a : Pair k) : balanced z a ↔ (encode k a).card = 9*k/2 := by
    change (xWord z a).card=(yWord a).card ↔
      ((a.1.1.disjSum a.1.2).disjSum (yWord a)ᶜ).card=9*k/2
    have bound := (yWord a).card_le_univ
    simp [xWord,yWord,Full,J,Wide,Small,card_compl] at bound ⊢
    omega
  let e := Equiv.subtypeEquiv (p:=balanced z) (q:=fun s : Finset (Xfree k ⊕ Full k) => s.card=9*k/2) (encode k) cards
  calc (univ.filter (balanced z)).card = Fintype.card {a : Pair k // balanced z a} := (Fintype.card_subtype _).symm
       _ = Fintype.card {s : Finset (Xfree k ⊕ Full k) // s.card=9*k/2} := Fintype.card_congr e
       _ = _ := by
         rw [Fintype.card_finset_len]
         congr 1
         simp [Xfree,Full,J,Wide,Small]; omega

private abbrev Payload (k : ℕ) :=
  Finset (Wide k) × Finset (Wide k) × Finset (Wide k) × Finset (Wide k)

/-- Each of the five failures has a tag and a payload of at most eight
k-blocks. The fourth wide word accommodates the one middle word when needed. -/
private def reconstruct {k : ℕ} (z : Finset (Small k)) (s : Fin 5 × Payload k) : Pair k :=
  let (i,a,b,c,d) := s
  if i=0 then ((a,b),((c,z),d))
  else if i=1 then ((a,b),((∅,∅),d))
  else if i=2 then ((a,∅),((b,d.toLeft),c))
  else if i=3 then ((a,c),((b,d.toLeft),∅))
  else ((a,c),((b,d.toLeft),c))

theorem inadmissible_count {k : ℕ} (z : Finset (Small k)) :
    (univ.filter (fun a : Pair k => ¬admissible z a)).card ≤ 5*(2^k)^8 := by
  classical
  have cover : (univ.filter (fun a : Pair k => ¬admissible z a)) ⊆
      univ.image (reconstruct z) := by
    intro a ha
    rw [mem_filter] at ha
    obtain ⟨_,bad⟩ := ha
    obtain ⟨⟨xL,xR⟩,⟨yL,yT⟩,yR⟩ := a
    change ¬(yT ≠ z ∧ yL.disjSum yT ≠ ∅ ∧ xR ≠ ∅ ∧ yR ≠ ∅ ∧ xR ≠ yR) at bad
    rw [mem_image]
    let mid : Finset (Wide k) := yT.disjSum (∅ : Finset (Small k))
    have hm : mid.toLeft=yT := by exact Finset.toLeft_disjSum
    by_cases ht : yT=z
    · exact ⟨(0,xL,xR,yL,yR),mem_univ _,by simp [reconstruct,ht]⟩
    by_cases hj : yL.disjSum yT=∅
    · have hL := congrArg Finset.toLeft hj
      have hT := congrArg Finset.toRight hj
      have nilL : (∅ : Finset (J k)).toLeft=∅ := by ext i; simp
      have nilT : (∅ : Finset (J k)).toRight=∅ := by ext i; simp
      simp only [toLeft_disjSum,toRight_disjSum,nilL,nilT] at hL hT
      exact ⟨(1,xL,xR,∅,yR),mem_univ _,by simp [reconstruct,hL,hT]⟩
    by_cases hx : xR=∅
    · exact ⟨(2,xL,yL,yR,mid),mem_univ _,by simp [reconstruct,hx,hm]⟩
    by_cases hy : yR=∅
    · exact ⟨(3,xL,yL,xR,mid),mem_univ _,by simp [reconstruct,hy,hm]⟩
    have he : xR=yR := by by_contra hn; exact bad ⟨ht,hj,hx,hy,hn⟩
    exact ⟨(4,xL,yL,yR,mid),mem_univ _,by simp [reconstruct,he,hm]⟩
  calc _ ≤ (univ.image (reconstruct z)).card := card_le_card cover
       _ ≤ Fintype.card (Fin 5 × Payload k) := card_image_le.trans_eq card_univ
       _ = _ := by simp [Payload,Wide,Small,pow_add]; ring

/-- A finite, two-sided version of the paper's estimate for B. -/
theorem admissible_window {k : ℕ} (z : Finset (Small k)) (hz : 2*z.card=k) :
    let B := (univ.filter (fun a : Pair k => balanced z a ∧ admissible z a)).card
    (9*k).choose (9*k/2) - 5*(2^k)^8 ≤ B ∧ B ≤ (9*k).choose (9*k/2) := by
  classical
  rw [← balanced_count z hz]
  let s := univ.filter (balanced z)
  have cut := s.card_filter_add_card_filter_not (admissible z)
  have bd : (s.filter (fun a => ¬ admissible z a)).card ≤ 5*(2^k)^8 :=
    (card_le_card (filter_subset_filter _ (subset_univ s))).trans (inadmissible_count z)
  dsimp only
  change _ ≤ _ ∧ _ ≤ s.card
  have h : (univ.filter (fun a : Pair k => balanced z a ∧ admissible z a)) = s.filter (admissible z) := by
    ext a; simp [s]
  rw [h]
  change s.card-5*(2^k)^8 ≤ (s.filter (admissible z)).card ∧ (s.filter (admissible z)).card ≤ s.card
  omega

end PESSAnalysis.RandomPairCount
