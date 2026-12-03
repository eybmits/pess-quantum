import PESSProof.Affine
import PESSProof.Fibers
import PESSProof.Integer

/-! Application of the finite fiber theorems to explicit boolean words,
a checked signed affine decoder, and its finite address range. -/
namespace PESSProof.AffineSearch

open Affine

/-- Coordinates are first the outside block, then the valuation-sorted pivots. -/
def splitMask (d : Nat) (x : List Bool) : Word := ⟨x.take d, x.drop d⟩

def words (d h : Nat) : List Word := (Integer.masks (d+h)).map (splitMask d)

private theorem split_inj (d : Nat) {x y : List Bool} (h : splitMask d x = splitMask d y) : x = y := by
  simpa [splitMask] using congrArg (fun w => w.outside ++ w.inside) h

theorem words_nodup (d h : Nat) : (words d h).Nodup := by
  apply List.pairwise_map.mpr
  exact (Integer.masks_nodup _).imp (fun hn he => hn (split_inj d he))

theorem words_length (d h : Nat) : (words d h).length = 2^(d+h) := by
  simp [words, Integer.masks_length]

theorem mem_words (d h : Nat) (w : Word) : w ∈ words d h ↔ w.outside.length=d ∧ w.inside.length=h := by
  constructor
  · rintro hx
    obtain ⟨x,hm,rfl⟩ := List.mem_map.mp hx
    have hl := (Integer.mem_masks_iff _ _).mp hm
    simp [splitMask,hl]
  · obtain ⟨o,i⟩ := w
    rintro ⟨ho,hi⟩
    change o.length = d at ho
    change i.length = h at hi
    subst d; subst h
    apply List.mem_map.mpr
    exact ⟨o++i,(Integer.mem_masks_iff _ _).mpr (by simp),by simp [splitMask]⟩

abbrev domain (o : List Int) (ps : List Pivot) := words o.length ps.length
abbrev codes (o : List Int) (ps : List Pivot) := addresses o.length ps.length
abbrev key (o : List Int) (ps : List Pivot) := Affine.total o ps

theorem complete (a : Int) (o : List Int) (ps : List Pivot) (hc : Certified a ps) :
    Fibers.Complete (domain o ps) (key o ps) (codes o ps) (decode a o ps) := by
  intro w hw ban hban
  obtain ⟨hl,hr⟩ := (mem_words _ _ _).mp hw
  exact witness_covered a o ps _ ban w hc ⟨hl,hr,rfl,Ne.symm hban⟩

/-- If two different actual assignments attain a target, the concrete two-pass
search returns a verified colliding pair, with the first answer excluded in pass two. -/
theorem recover_pair (a : Int) (o : List Int) (ps : List Pivot) (hc : Certified a ps)
    (t : Int) {x y : Word} (hx : x ∈ domain o ps) (hy : y ∈ domain o ps)
    (hxt : key o ps x = t) (hyt : key o ps y = t) (hne : x ≠ y) :
    ∃ u v, Fibers.recover (domain o ps) (key o ps) (codes o ps) (decode a o ps) t = some (u,v) ∧
      u ∈ domain o ps ∧ v ∈ domain o ps ∧ key o ps u = t ∧ key o ps v = t ∧ u ≠ v :=
  Fibers.recover_of_pair (complete a o ps hc) hx hy hxt hyt hne

theorem deficit_le_marks (a : Int) (o : List Int) (ps : List Pivot) (hc : Certified a ps)
    (keys : List Int) (hn : keys.Nodup) (hv : ∀ x ∈ domain o ps, key o ps x ∈ keys) :
    Fibers.deficit (domain o ps) (key o ps) keys ≤
    Fibers.markedPairs (domain o ps) (key o ps) (codes o ps) (decode a o ps) :=
  Fibers.deficit_le_markedPairs _ _ _ _ _ (words_nodup _ _) hn hv (complete a o ps hc)

private theorem occupied_le_length {K : Type} (ks : List K) (f : K → Nat) :
    Fibers.occupied ks f ≤ ks.length := by
  induction ks with
  | nil => simp [Fibers.occupied,Fibers.total]
  | cons k ks ih =>
    change (if f k = 0 then 0 else 1) + Fibers.occupied ks f ≤ ks.length + 1
    split <;> omega

private theorem total_positive {T : Type} (xs : List T) (f : T → Nat)
    (hp : 0 < Fibers.total xs f) : ∃ x ∈ xs, 0 < f x := by
  induction xs with
  | nil => contradiction
  | cons x xs ih =>
    by_cases h : 0 < f x
    · exact ⟨x,by simp,h⟩
    · obtain ⟨z,hz,hf⟩ := ih (by change 0 < f x + Fibers.total xs f at hp; omega)
      exact ⟨z,by simp [hz],hf⟩

abbrev weightList (o : List Int) (ps : List Pivot) := o ++ ps.map Pivot.weight

def keyRange (bound : Int) : List Int := (List.range (bound.toNat+1)).map (fun n : Nat => (n : Int))

private theorem selected_bounds {T : Type} (f : T → Int) (xs : List T) (bs : List Bool)
    (h : ∀ x ∈ xs, 0 ≤ f x) : 0 ≤ selected f xs bs ∧ selected f xs bs ≤ (xs.map f).sum := by
  induction xs generalizing bs with
  | nil => simp [selected]
  | cons x xs ih =>
    have hx := h x (by simp)
    have ht := ih [] (fun y hy => h y (List.mem_cons_of_mem _ hy))
    cases bs with
    | nil => simp [selected] at ht ⊢; omega
    | cons b bs =>
      obtain ⟨h0,hs⟩ := ih bs (fun y hy => h y (List.mem_cons_of_mem _ hy))
      cases b <;> simp [selected] <;> omega

private theorem keyRange_nodup (b : Int) : (keyRange b).Nodup := by
  apply List.pairwise_map.mpr
  exact (List.nodup_range (n := b.toNat+1)).imp (fun hn he => hn (by omega))

private theorem key_in_range (o : List Int) (ps : List Pivot) (w : Word)
    (pos : ∀ a ∈ weightList o ps, 0 ≤ a) : key o ps w ∈ keyRange (weightList o ps).sum := by
  have ho := selected_bounds id o w.outside (fun x hx => pos x (List.mem_append_left _ hx))
  have hp := selected_bounds Pivot.weight ps w.inside
    (fun x hx => pos _ (List.mem_append_right _ (List.mem_map.mpr ⟨_,hx,rfl⟩)))
  simp only [List.map_id_fun,id_eq] at ho
  let m := key o ps w
  have hm : 0 ≤ m := by unfold m key Affine.total; omega
  have hs : m ≤ (weightList o ps).sum := by
    simp only [weightList,List.sum_append_int]; unfold m key Affine.total; omega
  apply List.mem_map.mpr
  exact ⟨m.toNat,List.mem_range.mpr (by omega),Int.toNat_of_nonneg hm⟩

/-- The strict pigeonhole promise produces a strictly positive number of concrete
verified flat pairs. The classical fiber argument does not use a time model. -/
theorem integer_positive_marks (a : Int) (o : List Int) (ps : List Pivot) (hc : Certified a ps)
    (pos : ∀ x ∈ weightList o ps, 0 ≤ x)
    (promise : (weightList o ps).sum.toNat + 1 < 2^(o.length+ps.length)) :
    0 < Fibers.markedPairs (domain o ps) (key o ps) (codes o ps) (decode a o ps) := by
  let ks := keyRange (weightList o ps).sum
  have hv := deficit_le_marks a o ps hc ks (keyRange_nodup _) (fun w _ => key_in_range o ps w pos)
  have ho := occupied_le_length ks (Fibers.size (domain o ps) (key o ps))
  have hk : ks.length = (weightList o ps).sum.toNat+1 := by simp [ks,keyRange]
  have hw := words_length o.length ps.length
  change (words o.length ps.length).length - Fibers.occupied ks (Fibers.size (domain o ps) (key o ps)) ≤ _ at hv
  omega

/-- Extract an actual input/address mark and verified pair on a promised input. -/
theorem integer_mark_witness (a : Int) (o : List Int) (ps : List Pivot) (hc : Certified a ps)
    (pos : ∀ x ∈ weightList o ps, 0 ≤ x)
    (promise : (weightList o ps).sum.toNat + 1 < 2^(o.length+ps.length)) :
    ∃ x ∈ domain o ps, ∃ c ∈ codes o ps, ∃ y ∈ domain o ps,
      decode a o ps (key o ps x) (some x) c = some y ∧ key o ps y = key o ps x ∧ y ≠ x := by
  have hp := integer_positive_marks a o ps hc pos promise
  obtain ⟨x,hx,hh⟩ := total_positive _ _ hp
  obtain ⟨c,hhc,hm⟩ := total_positive _ _ hh
  cases he : decode a o ps (key o ps x) (some x) c with
  | none => simp [Fibers.mark,he] at hm
  | some y =>
    have hy := (decode_sound a o ps _ _ c y he).2
    exact ⟨x,hx,c,hhc,y,(mem_words _ _ _).mpr ⟨hy.1,hy.2.1⟩,he,hy.2.2.1,
      fun ee => hy.2.2.2 (congrArg some ee.symm)⟩

/-- Move a mask when the head is held fixed and the remaining slots are reordered. -/
private def onTail (f : List Bool → List Bool) : List Bool → List Bool
  | [] => []
  | b :: bs => b :: f bs

private theorem onTail_inj {f : List Bool → List Bool}
    (hf : ∀ x y, f x = f y → x=y) : ∀ x y, onTail f x = onTail f y → x=y := by
  intro x y he
  cases x <;> cases y <;> simp_all [onTail]
  rename_i x xs y ys
  exact hf _ _ he.2

private def swapHead : List Bool → List Bool
  | x :: y :: xs => y :: x :: xs
  | xs => xs

private theorem swapHead_twice (x : List Bool) : swapHead (swapHead x) = x := by
  cases x with
  | nil => rfl
  | cons a as => cases as <;> rfl

/-- Every permutation of the input slots acts by an injective permutation
of masks which transports lengths and signed subset sums. Repeated weights need
no special treatment, since this proof swaps slots together with their bits. -/
theorem perm_transport {src dst : List Int} (hp : src.Perm dst) :
    ∃ f : List Bool → List Bool, (∀ x y, f x = f y → x=y) ∧
      ∀ x, x.length = src.length → (f x).length = dst.length ∧
        selected id dst (f x) = selected id src x := by
  induction hp with
  | nil => exact ⟨id,fun _ _ h => h,fun _ h => ⟨h,rfl⟩⟩
  | cons w perm ih =>
    obtain ⟨f,hf,hs⟩ := ih
    refine ⟨onTail f,onTail_inj hf,?_⟩
    intro x hx
    cases x with
    | nil => simp at hx
    | cons b bs =>
      obtain ⟨hl,hh⟩ := hs bs (by simpa using hx)
      simp [onTail,selected,hl,hh]
  | swap x y ws =>
    refine ⟨swapHead,fun a b he => by simpa [swapHead_twice] using congrArg swapHead he,?_⟩
    intro xs hl
    cases xs with
    | nil => simp at hl
    | cons a as => cases as with
      | nil => simp at hl
      | cons b bs => simp [swapHead,selected] at hl ⊢; omega
  | trans p q ih₁ ih₂ =>
    obtain ⟨f,hf,hs⟩ := ih₁
    obtain ⟨g,hg,ht⟩ := ih₂
    refine ⟨g ∘ f,fun x y he => hf _ _ (hg _ _ he),?_⟩
    intro x hx
    obtain ⟨hl,he⟩ := hs x hx
    obtain ⟨hm,hh⟩ := ht _ hl
    exact ⟨hm,hh.trans he⟩

private theorem perm_sum_int {xs ys : List Int} (h : xs.Perm ys) : xs.sum = ys.sum := by
  induction h with
  | nil => rfl
  | cons _ _ ih => simp [ih]
  | swap => simp [List.sum_cons]; omega
  | trans _ _ h₁ h₂ => exact h₁.trans h₂

private theorem selected_append (o : List Int) (bs : List Bool) (ps : List Int) (ins : List Bool)
    (h : bs.length = o.length) : selected id (o++ps) (bs++ins) = selected id o bs + selected id ps ins := by
  induction o generalizing bs with
  | nil => cases bs <;> simp_all [selected]
  | cons w ws ih =>
    cases bs with
    | nil => simp at h
    | cons b bs =>
      have ht := ih bs (by simpa using h)
      simp [selected,ht,Int.add_assoc]

private theorem selected_pivots (ps : List Pivot) (bs : List Bool) :
    selected id (ps.map Pivot.weight) bs = selected Pivot.weight ps bs := by
  induction ps generalizing bs with
  | nil => rfl
  | cons a ps ih => cases bs <;> simp [selected,ih]

def mergeMask (w : Word) := w.outside ++ w.inside

theorem merged_sum (o : List Int) (ps : List Pivot) (w : Word) (hw : w ∈ domain o ps) :
    selected id (weightList o ps) (mergeMask w) = key o ps w := by
  exact (selected_append _ _ _ _ ((mem_words _ _ _).mp hw).1).trans
    (congrArg _ (selected_pivots ps w.inside))

private theorem mask_roundtrip (d h : Nat) (w : Word) (hw : w ∈ words d h) :
    splitMask d (mergeMask w) = w := by
  obtain ⟨o,i⟩ := w
  have ho := ((mem_words _ _ _).mp hw).1
  change o.length = d at ho
  subst d; simp [mergeMask,splitMask]

private def castWeights (ws : List Nat) := ws.map (fun z : Nat => (z : Int))

private theorem cast_sum (ws : List Nat) : (castWeights ws).sum = (ws.sum : Int) := by
  induction ws with
  | nil => rfl
  | cons a as ih => simpa [castWeights] using congrArg (fun z : Int => (a:Int)+z) ih

private theorem cast_selection (ws : List Nat) (xs : List Bool) :
    selected id (castWeights ws) xs = (Integer.selectedSum ws xs : Int) := by
  induction ws generalizing xs with
  | nil => rfl
  | cons a as ih =>
    cases xs with
    | nil => rfl
    | cons b bs => cases b <;> simpa [castWeights,selected,Integer.selectedSum] using
        (show _ from ih bs)

/-- The positive integer promise in the original coordinate order gives a
marked address, and the word it returns yields an actual solution in that order.
The transport function is induced by the supplied permutation of weight slots. -/
theorem promised_input_order (ws : List Nat) (a : Int) (o : List Int) (ps : List Pivot)
    (hc : Certified a ps) (hp : (weightList o ps).Perm (ws.map (fun z : Nat => (z:Int))))
    (prom : Integer.Promise ws) :
    ∃ f : List Bool → List Bool, (∀ u v, f u = f v → u=v) ∧
      ∃ x ∈ domain o ps, ∃ c ∈ codes o ps, ∃ y ∈ domain o ps,
      decode a o ps (key o ps x) (some x) c = some y ∧
      Integer.Solution ws (f (mergeMask x), f (mergeMask y)) := by
  have sumEq := (perm_sum_int hp).trans (cast_sum ws)
  have lenEq : o.length + ps.length = ws.length := by simpa [weightList] using hp.length_eq
  have nonneg : ∀ z ∈ weightList o ps, 0 ≤ z := by
    intro z hz
    obtain ⟨i,_,rfl⟩ := List.mem_map.mp (hp.mem_iff.mp hz)
    omega
  have bound : (weightList o ps).sum.toNat + 1 < 2^(o.length+ps.length) := by
    simpa [sumEq,lenEq,Integer.Promise] using prom
  obtain ⟨x,hx,c,ha,y,hy,hd,heq,hne⟩ := integer_mark_witness a o ps hc nonneg bound
  obtain ⟨f,hf,ht⟩ := perm_transport hp
  have mlen (w : Word) (hw : w ∈ domain o ps) : (mergeMask w).length = (weightList o ps).length := by
    obtain ⟨hl,hr⟩ := (mem_words _ _ _).mp hw
    simp [mergeMask,weightList,hl,hr]
  obtain ⟨xl,xs⟩ := ht _ (mlen _ hx)
  obtain ⟨yl,ys⟩ := ht _ (mlen _ hy)
  have tx := (cast_selection ws (f (mergeMask x))).symm.trans (xs.trans (merged_sum _ _ _ hx))
  have ty := (cast_selection ws (f (mergeMask y))).symm.trans (ys.trans (merged_sum _ _ _ hy))
  refine ⟨f,hf,x,hx,c,ha,y,hy,hd,by simpa using xl,by simpa using yl,?_,?_⟩
  · intro e
    have hxy := congrArg (splitMask o.length) (hf _ _ e)
    rw [mask_roundtrip _ _ _ hx, mask_roundtrip _ _ _ hy] at hxy
    exact hne hxy.symm
  · change Integer.selectedSum ws (f (mergeMask x)) = Integer.selectedSum ws (f (mergeMask y))
    omega

end PESSProof.AffineSearch
