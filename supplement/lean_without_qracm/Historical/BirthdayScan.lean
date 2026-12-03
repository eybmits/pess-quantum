module

public import Historical.Birthday
public import Std.Data.TreeMap.Lemmas

@[expose] public section

/-! Classical processing of the two address tapes. The map stores one
representative per ordinary integer key. Each insertion and lookup takes
an ordinary classical address. -/
namespace PESS.PaperBirthday

variable {W A : Type*}

def representativeTable (key : W → Int) : List W → Std.TreeMap Int W
  | [] => ∅
  | x :: xs => (representativeTable key xs).insert (key x) x

private theorem table_sound (key : W → Int) (xs : List W) (k : Int) (w : W)
    (h : (representativeTable key xs)[k]? = some w) : w ∈ xs ∧ key w = k := by
  induction xs with
  | nil => simp [representativeTable] at h
  | cons x xs ih =>
    rw [representativeTable, Std.TreeMap.getElem?_insert] at h
    by_cases he : key x = k
    · simp [he] at h
      subst w
      exact ⟨by simp,he⟩
    · have hc : compare (key x) k ≠ .eq := by simpa using he
      simp [hc] at h
      exact ⟨List.mem_cons_of_mem x (ih h).1,(ih h).2⟩

private theorem table_total (key : W → Int) (xs : List W) (w : W) (h : w ∈ xs) :
    ((representativeTable key xs)[key w]?).isSome := by
  induction xs with
  | nil => simp at h
  | cons x xs ih =>
    rw [representativeTable, Std.TreeMap.getElem?_insert]
    by_cases he : key x = key w
    · simp [he]
    · have hc : compare (key x) (key w) ≠ .eq := by simpa using he
      simpa [hc] using ih ((List.mem_cons.mp h).resolve_left (by rintro rfl; exact he rfl))

/-- Build one map, then check each retained input against its representative. -/
def findWitnessPair [DecidableEq W] (key : W → Int) (xs : List W) : Option (W × W) :=
  let table := representativeTable key xs
  xs.findSome? (fun x => (table[key x]?).bind (fun y => if x = y then none else some (x,y)))

theorem findWitnessPair_sound [DecidableEq W] (key : W → Int) (xs : List W) {z : W × W}
    (h : findWitnessPair key xs = some z) :
    z.1 ∈ xs ∧ z.2 ∈ xs ∧ z.1 ≠ z.2 ∧ key z.1 = key z.2 := by
  obtain ⟨x,hx,hfind⟩ := List.exists_of_findSome?_eq_some h
  cases ht : (representativeTable key xs)[key x]? with
  | none => simp [ht] at hfind
  | some y =>
    by_cases he : x = y
    · subst y; simp [ht] at hfind
    · simp [ht,he] at hfind
      subst z
      exact ⟨hx,(table_sound key xs _ _ ht).1,he,(table_sound key xs _ _ ht).2.symm⟩

theorem findWitnessPair_complete [DecidableEq W] (key : W → Int) (xs : List W) {x y : W}
    (hx : x ∈ xs) (hy : y ∈ xs) (hne : x ≠ y) (heq : key x = key y) :
    (findWitnessPair key xs).isSome := by
  have ht := table_total key xs x hx
  cases he : (representativeTable key xs)[key x]? with
  | none => simp [he] at ht
  | some z =>
    apply List.findSome?_isSome_iff.mpr
    by_cases h : x = z
    · have hz : y ≠ z := by rintro rfl; exact hne h
      exact ⟨y,hy,by simp [← heq,he,hz]⟩
    · exact ⟨x,hx,by simp [he,h]⟩

def decodedTapes {k : ℕ} (decode : A → Option W) (w : (Fin k → A) × (Fin k → A)) :
    List W := ((List.ofFn w.1) ++ (List.ofFn w.2)).filterMap decode

theorem scan_birthday [Fintype A] [DecidableEq A] [Nonempty A] [DecidableEq W]
    {J u k : ℕ} (hJ : 0 < J) (group : Fin J → Finset A)
    (size : ∀ i, u ≤ (group i).card) (separate : ∀ i j, i ≠ j → Disjoint (group i) (group j))
    (budget : (Fintype.card A)^2 ≤ J*(k*(u/2))^2)
    (decode : A → Option W) (key : W → Int)
    (groupSound : ∀ i x, x ∈ group i → ∀ y, y ∈ group i → x ≠ y →
      ∃ X Y, decode x = some X ∧ decode y = some Y ∧ X ≠ Y ∧ key X = key Y) :
    (1:ℝ)/5 ≤ (PrimeHash.uniformLaw ((Fin k → A) × (Fin k → A))).mass
      (fun w => (findWitnessPair key (decodedTapes decode w)).isSome) := by
  apply (covered_bin_birthday hJ group size separate budget decode key groupSound).trans
  apply DenseAlgorithmSampling.mass_mono
  rintro w ⟨i,j,x,y,hx,hy,hne,heq⟩
  apply findWitnessPair_complete key _ _ _ hne heq
  · exact List.mem_filterMap.mpr ⟨_,List.mem_append_left _ (List.mem_ofFn.mpr ⟨i,rfl⟩),hx⟩
  · exact List.mem_filterMap.mpr ⟨_,List.mem_append_right _ (List.mem_ofFn.mpr ⟨j,rfl⟩),hy⟩

end PESS.PaperBirthday
