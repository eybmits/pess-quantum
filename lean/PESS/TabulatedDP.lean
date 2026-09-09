import PESS.ModularDP

/-!
Memoized modular subset-sum table construction.

Each recursive call constructs the shorter suffix once and retains its current
row. The next row is an `Array.ofFn` whose cell expression performs two lookups
in that retained row. No cell recursively re-evaluates `ModularDP.count`.

The theorems establish exact entries, dimensions, and the total number of
retained count cells. They do not establish arithmetic bit costs, a compiled
RAM cost semantics, or a coherent reversible QRAQM circuit.
-/
namespace PESS.TabulatedDP
open ModularDP

/-- Canonical array index for a signed residue. -/
def residueIndex (p : ℕ) (t : ℤ) : ℕ := (t % p).toNat

/-- Total lookup; under the positive-modulus and row-size invariants the
out-of-bounds default is never used. -/
def lookup (p : ℕ) (row : Array ℕ) (t : ℤ) : ℕ :=
  (row[residueIndex p t]?).getD 0

/-- The empty suffix has one representation of zero and none elsewhere. -/
def initial (p : ℕ) : Array ℕ :=
  Array.ofFn fun a : Fin p => if a.val = 0 then 1 else 0

/-- One table row, using two entries of the supplied previous row per cell. -/
def advance (p : ℕ) (w : ℤ) (previous : Array ℕ) : Array ℕ :=
  Array.ofFn fun a : Fin p =>
    lookup p previous (a.val : ℤ) + lookup p previous ((a.val : ℤ) - w)

/-- A current row together with all strictly shorter suffix rows. -/
structure Table where
  current : Array ℕ
  previous : List (Array ℕ)

/-- Actual memoized row construction. The recursive result is bound once,
and every new cell reads from its stored `current` array. -/
def tabulate (p : ℕ) : List ℤ → Table
  | [] => ⟨initial p, []⟩
  | w :: ws =>
      let shorter := tabulate p ws
      ⟨advance p w shorter.current, shorter.current :: shorter.previous⟩

/-- All retained arrays, in order from the complete input to the empty suffix. -/
def rows (table : Table) : List (Array ℕ) := table.current :: table.previous

@[simp] theorem initial_size (p : ℕ) : (initial p).size = p := by
  simp [initial]

@[simp] theorem advance_size (p : ℕ) (w : ℤ) (previous : Array ℕ) :
    (advance p w previous).size = p := by
  simp [advance]

/-- Reduction of a signed integer yields a valid physical table index. -/
theorem residueIndex_lt (p : ℕ) (hp : 0 < p) (t : ℤ) :
    residueIndex p t < p := by
  have hpz : (0 : ℤ) < p := by omega
  exact (Int.toNat_lt (Int.emod_nonneg t (by omega))).mpr
    (Int.emod_lt_of_pos t hpz)

theorem residueIndex_cast (p : ℕ) (hp : 0 < p) (t : ℤ) :
    (residueIndex p t : ℤ) = t % p := by
  exact Int.toNat_of_nonneg (Int.emod_nonneg t (by omega))

/-- A canonical residue already in [0,p) is not changed by indexing. -/
theorem residueIndex_of_fin (p : ℕ) (a : Fin p) :
    residueIndex p (a.val : ℤ) = a.val := by
  simp only [residueIndex]
  rw [Int.emod_eq_of_lt (by omega) (by exact_mod_cast a.isLt)]
  simp

/-- Lookup into an `ofFn` row accesses its intended cell. -/
theorem lookup_ofFn (p : ℕ) (hp : 0 < p) (f : Fin p → ℕ) (t : ℤ) :
    lookup p (Array.ofFn f) t = f ⟨residueIndex p t, residueIndex_lt p hp t⟩ := by
  simp [lookup, Array.getElem?_ofFn, residueIndex_lt p hp t]

/-- The initial row agrees with the exact modular empty-subset count. -/
theorem lookup_initial (p : ℕ) (hp : 0 < p) (t : ℤ) :
    lookup p (initial p) t = count p [] t := by
  rw [initial, lookup_ofFn p hp]
  simp only [count]
  have he : residueIndex p t = 0 ↔ t % p = 0 := by
    have hc := residueIndex_cast p hp t
    omega
  simp [he]

/-- If the previous row stores the shorter suffix counts, one `advance`
constructs every count for the longer suffix correctly. -/
theorem lookup_advance (p : ℕ) (hp : 0 < p) (w : ℤ) (ws : List ℤ)
    (previous : Array ℕ) (h : ∀ t : ℤ, lookup p previous t = count p ws t)
    (t : ℤ) :
    lookup p (advance p w previous) t = count p (w :: ws) t := by
  rw [advance, lookup_ofFn p hp]
  simp only [h, count]
  rw [count_congr p ws (residueIndex p t : ℤ) t (by
    rw [residueIndex_cast p hp]; simp)]
  congr 1
  apply count_congr
  rw [residueIndex_cast p hp]
  simp [Int.sub_emod]

/-- Every cell of the memoized table has the exact intended count. -/
theorem tabulate_correct (p : ℕ) (hp : 0 < p) (ws : List ℤ) (t : ℤ) :
    lookup p (tabulate p ws).current t = count p ws t := by
  induction ws generalizing t with
  | nil => exact lookup_initial p hp t
  | cons w ws ih => exact lookup_advance p hp w ws _ ih t

@[simp] theorem tabulate_current_size (p : ℕ) (ws : List ℤ) :
    (tabulate p ws).current.size = p := by
  cases ws <;> simp [tabulate]

/-- The retained rows are exactly the array for each indexed suffix. -/
theorem rows_eq_suffix_arrays (p : ℕ) (ws : List ℤ) :
    rows (tabulate p ws) = ws.tails.map (fun suffix => (tabulate p suffix).current) := by
  induction ws with
  | nil => simp [rows, tabulate, List.tails]
  | cons w ws ih =>
      change (advance p w (tabulate p ws).current) :: rows (tabulate p ws) = _
      rw [ih]
      simp [List.tails, tabulate]

/-- The stored table contains precisely m+1 rows, including the empty suffix. -/
theorem rows_length (p : ℕ) (ws : List ℤ) :
    (rows (tabulate p ws)).length = ws.length + 1 := by
  induction ws with
  | nil => rfl
  | cons w ws ih =>
      change (rows (tabulate p ws)).length + 1 = (w :: ws).length + 1
      rw [ih]
      rfl

/-- Every retained row has exactly p count cells. -/
theorem retained_row_size (p : ℕ) (ws : List ℤ) (row : Array ℕ)
    (h : row ∈ rows (tabulate p ws)) : row.size = p := by
  rw [rows_eq_suffix_arrays, List.mem_map] at h
  obtain ⟨suffix, _, hrow⟩ := h
  rw [← hrow]
  exact tabulate_current_size p suffix

/-- Total retained count cells, obtained by summing the actual array sizes. -/
def retainedCells (table : Table) : ℕ := ((rows table).map Array.size).sum

/-- Actual constructed and retained count arrays contain (m+1)p cells.
This is an entry-count statement, not a claim about arithmetic or gate time. -/
theorem retainedCells_eq (p : ℕ) (ws : List ℤ) :
    retainedCells (tabulate p ws) = (ws.length + 1) * p := by
  induction ws with
  | nil => simp [retainedCells, rows, tabulate]
  | cons w ws ih =>
      change (advance p w (tabulate p ws).current).size +
        retainedCells (tabulate p ws) = ((w :: ws).length + 1) * p
      rw [advance_size, ih]
      simp [Nat.add_mul, Nat.add_assoc, Nat.add_comm]

/-- Array of all suffix rows, suitable for indexed access by a caller. -/
def tableArray (p : ℕ) (ws : List ℤ) : Array (Array ℕ) :=
  (rows (tabulate p ws)).toArray

@[simp] theorem tableArray_size (p : ℕ) (ws : List ℤ) :
    (tableArray p ws).size = ws.length + 1 := by
  simp [tableArray, rows_length]

/-- The outer array preserves the suffix index of every stored row. -/
theorem tableArray_entry (p : ℕ) (ws suffix : List ℤ) (i : ℕ)
    (h : ws.tails[i]? = some suffix) :
    (tableArray p ws)[i]? = some (tabulate p suffix).current := by
  simp only [tableArray, List.getElem?_toArray, rows_eq_suffix_arrays,
    List.getElem?_map, h]
  rfl

/-- Indexed suffix-row lookup is exactly the mathematical count table interface. -/
theorem suffix_lookup_correct (p : ℕ) (hp : 0 < p)
    (ws suffix : List ℤ) (i : ℕ) (t : ℤ)
    (h : ws.tails[i]? = some suffix) :
    lookup p (((tableArray p ws)[i]?).getD #[]) t = count p suffix t := by
  rw [tableArray_entry p ws suffix i h]
  exact tabulate_correct p hp suffix t

end PESS.TabulatedDP
