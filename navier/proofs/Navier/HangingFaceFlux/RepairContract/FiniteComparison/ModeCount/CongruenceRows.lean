import Navier.HangingFaceFlux.RepairContract.FiniteComparison.ModeCount.CongruenceCertificate

/-! A list evaluation of the integer congruence check.

`IntCongruence.check` evaluates `Cᵀ S C` through `Matrix.mul`; under `decide +kernel` every entry
is a `Finset` sum over `Fin n` with indexed lookups. `rowsCheck n S cols` computes the same
matrix by list dot products in `congruenceRows` (the definitions are `noncomputable` and are
evaluated by `decide +kernel`): the columns of `S C` from the rows of `S` and the stored columns
of `C`, then the rows of `Cᵀ (S C)`, and tests `∑_j |W i j| < 2 |W i i|` on each row.
For symmetric `S`, acceptance implies `check` on `S` and the column-stored matrix `ofCols n cols`
(`check_of_rowsCheck`). -/

open scoped Matrix

namespace Navier.HangingFaceFlux.RepairContract.FiniteComparison.ModeCount

noncomputable section

open Finset Matrix

/-- `∑ k, u k * v k` over two lists, stopping at the end of the shorter one. -/
noncomputable def dotL : List ℤ → List ℤ → ℤ
  | a :: u, b :: v => a * b + dotL u v
  | _, _ => 0

/-- `∑ |a|` over a list, as a natural number. -/
noncomputable def absSumL : List ℤ → ℕ
  | [] => 0
  | a :: u => a.natAbs + absSumL u

/-- Row `m` of the list, counted from index `i`, has `∑_j |r j| < 2 |r (i + m)|`. -/
noncomputable def dominantRows : ℕ → List (List ℤ) → Bool
  | _, [] => true
  | i, r :: rs => decide (absSumL r < 2 * (r.getD i 0).natAbs) && dominantRows (i + 1) rs

/-- The rows of a square matrix as lists. -/
def matrixRows {n : ℕ} (S : Matrix (Fin n) (Fin n) ℤ) : List (List ℤ) :=
  List.ofFn fun k => List.ofFn fun l => S k l

/-- A square matrix stored by columns: entry `(k, j)` is entry `k` of column `j`, zero when the
column or the entry is missing. -/
def ofCols (n : ℕ) (cols : List (List ℤ)) : Matrix (Fin n) (Fin n) ℤ :=
  fun k j => (cols.getD j []).getD k 0

/-- List `j` holds the dot products `dotL r c_j` of every row `r` with column `c_j`; for `n` rows
and `n` columns of length `n` these are the columns of `S C`. -/
def productCols (rows cols : List (List ℤ)) : List (List ℤ) :=
  cols.map fun c => rows.map fun r => dotL r c

/-- List `i` holds the dot products of column `c_i` with every list of `productCols rows cols`;
for `n` rows and `n` columns of length `n` these are the rows of `Cᵀ (S C)`
(`congruenceRows_entry`). -/
def congruenceRows (rows cols : List (List ℤ)) : List (List ℤ) :=
  cols.map fun ci => (productCols rows cols).map fun t => dotL ci t

/-- Number of `i : Fin n` with entry `i` of list `i` of `congruenceRows (matrixRows S) cols`
positive. -/
def rowsPosCount (n : ℕ) (S : Matrix (Fin n) (Fin n) ℤ) (cols : List (List ℤ)) : ℕ :=
  (univ.filter fun i : Fin n => 0 < ((congruenceRows (matrixRows S) cols).getD i []).getD i 0).card

/-- Number of `i : Fin n` with entry `i` of list `i` of `congruenceRows (matrixRows S) cols`
negative. -/
def rowsNegCount (n : ℕ) (S : Matrix (Fin n) (Fin n) ℤ) (cols : List (List ℤ)) : ℕ :=
  (univ.filter fun i : Fin n => ((congruenceRows (matrixRows S) cols).getD i []).getD i 0 < 0).card

/-- The list check: `n` stored columns of length `n` and a dominant congruence. -/
def rowsCheck (n : ℕ) (S : Matrix (Fin n) (Fin n) ℤ) (cols : List (List ℤ)) : Bool :=
  decide (cols.length = n) && cols.all (fun c => decide (c.length = n)) &&
    dominantRows 0 (congruenceRows (matrixRows S) cols)

theorem dotL_eq_sum : ∀ (n : ℕ) (u v : List ℤ), u.length = n → v.length = n →
    dotL u v = ∑ k : Fin n, u.getD k 0 * v.getD k 0
  | 0, [], [], _, _ => by simp [dotL]
  | n + 1, a :: u, b :: v, hu, hv => by
    rw [Fin.sum_univ_succ, dotL, dotL_eq_sum n u v (by simpa using hu) (by simpa using hv)]
    simp

theorem absSumL_eq_sum : ∀ (n : ℕ) (r : List ℤ), r.length = n →
    (absSumL r : ℤ) = ∑ k : Fin n, |r.getD k 0|
  | 0, [], _ => by simp [absSumL]
  | n + 1, a :: r, hr => by
    rw [Fin.sum_univ_succ, absSumL, Nat.cast_add, absSumL_eq_sum n r (by simpa using hr)]
    simp

theorem dominantRows_spec : ∀ (rows : List (List ℤ)) (i : ℕ), dominantRows i rows = true →
    ∀ m < rows.length,
      absSumL (rows.getD m []) < 2 * ((rows.getD m []).getD (i + m) 0).natAbs
  | [], _, _, m, hm => by simp at hm
  | r :: rs, i, h, m, hm => by
    simp only [dominantRows, Bool.and_eq_true, decide_eq_true_eq] at h
    cases m with
    | zero => simpa using h.1
    | succ m =>
      have := dominantRows_spec rs (i + 1) h.2 m (by simpa using hm)
      simpa [Nat.add_assoc, Nat.add_comm 1 m] using this

private theorem getD_of_lt {α : Type*} {l : List α} {i : ℕ} (h : i < l.length) (d : α) :
    l.getD i d = l[i] := by
  rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem h, Option.getD_some]

theorem congruenceRows_entry {n : ℕ} (S : Matrix (Fin n) (Fin n) ℤ) (cols : List (List ℤ))
    (hlen : cols.length = n) (hcol : ∀ c ∈ cols, c.length = n) (i j : Fin n) :
    ((congruenceRows (matrixRows S) cols).getD i []).getD j 0 =
      ((ofCols n cols)ᵀ * S * ofCols n cols) i j := by
  have hi : (i : ℕ) < cols.length := hlen ▸ i.2
  have hj : (j : ℕ) < cols.length := hlen ▸ j.2
  have hci : (cols.getD i []).length = n :=
    hcol _ (by rw [getD_of_lt hi]; exact List.getElem_mem hi)
  have hcj : (cols.getD j []).length = n :=
    hcol _ (by rw [getD_of_lt hj]; exact List.getElem_mem hj)
  have hjT : (j : ℕ) < (productCols (matrixRows S) cols).length := by
    simpa [productCols] using hj
  have hT : (productCols (matrixRows S) cols).getD j [] =
      (matrixRows S).map fun r => dotL r (cols.getD j []) := by
    rw [getD_of_lt hjT]
    simp only [productCols, List.getElem_map]
    rw [getD_of_lt hj]
  have hTlen : ((productCols (matrixRows S) cols).getD j []).length = n := by
    rw [hT, List.length_map, matrixRows, List.length_ofFn]
  have hTk : ∀ k : Fin n, ((productCols (matrixRows S) cols).getD j []).getD k 0 =
      ∑ l : Fin n, S k l * ofCols n cols l j := fun k => by
    rw [hT, getD_of_lt (by simp [matrixRows]), List.getElem_map]
    simp only [matrixRows, List.getElem_ofFn]
    rw [dotL_eq_sum n _ _ (by simp) hcj]
    exact Finset.sum_congr rfl fun l _ => by
      rw [getD_of_lt (by simp), List.getElem_ofFn]
      rfl
  have hiW : (i : ℕ) < (congruenceRows (matrixRows S) cols).length := by
    simpa [congruenceRows] using hi
  have hrow : (congruenceRows (matrixRows S) cols).getD i [] =
      (productCols (matrixRows S) cols).map fun t => dotL (cols.getD i []) t := by
    rw [getD_of_lt hiW]
    simp only [congruenceRows, List.getElem_map]
    rw [getD_of_lt hi]
  rw [hrow, getD_of_lt (by simpa using hjT), List.getElem_map, ← getD_of_lt hjT [],
    dotL_eq_sum n _ _ hci hTlen]
  simp only [hTk, Matrix.mul_apply, transpose_apply, Finset.mul_sum, Finset.sum_mul]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun l _ => Finset.sum_congr rfl fun k _ => by
    change ofCols n cols k i * (S k l * ofCols n cols l j) = _
    ring

/-- Soundness of the list check. If `S` is symmetric and `rowsCheck n S cols` accepts, then
`check` accepts `S` with the column-stored congruence `ofCols n cols`. -/
theorem check_of_rowsCheck {n : ℕ} {S : Matrix (Fin n) (Fin n) ℤ} {cols : List (List ℤ)}
    (hS : ∀ i j, S i j = S j i) (h : rowsCheck n S cols = true) :
    (IntCongruence.mk S (ofCols n cols)).check = true := by
  simp only [rowsCheck, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true] at h
  obtain ⟨⟨hlen, hcol⟩, hdom⟩ := h
  simp only [IntCongruence.check, Bool.and_eq_true, decide_eq_true_eq]
  refine ⟨hS, fun i => ?_⟩
  have hrows : (congruenceRows (matrixRows S) cols).length = n := by
    simp [congruenceRows, hlen]
  have hi := dominantRows_spec _ 0 hdom i (by rw [hrows]; exact i.2)
  have hentry := congruenceRows_entry S cols hlen hcol
  set W := (ofCols n cols)ᵀ * S * ofCols n cols
  have hrlen : ((congruenceRows (matrixRows S) cols).getD i []).length = n := by
    rw [getD_of_lt (by rw [hrows]; exact i.2)]
    simp only [congruenceRows, List.getElem_map, List.length_map, productCols, hlen]
  have hsum := absSumL_eq_sum n _ hrlen
  simp only [hentry] at hsum
  have hdiag : (((congruenceRows (matrixRows S) cols).getD i []).getD (0 + i) 0).natAbs =
      (W i i).natAbs := by
    rw [Nat.zero_add, hentry]
  rw [hdiag] at hi
  have hlt : ((absSumL ((congruenceRows (matrixRows S) cols).getD i []) : ℕ) : ℤ) <
      2 * |W i i| := by
    rw [← Int.natCast_natAbs]
    exact_mod_cast hi
  rw [hsum, ← Finset.add_sum_erase _ _ (mem_univ i)] at hlt
  change ∑ j ∈ univ.erase i, |W i j| < |W i i|
  linarith

/-- Inertia from the list check. If `S` is symmetric and `rowsCheck n S cols` accepts, the form of
`S` cast to `ℝ` has `sigPos = rowsPosCount n S cols` and `sigNeg = rowsNegCount n S cols`. -/
theorem inertia_of_rowsCheck {n : ℕ} {S : Matrix (Fin n) (Fin n) ℤ} {cols : List (List ℤ)}
    (hS : ∀ i j, S i j = S j i) (h : rowsCheck n S cols = true) :
    sigPos (S.map ((↑) : ℤ → ℝ)).toQuadraticForm' = rowsPosCount n S cols ∧
      sigNeg (S.map ((↑) : ℤ → ℝ)).toQuadraticForm' = rowsNegCount n S cols := by
  have hc := check_of_rowsCheck hS h
  simp only [rowsCheck, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true] at h
  obtain ⟨⟨hlen, hcol⟩, -⟩ := h
  have hentry := congruenceRows_entry S cols hlen hcol
  obtain ⟨hp, hn⟩ := (IntCongruence.mk S (ofCols n cols)).inertia_of_check hc
  refine ⟨hp.trans ?_, hn.trans ?_⟩
  · exact congrArg Finset.card (Finset.filter_congr fun i _ => by
      rw [hentry]
      rfl)
  · exact congrArg Finset.card (Finset.filter_congr fun i _ => by
      rw [hentry]
      rfl)

end

end Navier.HangingFaceFlux.RepairContract.FiniteComparison.ModeCount
