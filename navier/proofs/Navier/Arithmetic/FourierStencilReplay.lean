import Navier.Arithmetic.SparseColumn
import Navier.Arithmetic.FourierStencil

/-! Replay the archived inverse using the generated sparse Fourier columns. -/

namespace Navier.FourierStencil

open SteadyInverseFixture FiniteFourierInverseReplay

set_option autoImplicit false

/-- Generate each column once and reuse it across all rows of the inverse candidate. -/
def cachedProduct (P : Matrix Coordinate Coordinate ℤ) : CachedMatrix :=
  let columns := Vector.ofFn generate
  cacheMatrix fun i j =>
    (columns[(coordinateIndex j).val].map (fun e => P i (coordinateAt e.1) * e.2)).sum

@[simp] theorem cachedEntry_cachedProduct (P : Matrix Coordinate Coordinate ℤ) :
    cachedEntry (cachedProduct P) = P * jacobianNumerator := by
  funext i j
  simp only [cachedProduct, cachedEntry_cacheMatrix, Vector.getElem_ofFn,
    generate_eq_entries, Matrix.mul_apply]
  let coords : Fin 372 ≃ Coordinate :=
    ⟨coordinateAt, coordinateIndex, coordinateIndex_at, coordinateAt_index⟩
  refine (SparseColumn.contract_eq_sum (entries (coordinateIndex j))
    (fun k => P i (coordinateAt k)) (fun k => jacobianNumerator (coordinateAt k) j)
    (entries_rows_nodup _) ?_).trans (coords.sum_comp (fun k => P i k * jacobianNumerator k j))
  intro k x
  simp only [mem_entries, coefficient, coordinateAt_index]

/-- Cache the decoded candidate, its product with the stencil, and the exact remainders. -/
def scan (archive : Archive) : Bounds :=
  let candidate := cacheMatrix archive.numerator
  let product := cachedProduct (cachedEntry candidate)
  let remainders := cacheMatrix fun i j =>
    (Q : ℤ) * (D : ℤ) * (if i = j then 1 else 0) - cachedEntry product i j
  scanEntries (fun i j => (cachedEntry remainders i j).natAbs * weight i * (W / weight j))
    (inverseEntry (cachedEntry candidate) weight)

theorem scan_eq (archive : Archive) : scan archive = archive.scan := by
  rw [archive.scan_eq]
  simp only [scan, cachedEntry_cacheMatrix, cachedEntry_cachedProduct, Matrix.mul_apply, scanBounds]
  rfl

/-- Check both comparisons against the bounds computed by the sparse replay. -/
def check (archive : Archive) : Option (CheckedArchive archive) :=
  let bounds := scan archive
  if h : bounds.residualPass ∧ bounds.inversePass then
    some ⟨bounds, by
      dsimp only [bounds] at h ⊢
      rw [scan_eq] at h ⊢
      exact archive.replay_of_scan h.1 h.2⟩
  else none

theorem check_eq (archive : Archive) : check archive = archive.check := by
  simp only [check, Archive.check, scan_eq]

end Navier.FourierStencil
