import Mhd.Certificates.FractionFree
import Mathlib.Data.Fin.VecNotation

/-! Kernel regressions for fraction-free elimination and flat quotient traces. -/

namespace Mhd.Certificates.FractionFree.Tests

/-- The arbitrary values below the diagonal must have no effect. -/
private def small : Fin 3 → Fin 3 → ℤ :=
  ![![2, 1, -1], ![89, 3, 1], ![37, 12, 4]]

theorem exact_trace : check small [5, 3, 7, 13] = true := by decide +kernel
theorem exact_recomputed : recompute small = true := by decide +kernel

/-- Swapping the sign of the off-diagonal leaves all pivots unchanged. -/
theorem corrupted_trace : check small [5, -3, 7, 13] = false := by decide +kernel
theorem corrupted_final_quotient : check small [5, 3, 7, 14] = false := by decide +kernel
theorem missing_quotient : check small [5, 3, 7] = false := by decide +kernel
theorem trailing_quotient : check small [5, 3, 7, 13, 0] = false := by decide +kernel

/-- An invalid intermediate divisor makes 3 / 2 truncate to a positive integer.
The local multiplication check still rejects that quotient. -/
theorem nonexact_division :
    stepCheck 2 ![![1, 0], ![0, 3]] ![![3 / 2]] = false := by decide +kernel

theorem zero_divisor :
    stepCheck 0 ![![1, 1], ![0, 1]] ![![1]] = false := by decide +kernel

theorem negative_divisor :
    stepCheck (-1) ![![1, 0], ![0, -1]] ![![1]] = false := by decide +kernel

theorem negative_pivot : check ![![-1]] [] = false := by decide +kernel
theorem zero_final_pivot : check ![![1, 1], ![0, 1]] [0] = false := by decide +kernel
theorem empty_input : check (n := 0) 0 [] = false := by decide +kernel

/-- For I + 11ᵀ the successive quotient matrices have constant off-diagonal 1
and diagonal 3, 4, ..., 9. Each row starts with its diagonal entry. -/
private def dense (i j : Fin 8) : ℤ := if i = j then 2 else 1

private def denseTrace : List ℤ :=
  (List.range 7).flatMap fun k =>
    (List.range (7 - k)).flatMap fun i => ((k : ℤ) + 3) :: List.replicate (6 - k - i) 1

theorem length_eight : traceLength 8 = 84 := by decide +kernel
theorem dense_trace : check dense denseTrace = true := by decide +kernel
theorem dense_recomputed : recompute dense = true := by decide +kernel

theorem dense_pos (x : Fin 8 → ℝ) (hx : x ≠ 0) : 0 < PositiveDefinite.quad dense x :=
  PositiveDefinite.quad_pos (check_sound dense_trace) x hx

end Mhd.Certificates.FractionFree.Tests
