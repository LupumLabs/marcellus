import Navier.Stokes3ArchivedRowMaximumCapture.ArchivedResidualPricesGrouping

/-! Checked cached projection and directed Q80 prices for the sparse residual evaluator. -/

namespace NavierStokes3ArchivedRowMaximumCapture.ArchivedResidual

open Navier.Stokes3Analytic Navier.Stokes3Analytic.Reference
open Supplier
open ArchivedCorrection (ArchiveRow RawIndex)

set_option autoImplicit false

private def convectionOf (b : Fin 4 → Fin 4 → Fin 3 → ℚ) (d : Fin 7) : Fin 3 → ℚ :=
  (1 / 15 : ℚ) • ![b 0 0, b 0 1 + b 1 0, b 0 2 + b 1 1 + b 2 0,
    b 0 3 + b 1 2 + b 2 1 + b 3 0, b 1 3 + b 2 2 + b 3 1,
    b 2 3 + b 3 2, b 3 3] d

/-- The cached rational evaluator keeps the original derivative and diagonal/force. -/
def cachedEvaluate (rows : List ArchiveRow) (tables : Fin 4 → Fin 4 → List Tagged)
    (d : Fin 7) (m : RawIndex) : Parts :=
  { evaluate rows d m.mode with
    convection := convectionOf (fun p q => project m.mode (vector (readBucket (tables p q) m))) d }

/-- A separately compiled exact bucket table may replace the original `gather` calls. -/
theorem cached_eq_evaluate {rows : List ArchiveRow} (keys : (rows.map ArchiveRow.index).Nodup)
    {tables : Fin 4 → Fin 4 → List Tagged} (keep : RawIndex → Bool)
    (sameTables : ∀ p q, tables p q = grouped rows p q keep) (d : Fin 7)
    {m : RawIndex} (includes : keep m = true) : cachedEvaluate rows tables d m = evaluate rows d m.mode := by
  have groupValues : (fun p q : Fin 4 => vector (readBucket (tables p q) m)) =
      fun p q => gather rows p q m.mode := by
    funext p q
    rw [sameTables p q]
    exact grouped_eq_gather keys p q keep includes
  have projected : (fun p q : Fin 4 => project m.mode (vector (readBucket (tables p q) m))) =
      fun p q => project m.mode (gather rows p q m.mode) :=
    congrArg (fun f => fun p q : Fin 4 => project m.mode (f p q)) groupValues
  rw [cachedEvaluate, projected]
  rfl

/-- Q80 is used before the signed row prices are summed. -/
def q80 (word : ℕ) : ℚ := (word : ℚ) / 2 ^ 80

abbrev PriceWord := RawIndex × ℕ

/-- Check the upper squared bound and its preceding Q80 endpoint against the same cached row. -/
def priceChecks (rows : List ArchiveRow) (tables : Fin 4 → Fin 4 → List Tagged)
    (d : Fin 7) (entry : PriceWord) : Bool :=
  let strength := squareUpper (cachedEvaluate rows tables d entry.1)
  let price := q80 entry.2
  decide (strength ≤ price ^ 2 ∧ (entry.2 = 0 ∨ (price - q80 1) ^ 2 < strength))

/-- The closed rational directed check bounds the norm of the exact archived coefficient. -/
theorem checked_price {rows : List ArchiveRow} (keys : (rows.map ArchiveRow.index).Nodup)
    {tables : Fin 4 → Fin 4 → List Tagged} (keep : RawIndex → Bool)
    (sameTables : ∀ p q, tables p q = grouped rows p q keep)
    {d : Fin 7} {entry : PriceWord} (includes : keep entry.1 = true)
    (checked : priceChecks rows tables d entry = true) :
    ‖Residual.complexVector (evaluate rows d entry.1.mode).value‖ ≤ (q80 entry.2 : ℝ) := by
  have witness : squareUpper (cachedEvaluate rows tables d entry.1) ≤ q80 entry.2 ^ 2 :=
    (of_decide_eq_true checked).1
  rw [cached_eq_evaluate keys keep sameTables d includes] at witness
  exact norm_le_of_square (by unfold q80; positivity) witness

private def coordinates (N : ℕ) : List ℤ := (List.range (2 * N + 1)).map fun x : ℕ => (x : ℤ) - (N : ℤ)

private theorem coordinate_mem (N : ℕ) (x : ℤ) :
    x ∈ coordinates N ↔ -(N : ℤ) ≤ x ∧ x ≤ N := by
  rw [coordinates, List.mem_map]
  constructor
  · rintro ⟨i, inside, rfl⟩
    have bound := List.mem_range.mp inside
    omega
  · intro inside
    have nonnegative : 0 ≤ x + (N : ℤ) := by omega
    have cast := Int.toNat_of_nonneg nonnegative
    exact ⟨(x + (N : ℤ)).toNat, List.mem_range.mpr (by omega), by omega⟩

/-- Complete positive raw index list, with all padded positions retained. -/
def positiveKeys (N : ℕ) : List RawIndex :=
  ((coordinates N).flatMap fun x => (coordinates N).flatMap fun y =>
    (coordinates N).map fun z => (x, y, z)).filter fun m =>
      decide (Positive m.mode ∧ indexNorm m.mode ≤ (N : ℤ))

/-- The finite generator and the pre-existing analytic positive catalogue coincide. -/
theorem mem_positiveKeys {N : ℕ} {m : RawIndex} : m ∈ positiveKeys N ↔ m.mode ∈ rawModes N := by
  rw [mem_rawModes]
  unfold positiveKeys
  simp only [List.mem_filter, decide_eq_true_eq]
  constructor
  · exact And.right
  · intro h
    refine ⟨?_, h⟩
    obtain ⟨x, y, z⟩ := m
    have size := h.2
    change |x| + |y| + |z| ≤ (N : ℤ) at size
    have x_nonneg := abs_nonneg x
    have y_nonneg := abs_nonneg y
    have z_nonneg := abs_nonneg z
    have box : ∀ r : ℤ, |r| ≤ (N : ℤ) → r ∈ coordinates N := fun r hr =>
      (coordinate_mem N r).mpr (abs_le.mp hr)
    exact List.mem_flatMap.mpr ⟨x, box x (by omega),
      List.mem_flatMap.mpr ⟨y, box y (by omega), List.mem_map.mpr ⟨z, box z (by omega), rfl⟩⟩⟩

end NavierStokes3ArchivedRowMaximumCapture.ArchivedResidual

/-- info: 'NavierStokes3ArchivedRowMaximumCapture.ArchivedResidual.cached_eq_evaluate' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms NavierStokes3ArchivedRowMaximumCapture.ArchivedResidual.cached_eq_evaluate

/-- info: 'NavierStokes3ArchivedRowMaximumCapture.ArchivedResidual.checked_price' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms NavierStokes3ArchivedRowMaximumCapture.ArchivedResidual.checked_price
