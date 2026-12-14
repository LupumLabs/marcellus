import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import Mathlib.Tactic.NormNum

/-!
# Coverage for a streaming Hall exchange

Each slab encloses the integral of the same true retained rate on its physical
time interval. Summing the signed centers and quadrature radii gives a retained
exchange enclosure. A separate omitted-mode radius covers the full window.
-/

namespace Mhd.HallStreamingCoverage

open MeasureTheory Set

/-- One slab with center and quadrature radius in common integral units. -/
structure Slab where
  start : ℝ
  stop : ℝ
  center : ℤ
  quadrature : ℕ

/-- Contiguous positive-length slabs with the given outer endpoints. An empty
list covers only a zero-duration window. -/
inductive Partition : ℝ → ℝ → List Slab → Prop
  | nil (t : ℝ) : Partition t t []
  | cons {slab : Slab} {b : ℝ} {rest : List Slab} :
      slab.start < slab.stop → Partition slab.stop b rest →
      Partition slab.start b (slab :: rest)

theorem Partition.le {a b : ℝ} {slabs : List Slab} (h : Partition a b slabs) : a ≤ b := by
  induction h with
  | nil => exact le_rfl
  | cons hStep _ ih => exact hStep.le.trans ih

/-- Exact sum in the authoritative signed center units. -/
def totalCenter (slabs : List Slab) : ℤ :=
  (slabs.map Slab.center).sum

/-- Exact sum in the authoritative quadrature radius units. -/
def totalQuadrature (slabs : List Slab) : ℕ :=
  (slabs.map Slab.quadrature).sum

/-- The slab reading encloses the retained integral in units decoded by the
common positive denominator. -/
def CoversSlab (rate : ℝ → ℝ) (den : ℝ) (slab : Slab) : Prop :=
  |(∫ t in slab.start..slab.stop, rate t) - (slab.center : ℝ) / den| ≤
    (slab.quadrature : ℝ) / den

/-- Additivity on adjacent intervals and the triangle inequality accumulate the
individual quadrature errors. Integrability on the window suffices for all slabs. -/
theorem covered_retained_integral {a b den : ℝ} {rate : ℝ → ℝ} {slabs : List Slab}
    (partition : Partition a b slabs) (hRate : IntervalIntegrable rate volume a b)
    (hSlabs : ∀ slab ∈ slabs, CoversSlab rate den slab) :
    |(∫ t in a..b, rate t) - (totalCenter slabs : ℝ) / den| ≤
      (totalQuadrature slabs : ℝ) / den := by
  induction partition with
  | nil => simp [totalCenter, totalQuadrature]
  | @cons slab b rest hStep partition ih =>
    have hRest := partition.le
    have hWindow := hStep.le.trans hRest
    have hHeadRate : IntervalIntegrable rate volume slab.start slab.stop := hRate.mono_set (by
      rw [uIcc_of_le hStep.le, uIcc_of_le hWindow]
      exact Icc_subset_Icc le_rfl hRest)
    have hRestRate : IntervalIntegrable rate volume slab.stop b := hRate.mono_set (by
      rw [uIcc_of_le hRest, uIcc_of_le hWindow]
      exact Icc_subset_Icc hStep.le le_rfl)
    rw [← intervalIntegral.integral_add_adjacent_intervals hHeadRate hRestRate]
    simp only [totalCenter, totalQuadrature, List.map_cons, List.sum_cons,
      Int.cast_add, Nat.cast_add, add_div, ← sub_add_sub_comm]
    exact (abs_add_le ..).trans (add_le_add (hSlabs slab (by simp))
      (ih hRestRate (fun s hs => hSlabs s (List.mem_cons_of_mem _ hs))))

/-- Spend the independently certified omitted-mode radius once for the full
window. The same denominator decodes both kinds of radius and the signed center. -/
theorem covered_exchange {a b den exchange : ℝ} {rate : ℝ → ℝ}
    {slabs : List Slab} {omitted : ℕ}
    (partition : Partition a b slabs) (hRate : IntervalIntegrable rate volume a b)
    (hSlabs : ∀ slab ∈ slabs, CoversSlab rate den slab)
    (hOmitted : |exchange - (∫ t in a..b, rate t)| ≤ (omitted : ℝ) / den) :
    |exchange - (totalCenter slabs : ℝ) / den| ≤
      ((totalQuadrature slabs + omitted : ℕ) : ℝ) / den := by
  have hRetained := covered_retained_integral partition hRate hSlabs
  calc
    _ = |(exchange - (∫ t in a..b, rate t)) +
        ((∫ t in a..b, rate t) - (totalCenter slabs : ℝ) / den)| := by
      rw [sub_add_sub_cancel]
    _ ≤ (omitted : ℝ) / den + (totalQuadrature slabs : ℝ) / den :=
      (abs_add_le ..).trans (add_le_add hOmitted hRetained)
    _ = _ := by rw [Nat.cast_add, add_div, add_comm]

/-- Two unequal slabs with opposite signed centers. The certified exchange
reaches the lower endpoint after both quadrature radii and the window
omitted-mode radius are included. -/
theorem covered_signed_control :
    let slabs : List Slab := [⟨0, 1, 1, 3⟩, ⟨1, 3, -3, 1⟩]
    totalCenter slabs = -2 ∧ totalQuadrature slabs = 4 ∧
      |(-4 : ℝ) - (totalCenter slabs : ℝ) / 2| =
        ((totalQuadrature slabs + 2 : ℕ) : ℝ) / 2 := by
  have integral_neg_one (a b : ℝ) : (∫ _ in a..b, (-1 : ℝ)) = a - b := by
    simp [intervalIntegral.integral_const, smul_eq_mul, neg_sub]
  dsimp only
  refine ⟨by norm_num [totalCenter], by norm_num [totalQuadrature], ?_⟩
  refine le_antisymm ?_ (by norm_num [totalCenter, totalQuadrature])
  refine covered_exchange (a := 0) (b := 3) (rate := fun _ => -1) ?_
    intervalIntegrable_const ?_ ?_
  · exact Partition.cons (slab := ⟨0, 1, 1, 3⟩) (by norm_num)
      (Partition.cons (slab := ⟨1, 3, -3, 1⟩) (by norm_num) (Partition.nil 3))
  · intro slab hSlab
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hSlab
    rcases hSlab with rfl | rfl <;> norm_num [CoversSlab, integral_neg_one]
  · norm_num [integral_neg_one]

end Mhd.HallStreamingCoverage
