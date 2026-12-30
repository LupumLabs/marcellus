import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar
import Mathlib.MeasureTheory.Measure.Real
import Mathlib.Analysis.Complex.Basic
import Mathlib.LinearAlgebra.Complex.FiniteDimensional
import Mathlib.LinearAlgebra.FreeModule.Finite.Matrix

/-! # Packing the rows and the evaluation functionals

The same elementary volume bound will control both the number of restrictions
of a label set and the number of groups left over after grouping close labels.
-/

namespace Max.Hypotheses.PolyMax.Annulus.Survival.Frame

open Metric Module MeasureTheory

set_option autoImplicit false

noncomputable section

/-- A packing estimate in at most five complex dimensions, with no chosen coordinates. -/
theorem packing {E I : Type} [NormedAddCommGroup E] [NormedSpace ℂ E]
    [FiniteDimensional ℂ E] [Fintype I] (dim : finrank ℂ E ≤ 5) (x : I → E)
    {r R : ℝ} (pr : 0 < r) (hR : 0 ≤ R) (bd : ∀ i, ‖x i‖ ≤ R)
    (sep : Pairwise fun i j => r + r ≤ dist (x i) (x j)) :
    (Fintype.card I : ℝ) ≤ ((r + R) / r) ^ 10 := by
  letI := NormedSpace.restrictScalars ℝ ℂ E
  letI := FiniteDimensional.trans ℝ ℂ E
  letI := FiniteDimensional.proper ℝ E
  letI := borel E
  letI : BorelSpace E := ⟨rfl⟩
  let μ : Measure E := Measure.addHaar
  have V : 0 < μ.real (ball (0:E) 1) :=
    ENNReal.toReal_pos (measure_ball_pos μ 0 one_pos).ne' measure_ball_lt_top.ne
  have scale (y : E) {s : ℝ} (hs : 0 < s) :
      μ.real (ball y s) = s ^ finrank ℝ E * μ.real (ball (0:E) 1) := by
    rw [measureReal_def, μ.addHaar_ball_of_pos y hs, ENNReal.toReal_mul,
      ENNReal.toReal_ofReal (by positivity)]
    rfl
  have incl : (⋃ i, ball (x i) r) ⊆ ball (0:E) (r + R) :=
    Set.iUnion_subset fun i => ball_subset_ball' (by simpa using bd i)
  have disj : Pairwise (Function.onFun Disjoint fun i => ball (x i) r) :=
    fun _ _ h => ball_disjoint_ball (sep h)
  have vol := measureReal_mono (μ := μ) incl measure_ball_lt_top.ne
  rw [measureReal_iUnion_fintype disj (fun _ => measurableSet_ball)
    (fun _ => measure_ball_lt_top.ne), scale _ (by positivity)] at vol
  simp only [scale _ pr, Finset.sum_const, Finset.card_univ, nsmul_eq_mul,
    ← mul_assoc] at vol
  have bound := le_of_mul_le_mul_right vol V
  have dim' : finrank ℝ E ≤ 10 := by
    rw [← finrank_mul_finrank ℝ ℂ E, Complex.finrank_real_complex]
    omega
  apply le_trans _ (pow_le_pow_right₀ (show 1 ≤ (r + R) / r from
    (one_le_div pr).mpr (by linarith)) dim')
  rw [div_pow]
  exact (le_div_iff₀ (by positivity)).mpr bound

/-- The row map evaluated on a finite family of columns. -/
def rows {I : Type} (v : I → Fin 5 → ℂ) : (Fin 5 → ℂ) →ₗ[ℂ] (I → ℂ) where
  toFun a i := ∑ l, a l * v i l
  map_add' a b := by ext i : 1; simp [add_mul, Finset.sum_add_distrib]
  map_smul' c a := by ext i : 1; simp [mul_assoc, Finset.mul_sum]

theorem rows_rank {I : Type} (v : I → Fin 5 → ℂ) :
    finrank ℂ (rows v).range ≤ 5 := by
  simpa [finrank_pi] using (rows v).finrank_range_le

end

end Max.Hypotheses.PolyMax.Annulus.Survival.Frame
