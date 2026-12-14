import Mhd.Hall.Reversal.Profile
import Mhd.Bridges.HallReversal.Cell

/-!
# The unit-cell reconstruction for the reversal profile

On each half of the cell the triangle has its zero at the midpoint of
that half. Integrating the two affine pieces gives the orthonormality
identities used to transport the full complex two-coordinate norm.
-/

namespace Mhd.HallReversal.Check

open MeasureTheory Set CellLift
open Profile (φ φ_continuous)

noncomputable def triangle (s : ℝ) : ℂ := φ s

theorem triangle_mem : MemLp triangle 2 cell := by
  have hc : ContinuousOn triangle (Icc 0 1) :=
    (Complex.continuous_ofReal.comp φ_continuous).continuousOn
  obtain ⟨C, hC⟩ := isCompact_Icc.exists_bound_of_continuousOn hc
  exact MemLp.of_bound (hc.aestronglyMeasurable measurableSet_Icc) C
    ((ae_restrict_mem measurableSet_Icc).mono hC)

private theorem piece_moments {a b c d : ℝ}
    (h : ∀ s ∈ uIcc a b, φ s = d * (s - c)) :
    (∫ s in a..b, φ s) = d / 2 * ((b - c) ^ 2 - (a - c) ^ 2) ∧
    (∫ s in a..b, φ s ^ 2) = d ^ 2 / 3 * ((b - c) ^ 3 - (a - c) ^ 3) := by
  constructor
  · rw [mul_sub]
    refine intervalIntegral.integral_eq_sub_of_hasDerivAt
      (f := fun s ↦ d / 2 * (s - c) ^ 2) (fun s hs ↦ ?_)
      (φ_continuous.intervalIntegrable _ _)
    apply ((((hasDerivAt_id' s).sub_const c).pow 2).const_mul (d / 2)).congr_deriv
    rw [h s hs]
    ring
  · rw [mul_sub]
    refine intervalIntegral.integral_eq_sub_of_hasDerivAt
      (f := fun s ↦ d ^ 2 / 3 * (s - c) ^ 3) (fun s hs ↦ ?_)
      ((φ_continuous.pow 2).intervalIntegrable _ _)
    apply ((((hasDerivAt_id' s).sub_const c).pow 3).const_mul (d ^ 2 / 3)).congr_deriv
    rw [h s hs]
    ring

theorem triangle_moments :
    (∫ s in (0 : ℝ)..1, φ s) = 0 ∧ (∫ s in (0 : ℝ)..1, φ s ^ 2) = 1 := by
  have h₁ := piece_moments (a := 0) (b := 1 / 2) (c := 1 / 4)
      (d := 4 * Real.sqrt 3) (by
    intro s hs
    rw [uIcc_of_le (by norm_num)] at hs
    rw [Profile.φ, abs_of_nonpos (sub_nonpos.mpr hs.2)]
    ring)
  have h₂ := piece_moments (a := 1 / 2) (b := 1) (c := 3 / 4)
      (d := -(4 * Real.sqrt 3)) (by
    intro s hs
    rw [uIcc_of_le (by norm_num)] at hs
    rw [Profile.φ, abs_of_nonneg (sub_nonneg.mpr hs.1)]
    ring)
  rw [← intervalIntegral.integral_add_adjacent_intervals
      (φ_continuous.intervalIntegrable 0 (1 / 2)) (φ_continuous.intervalIntegrable _ 1),
    ← intervalIntegral.integral_add_adjacent_intervals
      ((φ_continuous.pow 2).intervalIntegrable 0 (1 / 2))
      ((φ_continuous.pow 2).intervalIntegrable _ 1),
    h₁.1, h₂.1, h₁.2, h₂.2]
  norm_num [mul_pow, Real.sq_sqrt]

private theorem embed_mem (z : PairState) : MemLp (embed triangle z) 2 cell :=
  (memLp_const (z 0)).add (triangle_mem.mul_const (z 1))

private theorem embed_norm_sq (z : PairState) (s : ℝ) :
    ‖embed triangle z s‖ ^ 2 = ‖z 0‖ ^ 2 +
      2 * ((z 0).re * (z 1).re + (z 0).im * (z 1).im) * φ s +
      ‖z 1‖ ^ 2 * φ s ^ 2 := by
  simp [embed, triangle, Complex.sq_norm, Complex.normSq_apply,
    Complex.mul_re, Complex.mul_im]
  ring

private theorem embed_norm (z : PairState) :
    ‖(embed_mem z).toLp _‖ = ‖z‖ := by
  apply (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
  calc
    _ = ∫ s in (0 : ℝ)..1, ‖embed triangle z s‖ ^ 2 := by
      rw [← real_inner_self_eq_norm_sq, L2.inner_def, intervalIntegral.integral_of_le zero_le_one,
        ← integral_Icc_eq_integral_Ioc]
      apply integral_congr_ae
      filter_upwards [(embed_mem z).coeFn_toLp] with s hs
      rw [real_inner_self_eq_norm_sq, hs]
    _ = ‖z‖ ^ 2 := by
      simp_rw [embed_norm_sq]
      rw [intervalIntegral.integral_add, intervalIntegral.integral_add,
        intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul,
        triangle_moments.1, triangle_moments.2, EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]
      · simp
      all_goals
        apply Continuous.intervalIntegrable
        have := φ_continuous
        fun_prop

/-- Reconstruction in the ordinary unweighted cell mass norm. -/
noncomputable def reconstruction : PairState →ₗᵢ[ℂ] CellSpace where
  toFun z := (embed_mem z).toLp _
  map_add' x y := by
    rw [← MemLp.toLp_add]
    apply MemLp.toLp_congr
    filter_upwards with s
    simp [embed]
    ring
  map_smul' a z := by
    rw [RingHom.id_apply, ← MemLp.toLp_const_smul]
    apply MemLp.toLp_congr
    filter_upwards with s
    simp [embed]
    ring
  norm_map' := embed_norm

theorem reconstruction_ae (z : PairState) :
    reconstruction z =ᵐ[cell] embed triangle z :=
  (embed_mem z).coeFn_toLp

end Mhd.HallReversal.Check
