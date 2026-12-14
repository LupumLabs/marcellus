import Navier.HangingFaceFlux.RepairContract.FiniteComparison.TailCoupling.Refutation

/-! Optimal signed scaling of a feasible stream direction and the strict factor test. -/

namespace Navier.HangingFaceFlux.RepairContract.FiniteComparison.TailCoupling.RangeCertificate

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- Completing the square proves optimality over all real scales, including negative scales. -/
theorem stream_residual_decomposition (u v : E) {N G B : ℝ} (hN : ‖u‖ ^ 2 = N)
    (hG : ‖v‖ ^ 2 = G) (hB : inner ℝ u v = B) (hGpos : 0 < G) (t : ℝ) :
    ‖u - t • v‖ ^ 2 = N - B ^ 2 / G + G * (t - B / G) ^ 2 := by
  rw [norm_sub_sq_real, real_inner_smul_right, norm_smul, Real.norm_eq_abs, mul_pow,
    sq_abs, hN, hG, hB]
  field_simp [ne_of_gt hGpos]
  ring

/-- The exact physical residual at the optimal signed scale. -/
theorem optimal_stream_residual (u v : E) {N G B : ℝ} (hN : ‖u‖ ^ 2 = N)
    (hG : ‖v‖ ^ 2 = G) (hB : inner ℝ u v = B) (hGpos : 0 < G) :
    ‖u - (B / G) • v‖ ^ 2 = N - B ^ 2 / G :=
  by simpa using stream_residual_decomposition u v hN hG hB hGpos (B / G)

/-- Cross multiplication keeps equality outside the strict decision. -/
theorem optimal_residual_lt_iff {N G B : ℝ} (hG : 0 < G) :
    N - B ^ 2 / G < 100 / 441 * N ↔ 341 * N * G < 441 * B ^ 2 := by
  rw [sub_lt_iff_lt_add', ← sub_lt_iff_lt_add, lt_div_iff₀ hG]
  constructor <;> intro h <;> linarith

/-- A feasible direction passing the correlation test refutes the projected floor and the
`21/10` physical minimum-error comparison at the same native-orthogonal field. -/
theorem physical_factor_failure (W Z : Submodule ℝ E) [W.HasOrthogonalProjection]
    [Z.HasOrthogonalProjection] {u v : E} (hu : u ∈ Zᗮ) (hv : v ∈ Wᗮ)
    {N G B : ℝ} (hN : ‖u‖ ^ 2 = N) (hG : ‖v‖ ^ 2 = G) (hB : inner ℝ u v = B)
    (hNpos : 0 < N) (hGpos : 0 < G) (hpass : 341 * N * G < 441 * B ^ 2) :
    u ≠ 0 ∧ ‖W.starProjection u‖ ^ 2 < 100 / 441 * ‖u‖ ^ 2 ∧
      (21 / 10 : ℝ) * minimumError Wᗮ 0 u < minimumError Z 0 u := by
  have hz := Wᗮ.smul_mem (B / G) hv
  have hfloor := (projection_sq_le_dist_sq W u hz).trans_lt (by
    rw [optimal_stream_residual u v hN hG hB hGpos]
    exact (optimal_residual_lt_iff hGpos).mpr hpass)
  rw [← hN] at hfloor hNpos
  refine ⟨fun heq => by simp [heq] at hNpos, hfloor, ?_⟩
  rw [minimumError_streams, minimumError_of_mem_orthogonal Z hu]
  apply lt_of_not_ge
  intro hcomp
  have hweak := (floor_iff_comparison W u (show 0 < (21 / 10 : ℝ) by norm_num)).mpr hcomp
  norm_num at hweak
  linarith

end Navier.HangingFaceFlux.RepairContract.FiniteComparison.TailCoupling.RangeCertificate
