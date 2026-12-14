import Mathlib.Analysis.InnerProductSpace.Basic
import Mathlib.Analysis.Normed.Operator.LinearIsometry
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic

/-!
# From aligned eigenmodes to loss on a common datum

Each evolution is a complex linear isometry at the observation time.
The selected modes can differ. Comparing both fields to scalar multiples
of the same unit vector removes the common phase from their separation.
-/

namespace Mhd.HallLayer.ScatteringLoss

open Real Filter Topology

noncomputable section

def phase (θ : ℝ) : ℂ := Complex.exp (θ * Complex.I)

theorem norm_phase (θ : ℝ) : ‖phase θ‖ = 1 := Complex.norm_exp_ofReal_mul_I θ

theorem phase_gap (θ ω : ℝ) :
    ‖phase θ - phase ω‖ = 2 * |sin ((θ - ω) / 2)| := by
  have h : phase θ - phase ω = (Complex.exp (Complex.I * ↑(θ - ω)) - 1) * phase ω := by
    rw [sub_mul, one_mul, phase, phase, ← Complex.exp_add, Complex.ofReal_sub]
    congr 2
    ring
  rw [h, norm_mul, norm_phase, mul_one, Complex.norm_exp_I_mul_ofReal_sub_one,
    Real.norm_eq_abs, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2)]

section Field

variable {H : Type*} [NormedAddCommGroup H] [NormedSpace ℂ H]

/-- A selected unit mode within the stated distance of the common direction. -/
def Aligned (U : H →ₗᵢ[ℂ] H) (φ : H) (θ ε : ℝ) : Prop :=
  ∃ ψ : H, ‖ψ‖ = 1 ∧ U ψ = phase θ • ψ ∧ ‖ψ - φ‖ ≤ ε

/-- Scaling for the derivative-unit datum of carrier frequency `m`. -/
def datum (m : ℕ) (φ : H) : H := (↑((2 * π * m)⁻¹ : ℝ) : ℂ) • φ

variable {U V : H →ₗᵢ[ℂ] H} {φ : H} {θ ω ε δ S : ℝ} {m : ℕ}

theorem datum_norm (m : ℕ) (hφ : ‖φ‖ = 1) : ‖datum m φ‖ = 1 / (2 * π * m) := by
  rw [datum, norm_smul, Complex.norm_of_nonneg (by positivity), hφ, mul_one, one_div]

/-- The entire field is controlled, even when the residual is outside the
domain of the infinitesimal generator. -/
theorem Aligned.evolution (h : Aligned U φ θ ε) :
    ‖U φ - phase θ • φ‖ ≤ 2 * ε := by
  obtain ⟨ψ, _, heig, hψ⟩ := h
  have t := dist_triangle (U φ) (U ψ) (phase θ • φ)
  simp only [dist_eq_norm] at t
  rw [← map_sub, LinearIsometry.norm_map, norm_sub_rev φ ψ, heig, ← smul_sub,
    norm_smul, norm_phase] at t
  linarith

private theorem scaled_gap (U V : H →ₗᵢ[ℂ] H) (φ : H) (m : ℕ) :
    ‖U (datum m φ) - V (datum m φ)‖ = ‖U φ - V φ‖ / (2 * π * m) := by
  rw [datum, map_smul, map_smul, ← smul_sub, norm_smul, Complex.norm_of_nonneg (by positivity),
    div_eq_inv_mul]

/-- Both triangle inequalities after removing the common phase. -/
theorem separation (hm : 0 < m) (hφ : ‖φ‖ = 1) (hU : Aligned U φ θ ε)
    (hV : Aligned V φ ω δ) :
    (|sin ((θ - ω) / 2)| - ε - δ) / (π * m) ≤ ‖U (datum m φ) - V (datum m φ)‖ ∧
    ‖U (datum m φ) - V (datum m φ)‖ ≤ (|sin ((θ - ω) / 2)| + ε + δ) / (π * m) := by
  have lo := dist_triangle4 (phase θ • φ) (U φ) (V φ) (phase ω • φ)
  have hi := dist_triangle4 (U φ) (phase θ • φ) (phase ω • φ) (V φ)
  rw [dist_comm (phase θ • φ) (U φ)] at lo
  rw [dist_comm (phase ω • φ) (V φ)] at hi
  simp only [dist_eq_norm, ← sub_smul, norm_smul, phase_gap, hφ, mul_one] at lo hi
  rw [scaled_gap]
  constructor <;> field_simp <;> linarith [hU.evolution, hV.evolution]

/-- One predictor has the same output `p` for both media whenever their
observations agree. It pays at least half the separation. -/
theorem predictor_lower (hm : 0 < m) (hφ : ‖φ‖ = 1) (hU : Aligned U φ θ ε)
    (hV : Aligned V φ ω δ) (p : H) :
    (|sin ((θ - ω) / 2)| - ε - δ) / (2 * π * m) ≤
      max ‖p - U (datum m φ)‖ ‖p - V (datum m φ)‖ := by
  have t := dist_triangle_left (U (datum m φ)) (V (datum m φ)) p
  simp only [dist_eq_norm] at t
  have h := (separation hm hφ hU hV).1.trans t
  rw [show (|sin ((θ - ω) / 2)| - ε - δ) / (2 * π * m) =
    (|sin ((θ - ω) / 2)| - ε - δ) / (π * m) / 2 by ring]
  exact (div_le_div_of_nonneg_right h (by norm_num : (0 : ℝ) ≤ 2)).trans (by
    generalize ‖p - U (datum m φ)‖ = a
    generalize ‖p - V (datum m φ)‖ = b
    linarith [le_max_left a b, le_max_right a b])

theorem predictor_margin (hm : 0 < m) (hφ : ‖φ‖ = 1) (hU : Aligned U φ θ ε)
    (hV : Aligned V φ ω δ) (hs : 3 * S / 4 ≤ |sin ((θ - ω) / 2)|)
    (he : ε + δ ≤ S / 4) (p : H) :
    S / (4 * π * m) ≤ max ‖p - U (datum m φ)‖ ‖p - V (datum m φ)‖ := by
  refine le_trans ?_ (predictor_lower hm hφ hU hV p)
  field_simp
  linarith

end Field

section Normalization

open scoped InnerProductSpace

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]

/-- The norm of a raw eigenmode need not be one. Its ray meets the closed
ball of radius `E < 1` about the unit datum. Completing a square in its
length gives the sharper error after normalization. -/
theorem aligned_of_raw {U : H →ₗᵢ[ℂ] H} {v φ : H} {θ E : ℝ}
    (hφ : ‖φ‖ = 1) (hv : U v = phase θ • v) (hE : ‖v - φ‖ ≤ E) (hsmall : E < 1) :
    Aligned U φ θ (sqrt (2 - 2 * sqrt (1 - E ^ 2))) := by
  have hpos : 0 < ‖v‖ := by
    have t := norm_sub_norm_le φ v
    rw [norm_sub_rev, hφ] at t
    linarith
  let ψ : H := (↑(‖v‖⁻¹) : ℂ) • v
  have hψ : ‖ψ‖ = 1 := by
    unfold ψ
    rw [norm_smul, Complex.norm_of_nonneg (by positivity),
      inv_mul_cancel₀ hpos.ne']
  have hscale : (↑‖v‖ : ℂ) • ψ = v := by
    unfold ψ
    rw [smul_smul, ← Complex.ofReal_mul, mul_inv_cancel₀ hpos.ne', Complex.ofReal_one, one_smul]
  refine ⟨ψ, hψ, ?_, ?_⟩
  · unfold ψ
    rw [map_smul, hv, smul_comm]
  have hdist : ‖v - φ‖ ^ 2 = (‖v‖ - 1) ^ 2 + ‖v‖ * ‖ψ - φ‖ ^ 2 := by
    rw [norm_sub_sq (𝕜 := ℂ), norm_sub_sq (𝕜 := ℂ), hφ, hψ]
    have hi : ⟪v, φ⟫_ℂ = (↑‖v‖ : ℂ) * ⟪ψ, φ⟫_ℂ := by
      rw [← Complex.conj_ofReal ‖v‖, ← inner_smul_left, hscale]
    rw [hi]
    simp only [RCLike.re_to_complex, Complex.mul_re, Complex.ofReal_re,
      Complex.ofReal_im, zero_mul, sub_zero]
    ring
  have he := (norm_nonneg _).trans hE
  have hs := Real.sq_sqrt (show 0 ≤ 1 - E ^ 2 by nlinarith)
  apply Real.le_sqrt_of_sq_le
  apply le_of_mul_le_mul_left _ hpos
  have hb := pow_le_pow_left₀ (norm_nonneg _) hE 2
  nlinarith [sq_nonneg (‖v‖ - sqrt (1 - E ^ 2))]

end Normalization

/-- A single observation time avoids phase wrapping for the limiting
signed frequency gap `d`, including negative guide coefficients. -/
def observationTime (g T d : ℝ) : ℝ := min T (π / (|g| * |d|))

theorem observationTime_spec {g T d : ℝ} (hg : g ≠ 0) (hT : 0 < T) (hd : d ≠ 0) :
    0 < observationTime g T d ∧ observationTime g T d ≤ T ∧
    0 < |sin (g * observationTime g T d * d / 2)| := by
  have ht : 0 < observationTime g T d := lt_min hT (by positivity)
  have hb := (le_div_iff₀ (show 0 < |g| * |d| by positivity)).mp
    (show observationTime g T d ≤ π / (|g| * |d|) from min_le_right _ _)
  have hhalf : |g * observationTime g T d * d / 2| < π := by
    rw [abs_div, abs_mul, abs_mul, abs_of_pos ht, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
    linarith [Real.pi_pos]
  refine ⟨ht, min_le_left _ _, ?_⟩
  rw [abs_sin_eq_sin_abs_of_abs_le_pi hhalf.le]
  exact sin_pos_of_pos_of_lt_pi (abs_pos.mpr (by positivity)) hhalf

/-- Only the signed phase difference must converge. The two possibly
unbounded phases need no individual limits. -/
theorem eventual_margin {θ ω ε δ : ℕ → ℝ} {D : ℝ}
    (hgap : Tendsto (fun n ↦ θ n - ω n) atTop (𝓝 D))
    (herr : Tendsto (fun n ↦ ε n + δ n) atTop (𝓝 0)) (hs : 0 < |sin (D / 2)|) :
    ∀ᶠ n in atTop, 3 * |sin (D / 2)| / 4 ≤ |sin ((θ n - ω n) / 2)| ∧
      ε n + δ n ≤ |sin (D / 2)| / 4 := by
  have ht := ((Real.continuous_sin.abs).tendsto (D / 2)).comp (hgap.div_const 2)
  filter_upwards [ht.eventually (lt_mem_nhds (show 3 * |sin (D / 2)| / 4 < |sin (D / 2)|
    by linarith)), herr.eventually (gt_mem_nhds (show 0 < |sin (D / 2)| / 4 by positivity))]
    with n hn he
  exact ⟨le_of_lt hn, le_of_lt he⟩

private def reflectSecond : (ℂ × ℂ) →ₗᵢ[ℂ] (ℂ × ℂ) where
  toFun x := (x.1, -x.2)
  map_add' x y := by simp [add_comm]
  map_smul' c x := by simp
  norm_map' x := by simp [Prod.norm_def]

/-- Opposite eigenphases on the second coordinate have no effect at all
on the common first-coordinate datum. Alignment is essential. -/
theorem phase_only_counterexample :
    ∃ (U V : (ℂ × ℂ) →ₗᵢ[ℂ] (ℂ × ℂ)) (φ ψ : ℂ × ℂ),
      ‖φ‖ = 1 ∧ ‖ψ‖ = 1 ∧ U ψ = phase 0 • ψ ∧ V ψ = phase π • ψ ∧
      ‖phase 0 - phase π‖ = 2 ∧ ∀ m : ℕ, U (datum m φ) = V (datum m φ) := by
  refine ⟨LinearIsometry.id, reflectSecond, (1, 0), (0, 1), ?_, ?_, ?_, ?_, ?_, ?_⟩
  · simp
  · simp
  · simp [phase]
  · simp [phase, reflectSecond, Complex.exp_pi_mul_I]
  · rw [phase_gap]
    norm_num [neg_div, Real.sin_neg]
  · intro m
    rw [datum, map_smul, map_smul]
    simp [reflectSecond]

end

end Mhd.HallLayer.ScatteringLoss
