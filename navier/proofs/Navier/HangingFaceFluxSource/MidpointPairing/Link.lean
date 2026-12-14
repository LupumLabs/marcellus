import Navier.HangingFaceFlux.PairingMoments
import Navier.HangingFaceFluxSource.MeshMidpoint
import Navier.HangingFaceFluxSource.MidpointPairing.Kernel
import Navier.HangingFaceFluxSource.MidpointPairing.Model

/-! The captured comparison encloses the real `L²` pairing of the decoded mesh witness. -/

namespace Navier.HangingFaceFluxSource.MidpointPairing

open Aeneas Aeneas.Std InnerProductSpace MeasureTheory Navier.HangingFaceFlux

noncomputable section

def observationWidth (level : ℕ) : ℝ := 1 / (2 : ℝ) ^ level

theorem observationWidth_pos (level : ℕ) : 0 < observationWidth level := by
  unfold observationWidth
  positivity

theorem observationWidth_le_one (level : ℕ) : observationWidth level ≤ 1 := by
  unfold observationWidth
  exact div_le_one_of_le₀ (one_le_pow₀ (by norm_num) (n := level)) (by positivity)

/-- The correction center for the positive normal on the original upper subface. -/
def pairing (a b c d : ℝ) (level : ℕ) : ℝ :=
  let witness := reconstruction a b c d
  ⟪upperDefectWeightLp grid.domain (observationWidth_pos level)
      (by linarith [observationWidth_pos level] : 0 < observationWidth level / 2),
    fluxMidpoint (witness.conformingLp 1) witness.equilibratedLp⟫_ℝ

def orientedPairing (a b c d : ℝ) (level : ℕ) (reverse : Bool) : ℝ :=
  if reverse then -pairing a b c d level else pairing a b c d level

private theorem pairing_eq_integral (a b c d : ℝ) (level : ℕ) :
    pairing a b c d level =
      ∫ z, upperDefectWeight (observationWidth level) (observationWidth level / 2) z *
        midpointPolynomial a b c d z := by
  let h := observationWidth level
  have hh : 0 < h := observationWidth_pos level
  have hr : 0 < h / 2 := by positivity
  have support := contains_support (observationWidth_le_one level)
  unfold pairing
  dsimp only
  rw [MeasureTheory.L2.inner_def]
  have pairing_eq :
      (∫ z in grid.domain, upperDefectWeight h (h / 2) z * midpointPolynomial a b c d z) =
        ∫ z, upperDefectWeight h (h / 2) z * midpointPolynomial a b c d z :=
    setIntegral_eq_integral_of_forall_compl_eq_zero fun z hz => by
      rw [upperDefectWeight_eq_zero_of_notMem hh hr (fun hzSupport => hz (support hzSupport)),
        zero_mul]
  rw [← pairing_eq]
  apply integral_congr_ae
  filter_upwards [(memLp_upperDefectWeight grid.domain hh hr).coeFn_toLp,
    midpoint_real_ae a b c d] with z weight midpoint
  change upperDefectWeightLp grid.domain hh hr z =
    (upperDefectWeight h (h / 2) z : ℂ) at weight
  rw [weight]
  simp [Complex.inner, Complex.mul_re, midpoint, mul_comm]

private theorem pairing_value (a b c d : ℝ) (level : ℕ) :
    pairing a b c d level =
      ((23040 * coefficientDivisor + 1080 * d - 7320 * c - 84600 * a) *
        observationWidth level ^ 2 + 7293 * a * observationWidth level ^ 4) /
          (11520 * 2 * coefficientDivisor) := by
  rw [pairing_eq_integral]
  simp only [midpointPolynomial, ← mul_assoc]
  rw [integral_upperDefectWeight_even_biquadratic (observationWidth_pos level)]
  norm_num [coefficientDivisor]
  ring

private theorem pairing_scaled (a b c d : ℤ) (level : ℕ) (hmin : 1 ≤ level) (hmax : level ≤ 6) :
    pairing a b c d level * (2 : ℝ) ^ 45 * (endpointScale level : ℝ) =
      (numerator a c d level : ℝ) := by
  rw [pairing_value]
  interval_cases level <;>
    norm_num [coefficientDivisor, observationWidth, endpointScale, numerator] <;> ring

private theorem oriented_pairing_scaled (a b c d : ℤ) (level : ℕ)
    (hmin : 1 ≤ level) (hmax : level ≤ 6) (reverse : Bool) :
    orientedPairing a b c d level reverse * (2 : ℝ) ^ 45 * (endpointScale level : ℝ) =
      (orientedNumerator a c d level reverse : ℝ) := by
  cases reverse <;>
    simp [orientedPairing, orientedNumerator, pairing_scaled a b c d level hmin hmax]

/-- Acceptance means the inclusive dyadic endpoints contain the actual oriented
midpoint pairing of the same checked witness. The constant horizontal flux
from `b` has zero contribution to the pairing. -/
theorem check_midpoint_pairing_iff (a b c d : I64) (level : U8) (reverse : Bool) (lo hi : I64) :
    NavierMidpointPairingSource.leaf.check a c d level reverse lo hi = .ok true ↔
      1 ≤ level.val ∧ level.val ≤ 6 ∧
        (lo.val : ℝ) / (2 : ℝ) ^ 45 ≤ orientedPairing a.val b.val c.val d.val level.val reverse ∧
        orientedPairing a.val b.val c.val d.val level.val reverse ≤ (hi.val : ℝ) / (2 : ℝ) ^ 45 := by
  rw [check_accepts_iff]
  unfold Accepts
  let value := orientedPairing a.val b.val c.val d.val level.val reverse
  let scale := endpointScale level.val
  have scale_pos : 0 < (scale : ℝ) := by
    unfold scale endpointScale
    positivity
  have divisor_pos : 0 < (2 : ℝ) ^ 45 := by positivity
  have bounds (hmin : 1 ≤ level.val) (hmax : level.val ≤ 6) :=
    oriented_pairing_scaled a.val b.val c.val d.val level.val hmin hmax reverse
  have lower (hmin : 1 ≤ level.val) (hmax : level.val ≤ 6) :
      lo.val * scale ≤ orientedNumerator a.val c.val d.val level.val reverse ↔
        (lo.val : ℝ) / (2 : ℝ) ^ 45 ≤ value := by
    rw [← Int.cast_le (R := ℝ), Int.cast_mul, ← bounds hmin hmax, div_le_iff₀ divisor_pos]
    change (lo.val : ℝ) * (scale : ℝ) ≤ (value * (2 : ℝ) ^ 45) * (scale : ℝ) ↔
      (lo.val : ℝ) ≤ value * (2 : ℝ) ^ 45
    exact mul_le_mul_iff_of_pos_right scale_pos
  have upper (hmin : 1 ≤ level.val) (hmax : level.val ≤ 6) :
      orientedNumerator a.val c.val d.val level.val reverse ≤ hi.val * scale ↔
        value ≤ (hi.val : ℝ) / (2 : ℝ) ^ 45 := by
    rw [← Int.cast_le (R := ℝ), Int.cast_mul, ← bounds hmin hmax, le_div_iff₀ divisor_pos]
    change (value * (2 : ℝ) ^ 45) * (scale : ℝ) ≤ (hi.val : ℝ) * (scale : ℝ) ↔
      value * (2 : ℝ) ^ 45 ≤ (hi.val : ℝ)
    exact mul_le_mul_iff_of_pos_right scale_pos
  constructor
  · rintro ⟨⟨hmin, hmax⟩, hlo, hhi⟩
    exact ⟨hmin, hmax, (lower hmin hmax).1 hlo, (upper hmin hmax).1 hhi⟩
  · rintro ⟨hmin, hmax, hlo, hhi⟩
    exact ⟨⟨hmin, hmax⟩, (lower hmin hmax).2 hlo, (upper hmin hmax).2 hhi⟩

/-- The outward center endpoints compose with the upper word row and
the independent constitutive mismatch bound. -/
theorem upper_sharp_range_of_checked_pairing (a b c d : I64) (level : U8) (lo hi : I64)
    (checked : NavierMidpointPairingSource.leaf.check a c d level false lo hi = .ok true)
    (words : FiveMeans (I64 × I64)) {divisor residualBound : ℝ} (hd : 0 < divisor)
    (enclosed : PressureBox divisor words (pressureMeans pressure (observationWidth level.val)))
    (residual : ‖(reconstruction a.val b.val c.val d.val).equilibratedLp -
        (reconstruction a.val b.val c.val d.val).conformingLp 1‖ ≤ residualBound) :
    let h := observationWidth level.val
    let radius := residualBound / 2 * (3 / h)
    NavierHangingFaceFluxSource.leaf.upper_numerator_range
        words.coarse words.lower words.upper words.nextLower words.nextUpper ⦃ q =>
      1 / h * ((q.1.val : ℝ) / (8 * divisor)) + ((lo.val : ℝ) / (2 : ℝ) ^ 45 - radius) ≤
        upperSharpMean h (horizontalFlux 1 pressure) ∧
      upperSharpMean h (horizontalFlux 1 pressure) ≤
        1 / h * ((q.2.val : ℝ) / (8 * divisor)) + ((hi.val : ℝ) / (2 : ℝ) ^ 45 + radius) ⦄ := by
  obtain ⟨_, _, hlo, hhi⟩ := (check_midpoint_pairing_iff a b c d level false lo hi).1 checked
  simp only [orientedPairing, Bool.false_eq_true, ↓reduceIte] at hlo hhi
  have certificate := upper_sharp_range_of_mesh_midpoint words hd (observationWidth_pos level.val)
    one_pos enclosed (reconstruction a.val b.val c.val d.val) solution
    (contains_support (observationWidth_le_one level.val))
    pressure_harmonic (by simpa only [Real.sqrt_one, div_one] using residual)
  apply WP.spec_mono certificate
  intro _ bounds
  rcases bounds with ⟨lower, upper⟩
  simp only [Real.sqrt_one, one_mul] at lower upper
  constructor
  · exact le_trans (add_le_add_right (sub_le_sub_right hlo _) _) lower
  · exact le_trans upper (add_le_add_right (add_le_add_left hhi _) _)

end

end Navier.HangingFaceFluxSource.MidpointPairing
