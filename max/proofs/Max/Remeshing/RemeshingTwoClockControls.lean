import Max.Remeshing.RemeshingTwoClock
import Mathlib.Analysis.Complex.Basic
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Tactic.NormNum.RealSqrt

/-! # Fixed-frame and clock-exponent controls

A planar rational parametrization of the unit circle separates a linear
slow clock from its square-root relaxation on arbitrarily long finite words.
-/

namespace Max.RemeshingTwoClock.Controls

noncomputable section

open Filter
open scoped Topology

set_option autoImplicit false

/-- Equal scalar coordinates in two independently isometric frames can
represent opposite physical vectors with the same energy. -/
theorem changing_scalar_frames :
    ∃ F G : ℝ ≃ₗᵢ[ℝ] ℝ, ‖(1 : ℝ) - 1‖ = 0 ∧
      ‖F 1‖^2 - ‖G 1‖^2 = 0 ∧ ‖G 1 - F 1‖ = 2 := by
  refine ⟨LinearIsometryEquiv.refl ℝ ℝ, LinearIsometryEquiv.neg ℝ, ?_⟩
  norm_num [Real.norm_eq_abs]

/-- A single reversal of the real slow component with zero fast component. -/
def slowSignFlip (j : ℕ) : State ℝ ℝ :=
  WithLp.toLp 2 (if j = 0 then (1 : ℝ) else -1, 0)

/-- With a unit fast clock and a zero slow clock the incoming loss and the
fast increment bounds allow a length-one sign flip if the slow increment
bound is dropped. The energy here is the usual positive definite norm. -/
theorem energy_without_slow_orientation :
    (∀ j < 1, ‖(slowSignFlip j).snd‖^2 ≤ drop slowSignFlip j ∧
      ‖(slowSignFlip (j+1)).snd - (slowSignFlip j).snd‖ ≤ ‖(slowSignFlip j).snd‖) ∧
    loss slowSignFlip 1 = 0 ∧ ‖slowSignFlip 1 - slowSignFlip 0‖ = 2 := by
  constructor
  · intro j hj
    have : j = 0 := by omega
    subst j
    norm_num [slowSignFlip, drop, WithLp.prod_norm_sq_eq_of_L2]
  · norm_num [slowSignFlip, loss, WithLp.prod_norm_sq_eq_of_L2, WithLp.prod_norm_eq_of_L2, Real.norm_eq_abs]

private def denominator (t : ℝ) : ℂ := 1 - (t : ℂ) * Complex.I

private theorem denominator_lower (t : ℝ) : 1 ≤ ‖denominator t‖ := by
  simpa [denominator, Complex.sub_re, Complex.mul_re] using Complex.abs_re_le_norm (denominator t)

private theorem denominator_ne (t : ℝ) : denominator t ≠ 0 := by
  intro hz
  have h := denominator_lower t
  rw [hz, norm_zero] at h
  linarith

/-- A rational arc from 1 to i, parametrized without trigonometric constants. -/
private def arc (t : ℝ) : ℂ := (1 + (t : ℂ) * Complex.I) / denominator t

private theorem arc_unit (t : ℝ) : ‖arc t‖ = 1 := by
  have conj : 1 + (t : ℂ) * Complex.I = (starRingEnd ℂ) (denominator t) := by simp [denominator]
  rw [arc, norm_div, conj, Complex.norm_conj, div_self (norm_ne_zero_iff.mpr (denominator_ne t))]

private theorem arc_zero : arc 0 = 1 := by simp [arc, denominator]
private theorem arc_one : arc 1 = Complex.I := by
  apply (div_eq_iff (denominator_ne 1)).mpr
  simp [denominator, mul_sub, add_comm]

private theorem arc_lipschitz (s t : ℝ) : ‖arc s - arc t‖ ≤ 2 * |s-t| := by
  have diff : arc s - arc t = (2 * (↑(s-t) : ℂ) * Complex.I) / (denominator s * denominator t) := by
    unfold arc
    field_simp [denominator_ne]
    simp only [denominator, Complex.ofReal_sub]
    ring
  rw [diff, norm_div, norm_mul, norm_mul, norm_mul, Complex.norm_I, mul_one, Complex.norm_real,
    Real.norm_eq_abs]
  norm_num only [Complex.norm_ofNat]
  exact div_le_self (mul_nonneg (by norm_num) (abs_nonneg _)) (one_le_mul_of_one_le_of_one_le
    (denominator_lower s) (denominator_lower t))

private def point (r t : ℝ) : State ℂ (EuclideanSpace ℝ (Fin 3)) := WithLp.toLp 2 ((r : ℂ) * arc t, 0)

private theorem point_norm {r : ℝ} (hr : 0 ≤ r) (t : ℝ) : ‖point r t‖ = r := by
  rw [WithLp.prod_norm_eq_of_L2]
  simp [point, arc_unit, Real.sqrt_sq hr]

private theorem point_move {r s t ε : ℝ} (er : ε ≤ r) (ep : 0 ≤ ε)
    (sp : 0 ≤ s) (ds : s = r - ε^2) :
    ‖(point s (t+ε)).fst - (point r t).fst‖ ≤ 3 * ε * r := by
  change ‖(s : ℂ) * arc (t+ε) - (r : ℂ) * arc t‖ ≤ _
  have diff : (s : ℂ) * arc (t+ε) - (r : ℂ) * arc t =
      (s : ℂ) * (arc (t+ε) - arc t) + (↑(s-r) : ℂ) * arc t := by push_cast; ring
  have arcstep := arc_lipschitz (t+ε) t
  rw [add_sub_cancel_left, abs_of_nonneg ep] at arcstep
  have radiusstep : |s-r| = ε^2 := by rw [ds, sub_right_comm, sub_self, zero_sub, abs_neg, abs_of_nonneg (sq_nonneg _)]
  rw [diff]
  apply (norm_add_le _ _).trans
  rw [norm_mul, norm_mul, arc_unit, Complex.norm_of_nonneg sp, Complex.norm_real,
    Real.norm_eq_abs, mul_one, radiusstep]
  calc
    _ ≤ s * (2*ε) + ε^2 := add_le_add (mul_le_mul_of_nonneg_left arcstep sp) le_rfl
    _ ≤ 3*ε*r := by
      have sr : s ≤ r := by linarith only [ds, sq_nonneg ε]
      nlinarith only [mul_le_mul_of_nonneg_right sr ep, mul_le_mul_of_nonneg_left er ep]


/-- The original local bounds specialized to a=0, c=1, C=3, with √b replacing
b only in the slow increment. -/
def SqrtSlowWord (m : ℕ) (u : ℕ → State ℂ (EuclideanSpace ℝ (Fin 3))) (b : ℝ) : Prop :=
  0 ≤ b ∧ ∀ j < m,
    b * ‖u j‖^2 ≤ drop u j ∧
    ‖(u (j+1)).fst - (u j).fst‖ ≤ 3 * Real.sqrt b * ‖u j‖ ∧
    ‖(u (j+1)).snd - (u j).snd‖ ≤ 3 * b * ‖u j‖

/-- At node j use radius 1−j/m² and circular coordinate (1+i j/m)/(1−i j/m).
The three fast coordinates stay zero. -/
def arcWord (m j : ℕ) : State ℂ (EuclideanSpace ℝ (Fin 3)) :=
  point (1 - (j : ℝ) * (1/(m : ℝ))^2) ((j : ℝ) * (1/(m : ℝ)))

/-- Uniform bounded total variation, endpoint displacement at least one,
and a loss tending to zero at the explicit rate 2/m. -/
theorem arc_word_bounds (m : ℕ) (hm : 2 ≤ m) :
    SqrtSlowWord m (arcWord m) ((1/(m : ℝ))^2) ∧
    (∑ j ∈ Finset.range m, ‖(arcWord m (j+1)).fst - (arcWord m j).fst‖) ≤ 3 ∧
    0 ≤ loss (arcWord m) m ∧ loss (arcWord m) m ≤ 2/(m : ℝ) ∧
    1 ≤ ‖arcWord m m - arcWord m 0‖ := by
  let ε : ℝ := 1/m
  let R := fun j : ℕ => 1 - (j : ℝ) * ε^2
  let T := fun j : ℕ => (j : ℝ) * ε
  have hm' : (2:ℝ) ≤ m := by exact_mod_cast hm
  have mp : (0:ℝ) < m := by linarith
  have ep : 0 < ε := one_div_pos.mpr mp
  have half : ε ≤ 1/2 := one_div_le_one_div_of_le (by norm_num) hm'
  have inv : (m : ℝ) * ε = 1 := by dsimp [ε]; field_simp
  have finalDecrease : (m : ℝ) * ε^2 = ε := by rw [sq, ← mul_assoc, inv, one_mul]
  have radius {j : ℕ} (hj : j ≤ m) : ε ≤ R j ∧ R j ≤ 1 := by
    have hle := mul_le_mul_of_nonneg_right (show (j:ℝ) ≤ m by exact_mod_cast hj) (sq_nonneg ε)
    rw [finalDecrease] at hle
    have hpos : 0 ≤ (j:ℝ) * ε^2 := by positivity
    dsimp [R]
    constructor <;> linarith only [hle, hpos, half]
  have radiusStep (j : ℕ) : R (j+1) = R j - ε^2 := by dsimp [R]; push_cast; ring
  have phaseStep (j : ℕ) : T (j+1) = T j + ε := by dsimp [T]; push_cast; ring
  have magnitude {j : ℕ} (hj : j ≤ m) : ‖arcWord m j‖ = R j :=
    point_norm (ep.le.trans (radius hj).1) (T j)
  have steps : SqrtSlowWord m (arcWord m) (ε^2) := by
    refine ⟨sq_nonneg _, ?_⟩
    intro j hj
    have r0 := ep.le.trans (radius hj.le).1
    have s0 := ep.le.trans (radius hj).1
    have r1 := (radius hj.le).2
    refine ⟨?_, ?_, ?_⟩
    · rw [drop, magnitude hj.le, magnitude hj]
      calc
        ε^2 * (R j)^2 ≤ ε^2 * (R j + R (j+1)) :=
          mul_le_mul_of_nonneg_left (by nlinarith only [s0, mul_nonneg r0 (sub_nonneg.mpr r1)]) (sq_nonneg _)
        _ = _ := by rw [radiusStep]; ring
    · rw [Real.sqrt_sq ep.le, magnitude hj.le]
      change ‖(point (R (j+1)) (T (j+1))).fst - (point (R j) (T j)).fst‖ ≤ _
      rw [phaseStep]
      exact point_move (radius hj.le).1 ep.le s0 (radiusStep j)
    · change ‖(0 : EuclideanSpace ℝ (Fin 3)) - 0‖ ≤ 3 * ε^2 * ‖arcWord m j‖
      rw [sub_self, norm_zero]
      positivity
  have totalVariation : (∑ j ∈ Finset.range m, ‖(arcWord m (j+1)).fst - (arcWord m j).fst‖) ≤ 3 := by
    calc
      _ ≤ ∑ _j ∈ Finset.range m, 3 * ε := by
        apply Finset.sum_le_sum
        intro j hj
        have jp := Finset.mem_range.mp hj
        have move := (steps.2 j jp).2.1
        rw [Real.sqrt_sq ep.le, magnitude jp.le] at move
        exact move.trans (mul_le_of_le_one_right (by positivity) (radius jp.le).2)
      _ = _ := by simp only [Finset.sum_const, Finset.card_range, nsmul_eq_mul]; linarith only [inv]
  have initial : R 0 = 1 := by simp [R]
  have terminal : R m = 1 - ε := by simp only [R, finalDecrease]
  have value : loss (arcWord m) m = 1 - (1-ε)^2 := by
    rw [loss, magnitude (Nat.zero_le m), magnitude le_rfl, initial, terminal, one_pow]
  refine ⟨steps, totalVariation, ?_, ?_, ?_⟩
  · rw [value]
    nlinarith only [ep.le, half, mul_nonneg ep.le (show 0 ≤ 1-ε by linarith)]
  · rw [value, show 2 / (m:ℝ) = 2*ε by dsimp [ε]; ring]
    nlinarith only [sq_nonneg ε]
  · apply le_trans _ (WithLp.norm_fst_le ℂ (arcWord m m - arcWord m 0))
    change 1 ≤ ‖((R m : ℝ) : ℂ) * arc (T m) - ((R 0 : ℝ) : ℂ) * arc (T 0)‖
    rw [show T m = 1 from inv, show T 0 = 0 by simp [T], arc_one, arc_zero, initial]
    simpa using Complex.abs_re_le_norm (((R m : ℝ) : ℂ) * Complex.I - (1 : ℂ))

theorem arc_word_loss_tendsto_zero : Tendsto (fun m => loss (arcWord m) m) atTop (𝓝 0) := by
  have upper : Tendsto (fun m : ℕ => 2 / (m : ℝ)) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds upper
  · filter_upwards [eventually_ge_atTop 2] with m hm using (arc_word_bounds m hm).2.2.1
  · filter_upwards [eventually_ge_atTop 2] with m hm using (arc_word_bounds m hm).2.2.2.1

/-- No finite gain works for the square-root slow clock, even for these
bounded-variation words in a fixed two-dimensional real slow plane. -/
theorem sqrt_slow_no_uniform_constant (K : ℝ) :
    ∃ (m : ℕ) (u : ℕ → State ℂ (EuclideanSpace ℝ (Fin 3))) (b : ℝ), SqrtSlowWord m u b ∧
      (∑ j ∈ Finset.range m, ‖(u (j+1)).fst - (u j).fst‖) ≤ 3 ∧
      0 ≤ loss u m ∧ K * Real.sqrt (loss u m) < ‖u m - u 0‖ := by
  obtain ⟨m, high⟩ := exists_nat_gt (max 2 (2*K^2))
  have hm : 2 ≤ m := by exact_mod_cast (le_max_left _ _).trans high.le
  have mp : 0 < (m : ℝ) := by exact_mod_cast (by omega : 0 < m)
  obtain ⟨steps, variation, nonneg, small, far⟩ := arc_word_bounds m hm
  refine ⟨m, arcWord m, (1/(m:ℝ))^2, steps, variation, nonneg, lt_of_lt_of_le ?_ far⟩
  have power : (K * Real.sqrt (loss (arcWord m) m))^2 < 1 := by
    rw [mul_pow, Real.sq_sqrt nonneg]
    apply (mul_le_mul_of_nonneg_left small (sq_nonneg K)).trans_lt
    rw [← mul_div_assoc, div_lt_one mp]
    linarith only [(le_max_right _ _).trans_lt high]
  by_contra! large
  nlinarith only [power, mul_self_le_mul_self (by norm_num : (0:ℝ) ≤ 1) large]

end
end Max.RemeshingTwoClock.Controls

/-- info: 'Max.RemeshingTwoClock.Controls.sqrt_slow_no_uniform_constant' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Max.RemeshingTwoClock.Controls.sqrt_slow_no_uniform_constant
