import Max.Hypotheses.PolyMax.Lone.Hidden

/-! # The potential along a line

Sites lie in a real inner product space, z is a point that is not a
site and u a unit vector. `Hidden.change` writes the change of the
potential between two points with the heights `Lone.gap` and the
weights at the first point, with no equilibrium assumed. Along the
line through z in the direction u the squared distance to a site
changes by 2t times a constant plus t² (`Hidden.dist_line`), and each
height is the square of that change times a quotient (`Hidden.gap_sq`).
So near t = 0 the change of the potential is t times a constant plus t²
times a function κ continuous at zero, with an explicit value there
(`Hidden.line`).

`Hidden.quad_min` reads the two conditions for a local minimum from
such an expansion: the constant vanishes and κ(0) is nonnegative.
`Hidden.second` applies it to the potential minus δ times the squared
norm. No derivative is taken.
-/

namespace Max.Hypotheses.PolyMax.Lone.Hidden

open Electrostatics Finset Challenge Filter Topology
open scoped RealInnerProductSpace

set_option autoImplicit false
noncomputable section

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
variable {n : ℕ} {a : Fin n → V} {q : Fin n → ℝ} {u z : V} {δ : ℝ}

/-- The height of the inverse square root at the square of s above its tangent line at the
square of r, in terms of the difference of the squares. -/
theorem gap_sq {r s : ℝ} (hr : 0 < r) (hs : 0 < s) :
    gap r s = (s ^ 2 - r ^ 2) ^ 2 * (s + 2 * r) / (2 * r ^ 3 * s * (s + r) ^ 2) := by
  have sum : s + r ≠ 0 := by positivity
  rw [gap_eq hr hs]
  field_simp
  ring

omit [InnerProductSpace ℝ V] in
/-- From a point z to a point y the potential changes by the sum over the sites of the
charge times the height of the inverse square root above its tangent line at the squared
distance from z, taken at the squared distance from y, minus half the sum over the sites of
the weight at z times the change of the squared distance. -/
theorem change (y z : V) :
    Kelvin.potential a q y - Kelvin.potential a q z =
      ∑ j, q j * gap (dist z (a j)) (dist y (a j)) -
        1 / 2 * ∑ j, weight a q z j * (dist y (a j) ^ 2 - dist z (a j) ^ 2) := by
  simp only [Kelvin.potential,gap,weight,mul_sum,← sum_sub_distrib]
  exact sum_congr rfl fun j _ => by ring

/-- Along a line with unit direction the squared distance to a site is quadratic in the
parameter. -/
theorem dist_line (hu : ‖u‖ = 1) (t : ℝ) (j : Fin n) :
    dist (z + t • u) (a j) ^ 2 - dist z (a j) ^ 2 = 2 * t * ⟪z - a j, u⟫ + t ^ 2 := by
  rw [dist_eq_norm,dist_eq_norm,show z + t • u - a j = (z - a j) + t • u by abel,
    norm_add_sq_real,norm_smul,hu,real_inner_smul_right,Real.norm_eq_abs,mul_one,sq_abs]
  ring

/-- Along the line through a point z that is not a site, with unit direction u, the potential
at parameter t near zero exceeds that at z by -t times the sum of the weights at z paired
with the components of the displacements from the sites along u, plus t² times a function
continuous at zero. Its value at zero is three halves of the sum of the charges times the
squared components over the fifth powers of the distances, minus half the sum of the
weights. -/
theorem line (hz : ∀ j, z ≠ a j) (hu : ‖u‖ = 1) :
    ∃ κ : ℝ → ℝ, ContinuousAt κ 0 ∧
      κ 0 = 3 / 2 * ∑ j, q j * ⟪z - a j, u⟫ ^ 2 / dist z (a j) ^ 5 -
        (∑ j, weight a q z j) / 2 ∧
      ∀ᶠ t in 𝓝 (0 : ℝ), Kelvin.potential a q (z + t • u) - Kelvin.potential a q z =
        -t * ∑ j, weight a q z j * ⟪z - a j, u⟫ + t ^ 2 * κ t := by
  refine ⟨fun t => ∑ j, q j * ((2 * ⟪z - a j, u⟫ + t) ^ 2 *
      (dist (z + t • u) (a j) + 2 * dist z (a j)) /
      (2 * dist z (a j) ^ 3 * dist (z + t • u) (a j) *
        (dist (z + t • u) (a j) + dist z (a j)) ^ 2)) - (∑ j, weight a q z j) / 2,?_,?_,?_⟩
  · have each (j : Fin n) : ContinuousAt (fun t : ℝ => q j * ((2 * ⟪z - a j, u⟫ + t) ^ 2 *
        (dist (z + t • u) (a j) + 2 * dist z (a j)) /
        (2 * dist z (a j) ^ 3 * dist (z + t • u) (a j) *
          (dist (z + t • u) (a j) + dist z (a j)) ^ 2))) 0 := by
      have r := dist_pos.mpr (hz j)
      refine continuousAt_const.mul (ContinuousAt.div (by fun_prop) (by fun_prop) ?_)
      simp only [zero_smul,add_zero]
      positivity
    exact ContinuousAt.sub (tendsto_finsetSum _ fun j _ => each j) continuousAt_const
  · simp only [zero_smul,add_zero]
    congr 1
    rw [mul_sum]
    refine sum_congr rfl fun j _ => ?_
    have r := (dist_pos.mpr (hz j)).ne'
    field_simp
    ring
  · have ray : Tendsto (fun t : ℝ => z + t • u) (𝓝 0) (𝓝 z) := by
      have cont : Continuous fun t : ℝ => z + t • u := by fun_prop
      simpa using cont.tendsto 0
    filter_upwards [ray.eventually (eventually_all.mpr fun j => eventually_ne_nhds (hz j))]
      with t ht
    have g (j : Fin n) : q j * gap (dist z (a j)) (dist (z + t • u) (a j)) =
        t ^ 2 * (q j * ((2 * ⟪z - a j, u⟫ + t) ^ 2 *
          (dist (z + t • u) (a j) + 2 * dist z (a j)) /
          (2 * dist z (a j) ^ 3 * dist (z + t • u) (a j) *
            (dist (z + t • u) (a j) + dist z (a j)) ^ 2))) := by
      rw [gap_sq (dist_pos.mpr (hz j)) (dist_pos.mpr (ht j)),dist_line hu]
      ring
    have w (j : Fin n) : weight a q z j * (dist (z + t • u) (a j) ^ 2 - dist z (a j) ^ 2) =
        2 * t * (weight a q z j * ⟪z - a j, u⟫) + t ^ 2 * weight a q z j := by
      rw [dist_line hu]
      ring
    rw [change,sum_congr rfl fun j _ => g j,sum_congr rfl fun j _ => w j,sum_add_distrib,
      ← mul_sum,← mul_sum,← mul_sum]
    ring

/-- If t c + t² κ(t) is nonnegative for t near zero and κ is continuous at zero, then c is
zero and κ(0) is nonnegative. -/
theorem quad_min {c : ℝ} {κ : ℝ → ℝ} (cont : ContinuousAt κ 0)
    (least : ∀ᶠ t in 𝓝 (0 : ℝ), 0 ≤ t * c + t ^ 2 * κ t) : c = 0 ∧ 0 ≤ κ 0 := by
  have zero : c = 0 := by
    by_contra hc
    have bound : ∀ᶠ t in 𝓝 (0 : ℝ), |κ t| < |κ 0| + 1 :=
      (continuous_abs.continuousAt.comp cont).eventually (gt_mem_nhds (lt_add_one _))
    obtain ⟨ε,hε,h⟩ := Metric.eventually_nhds_iff.mp (least.and bound)
    obtain ⟨B,hB⟩ : ∃ B, B = |κ 0| + 1 := ⟨_,rfl⟩
    rw [← hB] at h
    have B0 : 0 < B := by rw [hB]; positivity
    have c0 : 0 < |c| := abs_pos.mpr hc
    obtain ⟨η,η0,ηε,ηc⟩ : ∃ η, 0 < η ∧ η < ε ∧ η * B ≤ |c| / 2 := by
      refine ⟨min (ε / 2) (|c| / (2 * B)),lt_min (by positivity) (by positivity),
        (min_le_left _ _).trans_lt (half_lt_self hε),?_⟩
      calc min (ε / 2) (|c| / (2 * B)) * B ≤ |c| / (2 * B) * B :=
            mul_le_mul_of_nonneg_right (min_le_right _ _) B0.le
        _ = |c| / 2 := by field_simp
    have sq : η ^ 2 * B = η * (η * B) := by ring
    have half := mul_le_mul_of_nonneg_left ηc η0.le
    rcases lt_or_gt_of_ne hc with neg | pos
    · obtain ⟨ge,lt⟩ := h (y := η) (by rw [Real.dist_eq,sub_zero,abs_of_pos η0]; exact ηε)
      have top := mul_lt_mul_of_pos_left (abs_lt.mp lt).2 (pow_pos η0 2)
      rw [abs_of_neg neg] at half
      have e : η * (-c / 2) = -(η * c) / 2 := by ring
      have s := mul_neg_of_pos_of_neg η0 neg
      linarith
    · obtain ⟨ge,lt⟩ := h (y := -η)
        (by rw [Real.dist_eq,sub_zero,abs_neg,abs_of_pos η0]; exact ηε)
      have top := mul_lt_mul_of_pos_left (abs_lt.mp lt).2 (pow_pos η0 2)
      rw [abs_of_pos pos] at half
      have e : η * (c / 2) = η * c / 2 := by ring
      have s := mul_pos η0 pos
      have flip : (-η) ^ 2 = η ^ 2 := by ring
      rw [flip] at ge
      linarith
  refine ⟨zero,?_⟩
  by_contra neg
  have low : ∀ᶠ t in 𝓝 (0 : ℝ), κ t < 0 := cont.eventually (gt_mem_nhds (not_le.mp neg))
  obtain ⟨ε,hε,h⟩ := Metric.eventually_nhds_iff.mp (least.and low)
  obtain ⟨ge,lt⟩ := h (y := ε / 2)
    (by rw [Real.dist_eq,sub_zero,abs_of_pos (half_pos hε)]; exact half_lt_self hε)
  rw [zero,mul_zero,zero_add] at ge
  exact (mul_neg_of_pos_of_neg (pow_pos (half_pos hε) 2) lt).not_ge ge

/-- Let the potential minus δ times the squared norm have a local minimum at a point z that
is not a site, and let u be a unit vector. Then the weights at z paired with the components
of the displacements from the sites along u, plus 2δ times the component of z along u,
vanish. And three times the sum of the charges times the squared components over the fifth
powers of the distances is at least the sum of the weights plus 2δ. -/
theorem second (hz : ∀ j, z ≠ a j)
    (least : IsLocalMin (fun y => Kelvin.potential a q y - δ * ‖y‖ ^ 2) z) (hu : ‖u‖ = 1) :
    ∑ j, weight a q z j * ⟪z - a j, u⟫ + 2 * δ * ⟪z, u⟫ = 0 ∧
      0 ≤ 3 * ∑ j, q j * ⟪z - a j, u⟫ ^ 2 / dist z (a j) ^ 5 -
        ∑ j, weight a q z j - 2 * δ := by
  obtain ⟨κ,cont,val,eq⟩ := line (q := q) hz hu
  have ray : Tendsto (fun t : ℝ => z + t • u) (𝓝 0) (𝓝 z) := by
    have cont : Continuous fun t : ℝ => z + t • u := by fun_prop
    simpa using cont.tendsto 0
  have h : ∀ᶠ t in 𝓝 (0 : ℝ),
      0 ≤ t * -(∑ j, weight a q z j * ⟪z - a j, u⟫ + 2 * δ * ⟪z, u⟫) +
        t ^ 2 * (κ t - δ) := by
    filter_upwards [eq,ray.eventually least] with t e m
    have nrm : ‖z + t • u‖ ^ 2 = ‖z‖ ^ 2 + 2 * t * ⟪z, u⟫ + t ^ 2 := by
      rw [norm_add_sq_real,norm_smul,hu,real_inner_smul_right,Real.norm_eq_abs,mul_one,
        sq_abs]
      ring
    have m' : Kelvin.potential a q z - δ * ‖z‖ ^ 2 ≤
        Kelvin.potential a q (z + t • u) - δ * ‖z + t • u‖ ^ 2 := m
    rw [nrm] at m'
    linarith
  obtain ⟨c0,k0⟩ := quad_min (κ := fun t => κ t - δ) (cont.sub continuousAt_const) h
  exact ⟨neg_eq_zero.mp c0,by linarith⟩

end

end Max.Hypotheses.PolyMax.Lone.Hidden
