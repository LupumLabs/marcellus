import Navier.Stokes3Analytic.Bilinear
import Mathlib.LinearAlgebra.CrossProduct

/-! Pressure of the bilinear convection pair and its coefficient-norm bounds.

`pressure L a b l = -(1 / |kappa l|^2) ∑_m (kappa l · a (l - m)) (kappa l · b m)`, zero at the
mean mode. For solenoidal `a` it is the pressure whose gradient `i kappa l pressure l` closes
`B`: `B = convolve + i kappa pressure` (`B_eq_convolve_add_gradient`). The single-pair kernel is
`gamma p q = |kappa p × kappa q|^2 / (|kappa p| |kappa q| |kappa (p + q)|^2) <= 1`; for a real
input the sign pair `(p, q)`, `(p, -q)` gives `gamma p q + gamma p (-q) <= 1`. -/

namespace Navier.Stokes3Analytic.Pressure

open Bilinear Matrix

/-! ### Geometry -/

/-- The physical cross product `kappa p × kappa q`. -/
noncomputable def cross (L : Lengths) (p q : Mode) : EuclideanSpace ℝ (Fin 3) :=
  WithLp.toLp 2 ((kappa L p).ofLp ⨯₃ (kappa L q).ofLp)

/-- Lagrange identity `|u × v|^2 = |u|^2 |v|^2 - (u · v)^2`. -/
theorem norm_cross_sq (L : Lengths) (p q : Mode) :
    ‖cross L p q‖ ^ 2 =
      ‖kappa L p‖ ^ 2 * ‖kappa L q‖ ^ 2 - inner ℝ (kappa L p) (kappa L q) ^ 2 := by
  have self : ∀ x : EuclideanSpace ℝ (Fin 3), ‖x‖ ^ 2 = x.ofLp ⬝ᵥ x.ofLp := fun x => by
    rw [← real_inner_self_eq_norm_sq, EuclideanSpace.inner_eq_star_dotProduct, star_trivial]
  rw [self, self, self, real_inner_comm, EuclideanSpace.inner_eq_star_dotProduct, star_trivial]
  simp only [cross, cross_dot_cross, dotProduct_comm (kappa L q).ofLp (kappa L p).ofLp]
  ring

theorem kappa_eq_zero_iff (L : Lengths) (l : Mode) : kappa L l = 0 ↔ l = 0 := by
  constructor
  · intro zero
    funext i
    have := congrArg (fun x : EuclideanSpace ℝ (Fin 3) => x i) zero
    simp only [kappa_apply, PiLp.zero_apply, div_eq_zero_iff, mul_eq_zero, OfNat.ofNat_ne_zero,
      Real.pi_ne_zero, false_or, Int.cast_eq_zero, (L.positive i).ne', or_false] at this
    exact this
  · rintro rfl
    exact kappa_zero L

/-- The real wave vector with complex components. -/
noncomputable def complexify (x : EuclideanSpace ℝ (Fin 3)) : EuclideanSpace ℂ (Fin 3) :=
  WithLp.toLp 2 fun i => ((x i : ℝ) : ℂ)

theorem norm_complexify (x : EuclideanSpace ℝ (Fin 3)) : ‖complexify x‖ = ‖x‖ := by
  rw [EuclideanSpace.norm_eq, EuclideanSpace.norm_eq]
  simp [complexify]

/-- A pairing that vanishes on `kappa p` is bounded by the component of `kappa q` orthogonal
to `kappa p`, of length `|kappa p × kappa q| / |kappa p|`. -/
theorem norm_dot_mul_le {L : Lengths} {p q : Mode} {v : EuclideanSpace ℂ (Fin 3)}
    (orthogonal : dot L p v = 0) :
    ‖dot L q v‖ * ‖kappa L p‖ ≤ ‖cross L p q‖ * ‖v‖ := by
  by_cases zero : ‖kappa L p‖ = 0
  · rw [zero, mul_zero]
    positivity
  set r := ‖kappa L p‖
  set c : ℝ := inner ℝ (kappa L p) (kappa L q) / r ^ 2
  set w := kappa L q - c • kappa L p
  have pairing : dot L q v = inner ℂ (complexify w) v := by
    have : dot L q v = dot L q v - (c : ℂ) * dot L p v := by rw [orthogonal, mul_zero, sub_zero]
    rw [this]
    simp only [dot, complexify, w, PiLp.inner_apply, PiLp.sub_apply, PiLp.smul_apply,
      smul_eq_mul, RCLike.inner_apply, Complex.ofReal_sub, Complex.ofReal_mul, map_sub, map_mul,
      Complex.conj_ofReal, Finset.mul_sum, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun i _ => ?_
    ring
  have length : ‖w‖ * r = ‖cross L p q‖ := by
    have positive : 0 < r := lt_of_le_of_ne (norm_nonneg _) (Ne.symm zero)
    have square : (‖w‖ * r) ^ 2 = ‖cross L p q‖ ^ 2 := by
      rw [norm_cross_sq, mul_pow, norm_sub_sq_real, norm_smul, inner_smul_right, mul_pow,
        Real.norm_eq_abs, sq_abs]
      simp only [c]
      field_simp
      rw [real_inner_comm (kappa L p) (kappa L q)]
      ring
    exact (pow_left_inj₀ (mul_nonneg (norm_nonneg _) positive.le) (norm_nonneg _)
      two_ne_zero).mp square
  calc ‖dot L q v‖ * r ≤ ‖w‖ * ‖v‖ * r := by
        rw [pairing, ← norm_complexify w]
        exact mul_le_mul_of_nonneg_right (norm_inner_le_norm _ _) (norm_nonneg _)
    _ = ‖cross L p q‖ * ‖v‖ := by rw [← length]; ring

/-- Single-pair kernel norm `gamma p q = |p × q|^2 / (|p| |q| |p + q|^2)`, zero when parallel or
degenerate. -/
noncomputable def gamma (L : Lengths) (p q : Mode) : ℝ :=
  ‖cross L p q‖ ^ 2 / (‖kappa L p‖ * ‖kappa L q‖ * ‖kappa L (p + q)‖ ^ 2)

theorem gamma_nonneg (L : Lengths) (p q : Mode) : 0 ≤ gamma L p q := by
  unfold gamma
  positivity

theorem norm_cross_comm (L : Lengths) (p q : Mode) : ‖cross L q p‖ = ‖cross L p q‖ := by
  have square : ‖cross L q p‖ ^ 2 = ‖cross L p q‖ ^ 2 := by
    rw [norm_cross_sq, norm_cross_sq, real_inner_comm]
    ring
  exact (pow_left_inj₀ (norm_nonneg _) (norm_nonneg _) two_ne_zero).mp square

/-- For solenoidal `b`, `kappa (p + q) · b q = kappa p · b q`. -/
theorem dot_input_frequency {L : Lengths} {b : Coeff} (solenoidal : Solenoidal L b) (p q : Mode) :
    dot L (p + q) (b q) = dot L p (b q) := by
  have := dot_output_frequency solenoidal (q + p) p
  rwa [add_sub_cancel_right, add_comm q p, eq_comm] at this

/-- The single-pair kernel: for solenoidal mean-zero `a`, `b`,
`|(kappa (p + q) · a p) (kappa (p + q) · b q)| <= |p × q|^2 / (|p| |q|) |a p| |b q|`. -/
theorem pair_kernel {L : Lengths} {a b : Coeff} (solenoidal_a : Solenoidal L a)
    (solenoidal_b : Solenoidal L b) (mean_a : MeanZero a) (mean_b : MeanZero b) (p q : Mode) :
    ‖dot L (p + q) (a p) * dot L (p + q) (b q)‖ ≤
      ‖cross L p q‖ ^ 2 / (‖kappa L p‖ * ‖kappa L q‖) * (‖a p‖ * ‖b q‖) := by
  have first : dot L (p + q) (a p) = dot L q (a p) := by
    have := dot_output_frequency solenoidal_a (p + q) q
    rwa [add_sub_cancel_right, eq_comm] at this
  rw [first, dot_input_frequency solenoidal_b, norm_mul]
  by_cases zero_p : ‖kappa L p‖ = 0
  · rw [norm_eq_zero, kappa_eq_zero_iff] at zero_p
    subst zero_p
    simp [show a 0 = 0 from mean_a, dot]
  by_cases zero_q : ‖kappa L q‖ = 0
  · rw [norm_eq_zero, kappa_eq_zero_iff] at zero_q
    subst zero_q
    simp [show b 0 = 0 from mean_b, dot]
  have bound_a := norm_dot_mul_le (q := q) (solenoidal_a p)
  have bound_b := norm_dot_mul_le (q := p) (solenoidal_b q)
  rw [norm_cross_comm] at bound_b
  have positive_p : 0 < ‖kappa L p‖ := lt_of_le_of_ne (norm_nonneg _) (Ne.symm zero_p)
  have positive_q : 0 < ‖kappa L q‖ := lt_of_le_of_ne (norm_nonneg _) (Ne.symm zero_q)
  rw [div_mul_eq_mul_div, le_div_iff₀ (mul_pos positive_p positive_q)]
  calc ‖dot L q (a p)‖ * ‖dot L p (b q)‖ * (‖kappa L p‖ * ‖kappa L q‖)
      = (‖dot L q (a p)‖ * ‖kappa L p‖) * (‖dot L p (b q)‖ * ‖kappa L q‖) := by ring
    _ ≤ (‖cross L p q‖ * ‖a p‖) * (‖cross L p q‖ * ‖b q‖) :=
        mul_le_mul bound_a bound_b (by positivity) (by positivity)
    _ = ‖cross L p q‖ ^ 2 * (‖a p‖ * ‖b q‖) := by ring

/-- The pair kernel against the output scale `|kappa (p + q)|^2`. -/
theorem pair_kernel_gamma {L : Lengths} {a b : Coeff} (solenoidal_a : Solenoidal L a)
    (solenoidal_b : Solenoidal L b) (mean_a : MeanZero a) (mean_b : MeanZero b) (p q : Mode) :
    ‖dot L (p + q) (a p) * dot L (p + q) (b q)‖ ≤
      gamma L p q * (‖kappa L (p + q)‖ ^ 2 * (‖a p‖ * ‖b q‖)) := by
  by_cases zero : ‖kappa L (p + q)‖ ^ 2 = 0
  · rw [zero, zero_mul, mul_zero, norm_mul]
    have := norm_dot_le L (p + q) (a p)
    rw [pow_eq_zero_iff two_ne_zero] at zero
    rw [zero, zero_mul] at this
    rw [norm_le_zero_iff.mp this, norm_zero, zero_mul]
  rw [← mul_assoc, gamma, ← div_div, div_mul_cancel₀ _ zero]
  exact pair_kernel solenoidal_a solenoidal_b mean_a mean_b p q

/-- Lagrange and polarization data for the pairs `(p, q)` and `(p, -q)`. -/
theorem cross_data (L : Lengths) (p q : Mode) :
    ‖cross L p q‖ ^ 2 = ‖kappa L p‖ ^ 2 * ‖kappa L q‖ ^ 2 - inner ℝ (kappa L p) (kappa L q) ^ 2 ∧
    ‖kappa L (p + q)‖ ^ 2 =
      ‖kappa L p‖ ^ 2 + 2 * inner ℝ (kappa L p) (kappa L q) + ‖kappa L q‖ ^ 2 ∧
    ‖cross L p (-q)‖ ^ 2 = ‖cross L p q‖ ^ 2 ∧ ‖kappa L (-q)‖ = ‖kappa L q‖ ∧
    ‖kappa L (p + -q)‖ ^ 2 =
      ‖kappa L p‖ ^ 2 - 2 * inner ℝ (kappa L p) (kappa L q) + ‖kappa L q‖ ^ 2 := by
  refine ⟨norm_cross_sq L p q, by rw [kappa_add, norm_add_sq_real], ?_, by
    rw [kappa_neg, norm_neg], by rw [kappa_add, kappa_neg, ← sub_eq_add_neg, norm_sub_sq_real]⟩
  rw [norm_cross_sq, norm_cross_sq, kappa_neg, norm_neg, inner_neg_right, neg_sq]

/-- The complex kernel is at most one: `|p × q|^2 <= |p| |q| |p + q|^2`. -/
theorem gamma_le_one (L : Lengths) (p q : Mode) : gamma L p q ≤ 1 := by
  obtain ⟨cross_sq, sum_sq, -, -, -⟩ := cross_data L p q
  have r := norm_nonneg (kappa L p)
  have s := norm_nonneg (kappa L q)
  refine div_le_one_of_le₀ ?_ (by positivity)
  rw [cross_sq, sum_sq]
  nlinarith [mul_nonneg (mul_nonneg r s) (sq_nonneg (‖kappa L p‖ - ‖kappa L q‖)),
    sq_nonneg (‖kappa L p‖ * ‖kappa L q‖ + inner ℝ (kappa L p) (kappa L q))]

/-- For `z >= 1` and `t^2 <= 1`,
`z (1 - t^2) / (2 (z^2 - t^2)) <= 1/2`, since
`z^2 - t^2 - z (1 - t^2) = (z - 1)(z + t^2)`. -/
theorem sign_pair_algebra {z t : ℝ} (one_le : 1 ≤ z) (bounded : t ^ 2 ≤ 1) :
    z * (1 - t ^ 2) / (2 * (z ^ 2 - t ^ 2)) ≤ 1 / 2 := by
  have factor : z ^ 2 - t ^ 2 - z * (1 - t ^ 2) = (z - 1) * (z + t ^ 2) := by ring
  have gap : 0 ≤ (z - 1) * (z + t ^ 2) := mul_nonneg (by linarith) (by positivity)
  rcases (show 0 ≤ z ^ 2 - t ^ 2 by nlinarith).eq_or_lt with zero | positive
  · rw [← zero, mul_zero, div_zero]
    norm_num
  rw [div_le_iff₀ (by positivity)]
  linarith

/-- Expresses the paired kernel using `z = (r^2 + s^2) / (2 r s)` and `t = d / (r s)`. -/
theorem sign_pair_formula {r s d : ℝ} (hr : 0 < r) (hs : 0 < s)
    (plus : r ^ 2 + 2 * d + s ^ 2 ≠ 0) (minus : r ^ 2 - 2 * d + s ^ 2 ≠ 0) :
    ((r ^ 2 * s ^ 2 - d ^ 2) / (r * s * (r ^ 2 + 2 * d + s ^ 2)) +
      (r ^ 2 * s ^ 2 - d ^ 2) / (r * s * (r ^ 2 - 2 * d + s ^ 2))) / 2 =
      (r ^ 2 + s ^ 2) / (2 * r * s) * (1 - (d / (r * s)) ^ 2) /
        (2 * (((r ^ 2 + s ^ 2) / (2 * r * s)) ^ 2 - (d / (r * s)) ^ 2)) := by
  have product : ((r ^ 2 + s ^ 2) / (2 * r * s)) ^ 2 - (d / (r * s)) ^ 2 =
      (r ^ 2 + 2 * d + s ^ 2) * (r ^ 2 - 2 * d + s ^ 2) / (4 * r ^ 2 * s ^ 2) := by
    field_simp
    ring
  rw [product, div_add_div _ _ (mul_ne_zero (by positivity) plus)
    (mul_ne_zero (by positivity) minus), div_div]
  field_simp
  ring

/-- The sign pair `(p, q)`, `(p, -q)`: `gamma p q + gamma p (-q) <= 1`. -/
theorem gamma_add_gamma_neg_le (L : Lengths) (p q : Mode) :
    gamma L p q + gamma L p (-q) ≤ 1 := by
  obtain ⟨cross_sq, sum_sq, cross_neg, norm_neg_q, difference_sq⟩ := cross_data L p q
  unfold gamma
  rw [cross_neg, norm_neg_q, sum_sq, difference_sq, cross_sq]
  set r := ‖kappa L p‖
  set s := ‖kappa L q‖
  set d := inner ℝ (kappa L p) (kappa L q)
  have hr : 0 ≤ r := norm_nonneg _
  have hs : 0 ≤ s := norm_nonneg _
  have nonneg : 0 ≤ r ^ 2 * s ^ 2 - d ^ 2 := by rw [← cross_sq]; positivity
  rcases nonneg.eq_or_lt with zero | positive
  · rw [← zero, zero_div, zero_div, zero_add]
    exact zero_le_one
  have pr : 0 < r := by
    rcases hr.eq_or_lt with h | h
    · rw [← h] at positive; nlinarith
    · exact h
  have ps : 0 < s := by
    rcases hs.eq_or_lt with h | h
    · rw [← h] at positive; nlinarith
    · exact h
  have below : |d| < r * s := abs_lt_of_sq_lt_sq (by nlinarith) (by positivity)
  have plus : 0 < r ^ 2 + 2 * d + s ^ 2 := by
    nlinarith [neg_abs_le d, sq_nonneg (r - s)]
  have minus : 0 < r ^ 2 - 2 * d + s ^ 2 := by
    nlinarith [le_abs_self d, sq_nonneg (r - s)]
  have rs : 0 < r * s := mul_pos pr ps
  rw [div_add_div _ _ (by positivity) (by positivity), div_le_one (by positivity)]
  have key : r * s * (r ^ 2 + 2 * d + s ^ 2) * (r * s * (r ^ 2 - 2 * d + s ^ 2)) -
      ((r ^ 2 * s ^ 2 - d ^ 2) * (r * s * (r ^ 2 - 2 * d + s ^ 2)) +
        r * s * (r ^ 2 + 2 * d + s ^ 2) * (r ^ 2 * s ^ 2 - d ^ 2)) =
      r * s * ((r - s) ^ 2 * (r * s * (r ^ 2 + s ^ 2) + 2 * d ^ 2)) := by ring
  nlinarith [show 0 ≤ r * s * ((r - s) ^ 2 * (r * s * (r ^ 2 + s ^ 2) + 2 * d ^ 2)) by positivity]

/-! ### The pressure -/

/-- Scalar Fourier coefficients. -/
abbrev Scalar := Mode → ℂ

/-- Weighted `ℓ¹` norm of scalar coefficients. -/
noncomputable def normS (ρ : ℝ) (L : Lengths) (z : Scalar) : ℝ := ∑' l, weight ρ L l * ‖z l‖

/-- Finite weighted `ℓ¹` norm of scalar coefficients. -/
def InS (ρ : ℝ) (L : Lengths) (z : Scalar) : Prop := Summable fun l => weight ρ L l * ‖z l‖

theorem termS_nonneg (ρ : ℝ) (L : Lengths) (z : Scalar) (l : Mode) :
    0 ≤ weight ρ L l * ‖z l‖ :=
  mul_nonneg (weight_pos ρ L l).le (norm_nonneg _)

theorem InS.add {ρ : ℝ} {L : Lengths} {z w : Scalar} (hz : InS ρ L z) (hw : InS ρ L w) :
    InS ρ L (z + w) :=
  (Summable.add hz hw).of_nonneg_of_le (termS_nonneg ρ L _) fun l => by
    rw [← mul_add]
    exact mul_le_mul_of_nonneg_left (norm_add_le _ _) (weight_pos ρ L l).le

theorem normS_add_le {ρ : ℝ} {L : Lengths} {z w : Scalar} (hz : InS ρ L z) (hw : InS ρ L w) :
    normS ρ L (z + w) ≤ normS ρ L z + normS ρ L w := by
  rw [normS, normS, normS, ← Summable.tsum_add hz hw]
  exact (hz.add hw).tsum_le_tsum (fun l => by
    rw [← mul_add]
    exact mul_le_mul_of_nonneg_left (norm_add_le _ _) (weight_pos ρ L l).le) (Summable.add hz hw)

/-- The summand `(kappa l · a (l - m)) (kappa l · b m)` of the pressure at output mode `l`. -/
noncomputable def pair (L : Lengths) (a b : Coeff) (l m : Mode) : ℂ :=
  dot L l (a (l - m)) * dot L l (b m)

/-- The pressure `-(1 / |kappa l|^2) ∑_m (kappa l · a (l - m)) (kappa l · b m)` of the pair
`(a, b)`: with `B = leray convolve`, the gradient `i kappa l pressure l` closes `B`
(`B_eq_convolve_add_gradient`). Zero at the mean mode. -/
noncomputable def pressure (L : Lengths) (a b : Coeff) (l : Mode) : ℂ :=
  -(∑' m, pair L a b l m) / ((‖kappa L l‖ ^ 2 : ℝ) : ℂ)

theorem pressure_zero (L : Lengths) (a b : Coeff) : pressure L a b 0 = 0 := by
  simp [pressure, kappa_zero]

theorem norm_pressure (L : Lengths) (a b : Coeff) (l : Mode) :
    ‖pressure L a b l‖ = ‖∑' m, pair L a b l m‖ / ‖kappa L l‖ ^ 2 := by
  rw [pressure, norm_div, norm_neg, Complex.norm_real, Real.norm_of_nonneg (by positivity)]

/-- The kernel estimate: a pair bound `|pair l m| <= K (l - m, m) |kappa l|^2 |a (l - m)| |b m|`
with `0 <= K <= 1` gives absolute convergence of every inner sum, membership of the
pressure, and `‖pressure‖_ρ <= ∑ K (p, q) w p |a p| w q |b q|`. -/
theorem pressure_kernel {ρ : ℝ} {L : Lengths} {a b : Coeff} (radius : 0 ≤ ρ)
    (finite_a : InX ρ L a) (finite_b : InX ρ L b) (K : Mode × Mode → ℝ)
    (K_nonneg : ∀ x, 0 ≤ K x) (K_le : ∀ x, K x ≤ 1)
    (bound : ∀ l m, ‖pair L a b l m‖ ≤ K (l - m, m) * (‖kappa L l‖ ^ 2 * (‖a (l - m)‖ * ‖b m‖))) :
    (∀ l, Summable fun m => ‖pair L a b l m‖) ∧ InS ρ L (pressure L a b) ∧
      Summable (fun x : Mode × Mode => K x * (weight ρ L x.1 * ‖a x.1‖ *
        (weight ρ L x.2 * ‖b x.2‖))) ∧
      normS ρ L (pressure L a b) ≤
        ∑' x : Mode × Mode, K x * (weight ρ L x.1 * ‖a x.1‖ * (weight ρ L x.2 * ‖b x.2‖)) := by
  set f : Mode → ℝ := fun p => weight ρ L p * ‖a p‖
  set g : Mode → ℝ := fun m => weight ρ L m * ‖b m‖
  set G : Mode × Mode → ℝ := fun x => K x * (f x.1 * g x.2) with G_def
  have product : Summable fun x : Mode × Mode => f x.1 * g x.2 :=
    Summable.mul_of_nonneg finite_a finite_b (term_nonneg ρ L a) (term_nonneg ρ L b)
  have G_summable : Summable G := product.of_nonneg_of_le
    (fun x => mul_nonneg (K_nonneg x) (mul_nonneg (term_nonneg ρ L a _) (term_nonneg ρ L b _)))
    fun x => mul_le_of_le_one_left
      (mul_nonneg (term_nonneg ρ L a _) (term_nonneg ρ L b _)) (K_le x)
  set F : Mode × Mode → ℝ := G ∘ shear with F_def
  have F_summable : Summable F := shear.summable_iff.mpr G_summable
  have reduced : ∀ l m, weight ρ L l * (K (l - m, m) * (‖a (l - m)‖ * ‖b m‖)) ≤ F (l, m) := by
    intro l m
    have split : weight ρ L l ≤ weight ρ L (l - m) * weight ρ L m := by
      have := weight_add_le radius L (l - m) m
      rwa [sub_add_cancel] at this
    have expand : F (l, m) =
        weight ρ L (l - m) * weight ρ L m * (K (l - m, m) * (‖a (l - m)‖ * ‖b m‖)) := by
      simp only [F_def, G_def, f, g, Function.comp_apply, shear, Equiv.coe_fn_mk]
      ring
    rw [expand]
    exact mul_le_mul_of_nonneg_right split
      (mul_nonneg (K_nonneg _) (mul_nonneg (norm_nonneg _) (norm_nonneg _)))
  have kernel_summable : ∀ l, Summable fun m => K (l - m, m) * (‖a (l - m)‖ * ‖b m‖) :=
    fun l => (F_summable.prod_factor l).of_nonneg_of_le
      (fun m => mul_nonneg (K_nonneg _) (mul_nonneg (norm_nonneg _) (norm_nonneg _))) fun m =>
      (le_mul_of_one_le_left (mul_nonneg (K_nonneg _) (mul_nonneg (norm_nonneg _)
        (norm_nonneg _))) (one_le_weight radius L l)).trans (reduced l m)
  have inner : ∀ l, Summable fun m => ‖pair L a b l m‖ := fun l =>
    (((kernel_summable l).mul_left (‖kappa L l‖ ^ 2)).of_nonneg_of_le (fun _ => norm_nonneg _)
      fun m => (bound l m).trans_eq (by ring))
  have mode_le : ∀ l, weight ρ L l * ‖pressure L a b l‖ ≤ ∑' m, F (l, m) := by
    intro l
    have pointwise : ‖pressure L a b l‖ ≤ ∑' m, K (l - m, m) * (‖a (l - m)‖ * ‖b m‖) := by
      rw [norm_pressure]
      by_cases zero : ‖kappa L l‖ ^ 2 = 0
      · rw [zero, div_zero]
        exact tsum_nonneg fun m =>
          mul_nonneg (K_nonneg _) (mul_nonneg (norm_nonneg _) (norm_nonneg _))
      rw [div_le_iff₀ (lt_of_le_of_ne (by positivity) (Ne.symm zero)), ← tsum_mul_right]
      exact (norm_tsum_le_tsum_norm (inner l)).trans ((inner l).tsum_le_tsum
        (fun m => (bound l m).trans_eq (by ring)) ((kernel_summable l).mul_right _))
    calc weight ρ L l * ‖pressure L a b l‖
        ≤ weight ρ L l * ∑' m, K (l - m, m) * (‖a (l - m)‖ * ‖b m‖) :=
          mul_le_mul_of_nonneg_left pointwise (weight_pos ρ L l).le
      _ = ∑' m, weight ρ L l * (K (l - m, m) * (‖a (l - m)‖ * ‖b m‖)) := tsum_mul_left.symm
      _ ≤ ∑' m, F (l, m) := ((kernel_summable l).mul_left _).tsum_le_tsum (reduced l)
          (F_summable.prod_factor l)
  have membership : InS ρ L (pressure L a b) :=
    F_summable.prod.of_nonneg_of_le (termS_nonneg ρ L _) mode_le
  refine ⟨inner, membership, G_summable, ?_⟩
  calc normS ρ L (pressure L a b) ≤ ∑' l, ∑' m, F (l, m) :=
        membership.tsum_le_tsum mode_le F_summable.prod
    _ = ∑' x, G x := by rw [← F_summable.tsum_prod, F_def]; exact shear.tsum_eq G

/-- Complex class: `‖pressure a b‖_ρ <= ‖a‖_ρ ‖b‖_ρ` for the defined `pressure`, which is the
pressure of `B` only for solenoidal `a`. No solenoidality is assumed, since the output
pairing `|kappa l · v| <= |kappa l| |v|` already gives the kernel `1`. -/
theorem pressure_estimate {ρ : ℝ} {L : Lengths} {a b : Coeff} (radius : 0 ≤ ρ)
    (finite_a : InX ρ L a) (finite_b : InX ρ L b) :
    (∀ l, Summable fun m => ‖pair L a b l m‖) ∧ InS ρ L (pressure L a b) ∧
      normS ρ L (pressure L a b) ≤ normRho ρ L a * normRho ρ L b := by
  obtain ⟨inner, membership, -, bound⟩ := pressure_kernel radius finite_a finite_b (fun _ => 1)
    (fun _ => zero_le_one) (fun _ => le_rfl) fun l m => by
      rw [pair, norm_mul, one_mul]
      calc ‖dot L l (a (l - m))‖ * ‖dot L l (b m)‖
          ≤ (‖kappa L l‖ * ‖a (l - m)‖) * (‖kappa L l‖ * ‖b m‖) :=
            mul_le_mul (norm_dot_le _ _ _) (norm_dot_le _ _ _) (norm_nonneg _) (by positivity)
        _ = ‖kappa L l‖ ^ 2 * (‖a (l - m)‖ * ‖b m‖) := by ring
  refine ⟨inner, membership, bound.trans_eq ?_⟩
  simp only [one_mul]
  exact (Summable.tsum_mul_tsum finite_a finite_b (Summable.mul_of_nonneg finite_a finite_b
    (term_nonneg ρ L a) (term_nonneg ρ L b))).symm

theorem norm_neg_of_isReal {b : Coeff} (real : IsReal b) (q : Mode) : ‖b (-q)‖ = ‖b q‖ := by
  simp [EuclideanSpace.norm_eq, real q]

/-- Real class: for solenoidal mean-zero `a`, `b` with `b` real,
`‖pressure a b‖_ρ <= (1/2) ‖a‖_ρ ‖b‖_ρ`. The double sum `∑ gamma (p, q) w p |a p| w q |b q|`
is unchanged by `q -> -q`, so it is half the sum of the paired kernel
`gamma p q + gamma p (-q) <= 1`. -/
theorem pressure_estimate_real {ρ : ℝ} {L : Lengths} {a b : Coeff} (radius : 0 ≤ ρ)
    (finite_a : InX ρ L a) (finite_b : InX ρ L b) (real_b : IsReal b)
    (solenoidal_a : Solenoidal L a) (solenoidal_b : Solenoidal L b) (mean_a : MeanZero a)
    (mean_b : MeanZero b) :
    InS ρ L (pressure L a b) ∧
      normS ρ L (pressure L a b) ≤ 1 / 2 * normRho ρ L a * normRho ρ L b := by
  obtain ⟨-, membership, G_summable, bound⟩ := pressure_kernel radius finite_a finite_b
    (fun x => gamma L x.1 x.2) (fun x => gamma_nonneg L _ _) (fun x => gamma_le_one L _ _)
    fun l m => by
      have := pair_kernel_gamma solenoidal_a solenoidal_b mean_a mean_b (l - m) m
      rwa [sub_add_cancel] at this
  refine ⟨membership, bound.trans ?_⟩
  set f : Mode → ℝ := fun p => weight ρ L p * ‖a p‖
  set g : Mode → ℝ := fun m => weight ρ L m * ‖b m‖
  set G : Mode × Mode → ℝ := fun x => gamma L x.1 x.2 * (f x.1 * g x.2)
  set e : Mode × Mode ≃ Mode × Mode := (Equiv.refl Mode).prodCongr (Equiv.neg Mode)
  have even : ∀ q, g (-q) = g q := fun q => by simp only [g, weight_neg, norm_neg_of_isReal real_b]
  have reflected : ∀ x, G (e x) = gamma L x.1 (-x.2) * (f x.1 * g x.2) := fun x => by
    simp only [G, e, Equiv.prodCongr_apply, Equiv.coe_refl, Prod.map_fst, Prod.map_snd, id,
      Equiv.neg_apply, even]
  have reflected_summable : Summable (G ∘ e) := e.summable_iff.mpr G_summable
  have product : Summable fun x : Mode × Mode => f x.1 * g x.2 :=
    Summable.mul_of_nonneg finite_a finite_b (term_nonneg ρ L a) (term_nonneg ρ L b)
  have twice : ∑' x, G x + ∑' x, G x ≤ ∑' x : Mode × Mode, f x.1 * g x.2 := by
    calc ∑' x, G x + ∑' x, G x = ∑' x, G x + ∑' x, G (e x) := by rw [e.tsum_eq G]
      _ = ∑' x, (G x + G (e x)) := (G_summable.tsum_add reflected_summable).symm
      _ ≤ ∑' x : Mode × Mode, f x.1 * g x.2 := (G_summable.add reflected_summable).tsum_le_tsum
          (fun x => by
            rw [reflected, ← add_mul]
            exact mul_le_of_le_one_left
              (mul_nonneg (term_nonneg ρ L a _) (term_nonneg ρ L b _))
              (gamma_add_gamma_neg_le L _ _)) product
  have total : ∑' x : Mode × Mode, f x.1 * g x.2 = normRho ρ L a * normRho ρ L b :=
    (Summable.tsum_mul_tsum finite_a finite_b product).symm
  change ∑' x, G x ≤ _
  linarith

/-- For solenoidal `a`, the gradient `i kappa l pressure l` of the pressure closes the Leray
projection: `B a b = convolve a b + i kappa pressure`, given absolute summability of the
convection sums (the first conclusion of `bilinear_estimate`). -/
theorem B_eq_convolve_add_gradient {L : Lengths} {a b : Coeff} (solenoidal_a : Solenoidal L a)
    (summable : ∀ l, Summable fun m => ‖term L a b l m‖) (l : Mode) (i : Fin 3) :
    B L a b l i = convolve L a b l i + Complex.I * pressure L a b l * ((kappa L l i : ℝ) : ℂ) := by
  have dot_term : ∀ m, dot L l (term L a b l m) = Complex.I * pair L a b l m := fun m => by
    have scale : ∀ (c : ℂ) (v : EuclideanSpace ℂ (Fin 3)), dot L l (c • v) = c * dot L l v :=
      fun c v => by
        simp only [dot, PiLp.smul_apply, smul_eq_mul, Finset.mul_sum]
        exact Finset.sum_congr rfl fun j _ => by ring
    rw [term, scale, scale, pair, dot_output_frequency solenoidal_a]
  have dot_convolve : dot L l (convolve L a b l) = Complex.I * ∑' m, pair L a b l m := by
    rw [dot_eq_inner, convolve, ← innerSL_apply_apply,
      (innerSL ℂ (kappaC L l)).map_tsum (summable l).of_norm, ← tsum_mul_left]
    exact tsum_congr fun m => by rw [innerSL_apply_apply, ← dot_eq_inner, dot_term]
  by_cases zero : l = 0
  · subst zero
    have vanish : convolve L a b 0 = 0 := by
      rw [convolve]
      refine (tsum_congr fun m => ?_).trans tsum_zero
      rw [term, dot_output_frequency solenoidal_a]
      simp [dot, kappa_zero]
    simp [B, leray, vanish, pressure_zero]
  rw [B, leray_apply L zero, dot_convolve, pressure]
  ring

/-! ### The bridge difference -/

theorem dot_sub (L : Lengths) (l : Mode) (v w : EuclideanSpace ℂ (Fin 3)) :
    dot L l (v - w) = dot L l v - dot L l w := by
  simp only [dot, PiLp.sub_apply, mul_sub, Finset.sum_sub_distrib]

/-- Bilinearity: `pressure u u - pressure v v = pressure e e + pressure e v + pressure v e`
with `e = u - v`. -/
theorem pressure_sub {ρ : ℝ} {L : Lengths} {u v : Coeff} (radius : 0 ≤ ρ)
    (finite_u : InX ρ L u) (finite_v : InX ρ L v) :
    pressure L u u - pressure L v v = pressure L (u - v) (u - v) + pressure L (u - v) v +
      pressure L v (u - v) := by
  have finite_e := finite_u.sub finite_v
  have s := fun {a b : Coeff} (ha : InX ρ L a) (hb : InX ρ L b) l =>
    ((pressure_estimate radius ha hb).1 l).of_norm
  funext l
  have pointwise : ∀ m, pair L u u l m - pair L v v l m = pair L (u - v) (u - v) l m +
      pair L (u - v) v l m + pair L v (u - v) l m := fun m => by
    simp only [pair, Pi.sub_apply, dot_sub]
    ring
  have split : ∑' m, pair L u u l m - ∑' m, pair L v v l m = ∑' m, pair L (u - v) (u - v) l m +
      ∑' m, pair L (u - v) v l m + ∑' m, pair L v (u - v) l m := by
    rw [← (s finite_u finite_u l).tsum_sub (s finite_v finite_v l),
      ← (s finite_e finite_e l).tsum_add (s finite_e finite_v l),
      ← ((s finite_e finite_e l).add (s finite_e finite_v l)).tsum_add (s finite_v finite_e l)]
    exact tsum_congr pointwise
  simp only [Pi.sub_apply, Pi.add_apply, pressure]
  linear_combination (-1 / ((‖kappa L l‖ ^ 2 : ℝ) : ℂ)) * split

theorem isReal_sub {u v : Coeff} (real_u : IsReal u) (real_v : IsReal v) : IsReal (u - v) :=
  fun l i => by simp only [Pi.sub_apply, PiLp.sub_apply, real_u l i, real_v l i, map_sub]

theorem solenoidal_sub {L : Lengths} {u v : Coeff} (solenoidal_u : Solenoidal L u)
    (solenoidal_v : Solenoidal L v) : Solenoidal L (u - v) := fun l => by
  simp only [Pi.sub_apply, PiLp.sub_apply, mul_sub, Finset.sum_sub_distrib, solenoidal_u l,
    solenoidal_v l, sub_zero]

theorem meanZero_sub {u v : Coeff} (mean_u : MeanZero u) (mean_v : MeanZero v) :
    MeanZero (u - v) := by
  simp only [MeanZero, Pi.sub_apply, show u 0 = 0 from mean_u, show v 0 = 0 from mean_v,
    sub_zero]

/-- The bridge premise from a bilinear constant `C` for the pairs `(e, e)`, `(e, v)`, `(v, e)`,
`e = u - v`: `‖pressure u u - pressure v v‖_ρ <= 2 C ‖v‖_ρ ‖e‖_ρ + C ‖e‖_ρ^2`. -/
theorem pressure_sub_le_of {ρ : ℝ} {L : Lengths} {u v : Coeff} (radius : 0 ≤ ρ)
    (finite_u : InX ρ L u) (finite_v : InX ρ L v) (C : ℝ)
    (ee : normS ρ L (pressure L (u - v) (u - v)) ≤ C * normRho ρ L (u - v) * normRho ρ L (u - v))
    (ev : normS ρ L (pressure L (u - v) v) ≤ C * normRho ρ L (u - v) * normRho ρ L v)
    (ve : normS ρ L (pressure L v (u - v)) ≤ C * normRho ρ L v * normRho ρ L (u - v)) :
    normS ρ L (pressure L u u - pressure L v v) ≤
      2 * C * normRho ρ L v * normRho ρ L (u - v) + C * normRho ρ L (u - v) ^ 2 := by
  have finite_e := finite_u.sub finite_v
  have member := fun {a b : Coeff} (ha : InX ρ L a) (hb : InX ρ L b) =>
    (pressure_estimate radius ha hb).2.1
  rw [pressure_sub radius finite_u finite_v]
  refine (normS_add_le ((member finite_e finite_e).add (member finite_e finite_v))
    (member finite_v finite_e)).trans ?_
  have first := normS_add_le (member finite_e finite_e) (member finite_e finite_v)
  nlinarith

/-- Complex class bridge: `(P, q) = (2, 1)`. -/
theorem pressure_sub_le {ρ : ℝ} {L : Lengths} {u v : Coeff} (radius : 0 ≤ ρ)
    (finite_u : InX ρ L u) (finite_v : InX ρ L v) :
    normS ρ L (pressure L u u - pressure L v v) ≤
      2 * normRho ρ L v * normRho ρ L (u - v) + 1 * normRho ρ L (u - v) ^ 2 := by
  have finite_e := finite_u.sub finite_v
  have bound := pressure_sub_le_of radius finite_u finite_v 1
    (by rw [one_mul]; exact (pressure_estimate radius finite_e finite_e).2.2)
    (by rw [one_mul]; exact (pressure_estimate radius finite_e finite_v).2.2)
    (by rw [one_mul]; exact (pressure_estimate radius finite_v finite_e).2.2)
  linarith

/-- Real class bridge, the premise of `BridgeMultipliers::real_unweighted` at `ρ = 0`:
`(P, q) = (1, 1/2)` for real, solenoidal, mean-zero `u`, `v`. -/
theorem pressure_sub_le_real {ρ : ℝ} {L : Lengths} {u v : Coeff} (radius : 0 ≤ ρ)
    (finite_u : InX ρ L u) (finite_v : InX ρ L v) (real_u : IsReal u) (real_v : IsReal v)
    (solenoidal_u : Solenoidal L u) (solenoidal_v : Solenoidal L v) (mean_u : MeanZero u)
    (mean_v : MeanZero v) :
    normS ρ L (pressure L u u - pressure L v v) ≤
      1 * normRho ρ L v * normRho ρ L (u - v) + 1 / 2 * normRho ρ L (u - v) ^ 2 := by
  have finite_e := finite_u.sub finite_v
  have real_e := isReal_sub real_u real_v
  have solenoidal_e := solenoidal_sub solenoidal_u solenoidal_v
  have mean_e := meanZero_sub mean_u mean_v
  have bound := pressure_sub_le_of radius finite_u finite_v (1 / 2)
    (pressure_estimate_real radius finite_e finite_e real_e solenoidal_e solenoidal_e
      mean_e mean_e).2
    (pressure_estimate_real radius finite_e finite_v real_v solenoidal_e solenoidal_v
      mean_e mean_v).2
    (pressure_estimate_real radius finite_v finite_e real_e solenoidal_v solenoidal_e
      mean_v mean_e).2
  linarith

/-! ### The diagonal pressure

The diagonal estimate gives `gamma p q <= (1 - cos θ(p, q)) / 2` for every pair. The cosine sum is
`∑ m p m q cos θ(p, q) = |∑ m p e p|^2 >= 0`, so `A_ρ(pressure h h) <= (1/2) A_ρ(h)^2` with no
reality. -/

/-- `cos θ(p, q) = (kappa p · kappa q) / (|kappa p| |kappa q|)`, zero when degenerate. -/
noncomputable def cosine (L : Lengths) (p q : Mode) : ℝ :=
  inner ℝ (kappa L p) (kappa L q) / (‖kappa L p‖ * ‖kappa L q‖)

/-- The diagonal kernel bound `gamma p q <= (1 - cos θ(p, q)) / 2` follows from
`|kappa (p + q)|^2 = r^2 + s^2 + 2 r s t >= 2 r s (1 + t)`. -/
theorem gamma_le_half_one_sub_cos (L : Lengths) (p q : Mode) :
    gamma L p q ≤ (1 - cosine L p q) / 2 := by
  have upper : cosine L p q ≤ 1 :=
    (le_abs_self _).trans (abs_real_inner_div_norm_mul_norm_le_one (kappa L p) (kappa L q))
  obtain ⟨cross_sq, sum_sq, -, -, -⟩ := cross_data L p q
  unfold gamma
  rw [cross_sq, sum_sq]
  unfold cosine at upper ⊢
  set r := ‖kappa L p‖
  set s := ‖kappa L q‖
  set d := inner ℝ (kappa L p) (kappa L q)
  have hr : 0 ≤ r := norm_nonneg _
  have hs : 0 ≤ s := norm_nonneg _
  have nonneg : 0 ≤ r ^ 2 * s ^ 2 - d ^ 2 := by rw [← cross_sq]; positivity
  rcases nonneg.eq_or_lt with zero | positive
  · rw [← zero, zero_div]
    linarith
  have pr : 0 < r := by
    rcases hr.eq_or_lt with h | h
    · rw [← h] at positive; nlinarith
    · exact h
  have ps : 0 < s := by
    rcases hs.eq_or_lt with h | h
    · rw [← h] at positive; nlinarith
    · exact h
  have rs : 0 < r * s := mul_pos pr ps
  have below : |d| < r * s := abs_lt_of_sq_lt_sq (by nlinarith) rs.le
  have plus : 0 < r ^ 2 + 2 * d + s ^ 2 := by
    nlinarith [neg_abs_le d, sq_nonneg (r - s)]
  have gap : 0 < r * s - d := by linarith [le_abs_self d]
  rw [one_sub_div rs.ne', div_div, div_le_div_iff₀ (by positivity) (by positivity)]
  have key : (r * s - d) * (r * s * (r ^ 2 + 2 * d + s ^ 2)) -
      (r ^ 2 * s ^ 2 - d ^ 2) * (r * s * 2) = r * s * (r * s - d) * (r - s) ^ 2 := by ring
  nlinarith [show 0 ≤ r * s * (r * s - d) * (r - s) ^ 2 by positivity]

/-- Complex diagonal: for solenoidal mean-zero `h`, `‖pressure h h‖_ρ <= (1/2) ‖h‖_ρ^2`.
No reality. -/
theorem pressure_diag_le {ρ : ℝ} {L : Lengths} {h : Coeff} (radius : 0 ≤ ρ)
    (finite : InX ρ L h) (solenoidal : Solenoidal L h) (mean : MeanZero h) :
    InS ρ L (pressure L h h) ∧ normS ρ L (pressure L h h) ≤ 1 / 2 * normRho ρ L h ^ 2 := by
  obtain ⟨-, membership, G_summable, bound⟩ := pressure_kernel radius finite finite
    (fun x => gamma L x.1 x.2) (fun x => gamma_nonneg L _ _) (fun x => gamma_le_one L _ _)
    fun l m => by
      have := pair_kernel_gamma solenoidal solenoidal mean mean (l - m) m
      rwa [sub_add_cancel] at this
  refine ⟨membership, bound.trans ?_⟩
  set f : Mode → ℝ := fun p => weight ρ L p * ‖h p‖ with f_def
  set P : Mode × Mode → ℝ := fun x => f x.1 * f x.2 with P_def
  have P_nonneg : ∀ x, 0 ≤ P x := fun x => mul_nonneg (term_nonneg ρ L h _) (term_nonneg ρ L h _)
  have P_summable : Summable P :=
    Summable.mul_of_nonneg finite finite (term_nonneg ρ L h) (term_nonneg ρ L h)
  have total : ∑' x, P x = normRho ρ L h ^ 2 := by
    rw [sq]
    exact (Summable.tsum_mul_tsum finite finite P_summable).symm
  set v : Mode → EuclideanSpace ℝ (Fin 3) := fun p => (f p / ‖kappa L p‖) • kappa L p
    with v_def
  have v_norm : ∀ p, ‖v p‖ ≤ f p := fun p => by
    simp only [v_def, norm_smul, Real.norm_eq_abs, abs_div, abs_norm]
    rcases (norm_nonneg (kappa L p)).eq_or_lt with zero | positive
    · rw [← zero, mul_zero]
      exact term_nonneg ρ L h p
    · rw [div_mul_cancel₀ _ positive.ne', abs_of_nonneg (term_nonneg ρ L h p)]
  have v_summable : Summable v := Summable.of_norm_bounded finite v_norm
  set Q : Mode × Mode → ℝ := fun x => inner ℝ (v x.1) (v x.2) with Q_def
  have Q_eq : ∀ x, Q x = cosine L x.1 x.2 * P x := fun x => by
    simp only [Q_def, v_def, P_def, cosine, real_inner_smul_left, real_inner_smul_right]
    ring
  have Q_summable : Summable Q := Summable.of_norm_bounded P_summable fun x => by
    rw [Real.norm_eq_abs]
    exact (abs_real_inner_le_norm _ _).trans
      (mul_le_mul (v_norm _) (v_norm _) (norm_nonneg _) (term_nonneg ρ L h _))
  have gram : 0 ≤ ∑' x, Q x := by
    set S := ∑' p, v p
    have fiber : ∀ p, ∑' q, Q (p, q) = inner ℝ (v p) S := fun p => by
      simp only [Q_def, S, ← innerSL_apply_apply, (innerSL ℝ (v p)).map_tsum v_summable]
    have outer : ∑' p, inner ℝ (v p) S = inner ℝ S S := by
      have sum := ((innerSL ℝ S).hasSum v_summable.hasSum).tsum_eq
      simp only [innerSL_apply_apply] at sum
      simp only [real_inner_comm S]
      exact sum
    rw [Q_summable.tsum_prod, tsum_congr fiber, outer]
    exact real_inner_self_nonneg
  set D : Mode × Mode → ℝ := fun x => (1 - cosine L x.1 x.2) / 2 * P x with D_def
  have D_eq : ∀ x, D x = 1 / 2 * P x - 1 / 2 * Q x := fun x => by
    rw [D_def, Q_eq]
    ring
  have D_summable : Summable D := by
    rw [show D = fun x => 1 / 2 * P x - 1 / 2 * Q x from funext D_eq]
    exact (P_summable.mul_left _).sub (Q_summable.mul_left _)
  calc ∑' x : Mode × Mode, gamma L x.1 x.2 * (weight ρ L x.1 * ‖h x.1‖ *
        (weight ρ L x.2 * ‖h x.2‖)) ≤ ∑' x, D x :=
        G_summable.tsum_le_tsum (fun x =>
          mul_le_mul_of_nonneg_right (gamma_le_half_one_sub_cos L _ _) (P_nonneg x)) D_summable
    _ = 1 / 2 * ∑' x, P x - 1 / 2 * ∑' x, Q x := by
        rw [tsum_congr D_eq, (P_summable.mul_left _).tsum_sub (Q_summable.mul_left _),
          tsum_mul_left, tsum_mul_left]
    _ ≤ 1 / 2 * normRho ρ L h ^ 2 := by rw [total]; linarith

/-- Complex class bridge with the diagonal: `(P, q) = (2, 1/2)` for solenoidal mean-zero `u`,
`v`. -/
theorem pressure_sub_le_half {ρ : ℝ} {L : Lengths} {u v : Coeff} (radius : 0 ≤ ρ)
    (finite_u : InX ρ L u) (finite_v : InX ρ L v) (solenoidal_u : Solenoidal L u)
    (solenoidal_v : Solenoidal L v) (mean_u : MeanZero u) (mean_v : MeanZero v) :
    normS ρ L (pressure L u u - pressure L v v) ≤
      2 * normRho ρ L v * normRho ρ L (u - v) + 1 / 2 * normRho ρ L (u - v) ^ 2 := by
  have finite_e := finite_u.sub finite_v
  have ee := pressure_diag_le radius finite_e (solenoidal_sub solenoidal_u solenoidal_v)
    (meanZero_sub mean_u mean_v)
  have ev := pressure_estimate radius finite_e finite_v
  have ve := pressure_estimate radius finite_v finite_e
  rw [pressure_sub radius finite_u finite_v]
  refine (normS_add_le (ee.1.add ev.2.1) ve.2.1).trans ?_
  have first := normS_add_le ee.1 ev.2.1
  nlinarith [ee.2, ev.2.2, ve.2.2]

end Navier.Stokes3Analytic.Pressure

/-- info: 'Navier.Stokes3Analytic.Pressure.norm_cross_sq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Stokes3Analytic.Pressure.norm_cross_sq

/-- info: 'Navier.Stokes3Analytic.Pressure.kappa_eq_zero_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Stokes3Analytic.Pressure.kappa_eq_zero_iff

/-- info: 'Navier.Stokes3Analytic.Pressure.norm_dot_mul_le' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Stokes3Analytic.Pressure.norm_dot_mul_le

/-- info: 'Navier.Stokes3Analytic.Pressure.pair_kernel' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Stokes3Analytic.Pressure.pair_kernel

/-- info: 'Navier.Stokes3Analytic.Pressure.pair_kernel_gamma' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Stokes3Analytic.Pressure.pair_kernel_gamma

/-- info: 'Navier.Stokes3Analytic.Pressure.gamma_le_one' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Stokes3Analytic.Pressure.gamma_le_one

/-- info: 'Navier.Stokes3Analytic.Pressure.sign_pair_algebra' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Stokes3Analytic.Pressure.sign_pair_algebra

/-- info: 'Navier.Stokes3Analytic.Pressure.sign_pair_formula' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Stokes3Analytic.Pressure.sign_pair_formula

/-- info: 'Navier.Stokes3Analytic.Pressure.gamma_add_gamma_neg_le' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Stokes3Analytic.Pressure.gamma_add_gamma_neg_le

/-- info: 'Navier.Stokes3Analytic.Pressure.normS_add_le' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Stokes3Analytic.Pressure.normS_add_le

/-- info: 'Navier.Stokes3Analytic.Pressure.pressure_zero' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Stokes3Analytic.Pressure.pressure_zero

/-- info: 'Navier.Stokes3Analytic.Pressure.pressure_kernel' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Stokes3Analytic.Pressure.pressure_kernel

/-- info: 'Navier.Stokes3Analytic.Pressure.pressure_estimate' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Stokes3Analytic.Pressure.pressure_estimate

/-- info: 'Navier.Stokes3Analytic.Pressure.pressure_estimate_real' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Stokes3Analytic.Pressure.pressure_estimate_real

/-- info: 'Navier.Stokes3Analytic.Pressure.B_eq_convolve_add_gradient' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Stokes3Analytic.Pressure.B_eq_convolve_add_gradient

/-- info: 'Navier.Stokes3Analytic.Pressure.pressure_sub' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Stokes3Analytic.Pressure.pressure_sub

/-- info: 'Navier.Stokes3Analytic.Pressure.pressure_sub_le_of' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Stokes3Analytic.Pressure.pressure_sub_le_of

/-- info: 'Navier.Stokes3Analytic.Pressure.pressure_sub_le' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Stokes3Analytic.Pressure.pressure_sub_le

/-- info: 'Navier.Stokes3Analytic.Pressure.pressure_sub_le_real' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Stokes3Analytic.Pressure.pressure_sub_le_real

/-- info: 'Navier.Stokes3Analytic.Pressure.gamma_le_half_one_sub_cos' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Stokes3Analytic.Pressure.gamma_le_half_one_sub_cos

/-- info: 'Navier.Stokes3Analytic.Pressure.pressure_diag_le' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Stokes3Analytic.Pressure.pressure_diag_le

/-- info: 'Navier.Stokes3Analytic.Pressure.pressure_sub_le_half' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Stokes3Analytic.Pressure.pressure_sub_le_half
