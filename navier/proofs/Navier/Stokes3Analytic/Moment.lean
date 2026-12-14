import Navier.Stokes3Analytic.Lattice
import Navier.Stokes3Analytic.Dissipation
import Navier.Stokes3Analytic.Physical

/-! The negative weighted moment and the moment interpolation inequalities.

`W(z) = ∑ w_l |z l| / |κ l|` sits one derivative below the weighted norm `A = ‖z‖_ρ`, as `H`
sits one above and `Q` two above. Under zero mean the three consecutive moments are
log-convex: `A^2 ≤ W H` and `A H ≤ W Q`. Both are proved in `ℝ≥0∞` with no summability by
symmetrising the double sum over pairs of modes, so no Hölder inequality enters: the pairwise
inequalities are `q_m / q_l + q_l / q_m ≥ 2` and `q_m^2 / q_l + q_l^2 / q_m ≥ q_m + q_l`. On a
lattice with gap `k0` every moment controls the one below it with factor `k0`. For solenoidal
`a` the derivative of `B(a, b)` sits on the output frequency, so `W(B(a, b)) ≤ ‖a‖_ρ ‖b‖_ρ`
with constant one. -/

namespace Navier.Stokes3Analytic.Moment

open Bilinear Mild Local Regularity Dissipation Lattice
open scoped ENNReal

/-! ### The negative moment -/

/-- Negative weighted moment `∑ w_l |z l| / |κ l|`. The mean mode contributes nothing, since
`κ 0 = 0` and division by zero is zero. Meaningful under `InW`. -/
noncomputable def W (ρ : ℝ) (L : Lengths) (z : Coeff) : ℝ :=
  ∑' l, weight ρ L l * ‖z l‖ / ‖kappa L l‖

/-- Finite negative weighted moment. -/
def InW (ρ : ℝ) (L : Lengths) (z : Coeff) : Prop :=
  Summable fun l => weight ρ L l * ‖z l‖ / ‖kappa L l‖

/-- Negative weighted moment in `ℝ≥0∞`. -/
noncomputable def massW (ρ : ℝ) (L : Lengths) (z : Coeff) : ℝ≥0∞ :=
  ∑' l, ENNReal.ofReal (weight ρ L l * ‖z l‖ / ‖kappa L l‖)

theorem W_term_nonneg (ρ : ℝ) (L : Lengths) (z : Coeff) (l : Mode) :
    0 ≤ weight ρ L l * ‖z l‖ / ‖kappa L l‖ :=
  div_nonneg (term_nonneg ρ L z l) (norm_nonneg _)

theorem W_nonneg (ρ : ℝ) (L : Lengths) (z : Coeff) : 0 ≤ W ρ L z :=
  tsum_nonneg (W_term_nonneg ρ L z)

theorem massW_eq {ρ : ℝ} {L : Lengths} {z : Coeff} (finite : InW ρ L z) :
    massW ρ L z = ENNReal.ofReal (W ρ L z) :=
  (ENNReal.ofReal_tsum_of_nonneg (W_term_nonneg ρ L z) finite).symm

theorem norm_kappa_pos (L : Lengths) {l : Mode} (nonzero : l ≠ 0) : 0 < ‖kappa L l‖ :=
  norm_pos_iff.mpr fun zero => nonzero ((Pressure.kappa_eq_zero_iff L l).mp zero)

/-! ### Gap comparisons -/

/-- Every field is supported on the full mode lattice. -/
theorem supported_top {E : Type*} [Zero E] (z : Mode → E) : Supported ⊤ z :=
  fun l hl => absurd (AddSubgroup.mem_top l) hl

/-- On the full torus the gap is `2π` over the longest side. -/
theorem gap_full (L : Lengths) {l : Mode} (nonzero : l ≠ 0) :
    2 * Real.pi / (max (L.L 0) (max (L.L 1) (L.L 2))) ≤ ‖kappa L l‖ := by
  obtain ⟨i, hi⟩ : ∃ i, l i ≠ 0 := Function.ne_iff.mp nonzero
  have side : L.L i ≤ max (L.L 0) (max (L.L 1) (L.L 2)) := by
    fin_cases i <;> simp
  have one : (1 : ℝ) ≤ |(l i : ℝ)| := by
    rw [← Int.cast_abs]
    exact_mod_cast Int.one_le_abs hi
  have pi_pos : 0 < 2 * Real.pi := by positivity
  calc 2 * Real.pi / (max (L.L 0) (max (L.L 1) (L.L 2)))
      ≤ 2 * Real.pi / L.L i := div_le_div_of_nonneg_left pi_pos.le (L.positive i) side
    _ ≤ 2 * Real.pi * |(l i : ℝ)| / L.L i :=
        div_le_div_of_nonneg_right (le_mul_of_one_le_right pi_pos.le one) (L.positive i).le
    _ = |kappa L l i| := by
        rw [kappa_apply, abs_div, abs_mul, abs_of_pos pi_pos, abs_of_pos (L.positive i)]
    _ ≤ ‖kappa L l‖ := Physical.norm_kappa_apply_le L l i

variable {Λ : AddSubgroup Mode}

/-- A supported mean-zero field vanishes at every mode below the gap. -/
theorem gap_of_ne {k0 : ℝ} {L : Lengths} {z : Coeff} (support : Supported Λ z)
    (mean : MeanZero z) (gap : ∀ l ∈ Λ, l ≠ 0 → k0 ≤ ‖kappa L l‖) {l : Mode} (ne : z l ≠ 0) :
    k0 ≤ ‖kappa L l‖ := by
  refine gap l (by_contra fun h => ne (support l h)) ?_
  rintro rfl
  exact ne mean

theorem W_term_le {ρ k0 : ℝ} {L : Lengths} {z : Coeff} (support : Supported Λ z)
    (mean : MeanZero z) (gap : ∀ l ∈ Λ, l ≠ 0 → k0 ≤ ‖kappa L l‖) (positive : 0 < k0)
    (l : Mode) : weight ρ L l * ‖z l‖ / ‖kappa L l‖ ≤ weight ρ L l * ‖z l‖ / k0 := by
  by_cases zero : z l = 0
  · simp [zero]
  exact div_le_div_of_nonneg_left (term_nonneg ρ L z l) positive
    (gap_of_ne support mean gap zero)

theorem inW_of_inX {ρ k0 : ℝ} {L : Lengths} {z : Coeff} (support : Supported Λ z)
    (mean : MeanZero z) (gap : ∀ l ∈ Λ, l ≠ 0 → k0 ≤ ‖kappa L l‖) (positive : 0 < k0)
    (finite : InX ρ L z) : InW ρ L z :=
  (finite.div_const k0).of_nonneg_of_le (W_term_nonneg ρ L z)
    (W_term_le support mean gap positive)

theorem W_le_normRho_div {ρ k0 : ℝ} {L : Lengths} {z : Coeff} (support : Supported Λ z)
    (mean : MeanZero z) (gap : ∀ l ∈ Λ, l ≠ 0 → k0 ≤ ‖kappa L l‖) (positive : 0 < k0)
    (finite : InX ρ L z) : W ρ L z ≤ normRho ρ L z / k0 := by
  rw [normRho, ← tsum_div_const]
  exact Summable.tsum_le_tsum (W_term_le support mean gap positive)
    (inW_of_inX support mean gap positive finite) (finite.div_const k0)

theorem massW_le {ρ k0 : ℝ} {L : Lengths} {z : Coeff} (support : Supported Λ z)
    (mean : MeanZero z) (gap : ∀ l ∈ Λ, l ≠ 0 → k0 ≤ ‖kappa L l‖) (positive : 0 < k0) :
    ENNReal.ofReal k0 * massW ρ L z ≤ mass ρ L z := by
  rw [massW, ← ENNReal.tsum_mul_left]
  refine ENNReal.tsum_le_tsum fun l => ?_
  rw [← ENNReal.ofReal_mul positive.le]
  refine ENNReal.ofReal_le_ofReal ?_
  calc k0 * (weight ρ L l * ‖z l‖ / ‖kappa L l‖) ≤ k0 * (weight ρ L l * ‖z l‖ / k0) :=
        mul_le_mul_of_nonneg_left (W_term_le support mean gap positive l) positive.le
    _ = weight ρ L l * ‖z l‖ := by field_simp

theorem gap_W_term_le {ρ k0 : ℝ} {L : Lengths} {z : Coeff} (support : Supported Λ z)
    (mean : MeanZero z) (gap : ∀ l ∈ Λ, l ≠ 0 → k0 ≤ ‖kappa L l‖) (positive : 0 < k0)
    (l : Mode) :
    k0 ^ 2 * (weight ρ L l * ‖z l‖ / ‖kappa L l‖) ≤ weight ρ L l * ‖kappa L l‖ * ‖z l‖ := by
  by_cases zero : z l = 0
  · simp [zero]
  have lower := gap_of_ne support mean gap zero
  have q_pos : 0 < ‖kappa L l‖ := positive.trans_le lower
  calc k0 ^ 2 * (weight ρ L l * ‖z l‖ / ‖kappa L l‖)
      ≤ ‖kappa L l‖ ^ 2 * (weight ρ L l * ‖z l‖ / ‖kappa L l‖) :=
        mul_le_mul_of_nonneg_right (pow_le_pow_left₀ positive.le lower 2)
          (W_term_nonneg ρ L z l)
    _ = weight ρ L l * ‖kappa L l‖ * ‖z l‖ := by field_simp

theorem gap_term_le {ρ k0 : ℝ} {L : Lengths} {z : Coeff} (support : Supported Λ z)
    (mean : MeanZero z) (gap : ∀ l ∈ Λ, l ≠ 0 → k0 ≤ ‖kappa L l‖) (positive : 0 < k0)
    (l : Mode) :
    k0 ^ 2 * (weight ρ L l * ‖z l‖) ≤ weight ρ L l * ‖kappa L l‖ ^ 2 * ‖z l‖ := by
  by_cases zero : z l = 0
  · simp [zero]
  have lower := gap_of_ne support mean gap zero
  calc k0 ^ 2 * (weight ρ L l * ‖z l‖) ≤ ‖kappa L l‖ ^ 2 * (weight ρ L l * ‖z l‖) :=
        mul_le_mul_of_nonneg_right (pow_le_pow_left₀ positive.le lower 2) (term_nonneg ρ L z l)
    _ = weight ρ L l * ‖kappa L l‖ ^ 2 * ‖z l‖ := by ring

theorem gap_massW_le_moment {ρ k0 : ℝ} {L : Lengths} {z : Coeff} (support : Supported Λ z)
    (mean : MeanZero z) (gap : ∀ l ∈ Λ, l ≠ 0 → k0 ≤ ‖kappa L l‖) (positive : 0 < k0) :
    ENNReal.ofReal (k0 ^ 2) * massW ρ L z ≤ moment ρ L z := by
  rw [massW, ← ENNReal.tsum_mul_left]
  refine ENNReal.tsum_le_tsum fun l => ?_
  rw [← ENNReal.ofReal_mul (sq_nonneg k0)]
  exact ENNReal.ofReal_le_ofReal (gap_W_term_le support mean gap positive l)

theorem gap_mass_le_dissipation {ρ k0 : ℝ} {L : Lengths} {z : Coeff} (support : Supported Λ z)
    (mean : MeanZero z) (gap : ∀ l ∈ Λ, l ≠ 0 → k0 ≤ ‖kappa L l‖) (positive : 0 < k0) :
    ENNReal.ofReal (k0 ^ 2) * mass ρ L z ≤ dissipation ρ L z := by
  rw [mass, ← ENNReal.tsum_mul_left]
  refine ENNReal.tsum_le_tsum fun l => ?_
  rw [← ENNReal.ofReal_mul (sq_nonneg k0)]
  exact ENNReal.ofReal_le_ofReal (gap_term_le support mean gap positive l)

theorem gap_W_le_H {ρ k0 : ℝ} {L : Lengths} {z : Coeff} (support : Supported Λ z)
    (mean : MeanZero z) (gap : ∀ l ∈ Λ, l ≠ 0 → k0 ≤ ‖kappa L l‖) (positive : 0 < k0)
    (finite : InH ρ L z) : k0 ^ 2 * W ρ L z ≤ H ρ L z := by
  rw [W, ← tsum_mul_left]
  exact Summable.tsum_le_tsum (gap_W_term_le support mean gap positive)
    (finite.of_nonneg_of_le (fun l => mul_nonneg (sq_nonneg k0) (W_term_nonneg ρ L z l))
      (gap_W_term_le support mean gap positive)) finite

theorem gap_normRho_le_Q {ρ k0 : ℝ} {L : Lengths} {z : Coeff} (support : Supported Λ z)
    (mean : MeanZero z) (gap : ∀ l ∈ Λ, l ≠ 0 → k0 ≤ ‖kappa L l‖) (positive : 0 < k0)
    (finite : InQ ρ L z) : k0 ^ 2 * normRho ρ L z ≤ Q ρ L z := by
  rw [normRho, ← tsum_mul_left]
  exact Summable.tsum_le_tsum (gap_term_le support mean gap positive)
    (finite.of_nonneg_of_le (fun l => mul_nonneg (sq_nonneg k0) (term_nonneg ρ L z l))
      (gap_term_le support mean gap positive)) finite

/-! ### Lipschitz bounds -/

theorem W_term_sub_le (ρ : ℝ) (L : Lengths) (u v : Coeff) (l : Mode) :
    weight ρ L l * ‖u l‖ / ‖kappa L l‖ ≤
      weight ρ L l * ‖v l‖ / ‖kappa L l‖ + weight ρ L l * ‖(u - v) l‖ / ‖kappa L l‖ := by
  rw [← add_div, ← mul_add]
  refine div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left ?_ (weight_pos ρ L l).le)
    (norm_nonneg _)
  have := norm_sub_norm_le (u l) (v l)
  rw [Pi.sub_apply]
  linarith

theorem InW.sub {ρ : ℝ} {L : Lengths} {u v : Coeff} (hu : InW ρ L u) (hv : InW ρ L v) :
    InW ρ L (u - v) :=
  (hu.add hv).of_nonneg_of_le (W_term_nonneg ρ L _) fun l => by
    rw [← add_div, ← mul_add]
    exact div_le_div_of_nonneg_right
      (mul_le_mul_of_nonneg_left (norm_sub_le _ _) (weight_pos ρ L l).le) (norm_nonneg _)

theorem W_le_add {ρ : ℝ} {L : Lengths} {u v : Coeff} (hu : InW ρ L u) (hv : InW ρ L v) :
    W ρ L u ≤ W ρ L v + W ρ L (u - v) := by
  rw [W, W, W, ← Summable.tsum_add hv (hu.sub hv)]
  exact Summable.tsum_le_tsum (W_term_sub_le ρ L u v) hu (hv.add (hu.sub hv))

theorem W_sub_comm (ρ : ℝ) (L : Lengths) (u v : Coeff) : W ρ L (u - v) = W ρ L (v - u) := by
  simp only [W, Pi.sub_apply, norm_sub_rev (u _)]

theorem abs_W_sub_le {ρ : ℝ} {L : Lengths} {u v : Coeff} (hu : InW ρ L u) (hv : InW ρ L v) :
    |W ρ L u - W ρ L v| ≤ W ρ L (u - v) := by
  have first := W_le_add hu hv
  have second := W_le_add hv hu
  rw [← W_sub_comm] at second
  exact abs_sub_le_iff.mpr ⟨by linarith, by linarith⟩

theorem W_sub_le {ρ k0 : ℝ} {L : Lengths} {u v : Coeff} (su : Supported Λ u)
    (sv : Supported Λ v) (mu : MeanZero u) (mv : MeanZero v)
    (gap : ∀ l ∈ Λ, l ≠ 0 → k0 ≤ ‖kappa L l‖) (positive : 0 < k0) (fu : InX ρ L u)
    (fv : InX ρ L v) : W ρ L (u - v) ≤ normRho ρ L (u - v) / k0 := by
  have mean : MeanZero (u - v) := by
    show u 0 - v 0 = 0
    rw [mu, mv, sub_zero]
  exact W_le_normRho_div (su.sub sv) mean gap positive (fu.sub fv)

/-! ### Moment interpolation -/

/-- A product of two `ℝ≥0∞` sums is the double sum over pairs. -/
theorem tsum_mul_tsum (f g : Mode → ℝ≥0∞) :
    (∑' l, f l) * (∑' m, g m) = ∑' l, ∑' m, f l * g m := by
  rw [← ENNReal.tsum_mul_right]
  exact tsum_congr fun l => ENNReal.tsum_mul_left.symm

/-- Symmetrisation: a pairwise inequality between symmetrised products gives the inequality
between products of sums. -/
theorem tsum_mul_le_of_pair {f g F G : Mode → ℝ≥0∞}
    (pair : ∀ l m, f l * g m + f m * g l ≤ F l * G m + F m * G l) :
    (∑' l, f l) * (∑' m, g m) ≤ (∑' l, F l) * (∑' m, G m) := by
  have double : ∀ f g : Mode → ℝ≥0∞, 2 * ((∑' l, f l) * (∑' m, g m)) =
      ∑' l, ∑' m, (f l * g m + f m * g l) := fun f g => by
    rw [two_mul]
    conv_lhs => arg 2; rw [tsum_mul_tsum, ENNReal.tsum_comm]
    rw [tsum_mul_tsum, ← ENNReal.tsum_add]
    exact tsum_congr fun l => (ENNReal.tsum_add).symm
  refine (ENNReal.mul_le_mul_iff_right two_ne_zero ENNReal.ofNat_ne_top).mp ?_
  rw [double, double]
  exact ENNReal.tsum_le_tsum fun l => ENNReal.tsum_le_tsum fun m => pair l m

theorem am_gm {a b p q : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (hp : 0 < p) (hq : 0 < q) :
    a * b + b * a ≤ a / p * (b * q) + b / q * (a * p) := by
  have key : a / p * (b * q) + b / q * (a * p) - (a * b + b * a) =
      a * b * (q - p) ^ 2 / (p * q) := by
    field_simp
    ring
  have : 0 ≤ a * b * (q - p) ^ 2 / (p * q) := by positivity
  linarith

theorem cubic_pair {a b p q : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (hp : 0 < p) (hq : 0 < q) :
    a * (b * q) + b * (a * p) ≤ a / p * (b * q ^ 2) + b / q * (a * p ^ 2) := by
  have key : a / p * (b * q ^ 2) + b / q * (a * p ^ 2) - (a * (b * q) + b * (a * p)) =
      a * b * (p + q) * (q - p) ^ 2 / (p * q) := by
    field_simp
    ring
  have : 0 ≤ a * b * (p + q) * (q - p) ^ 2 / (p * q) := by positivity
  linarith

/-- Log-convexity at the norm: `A^2 ≤ W H` in `ℝ≥0∞`, for mean-zero `z`. -/
theorem mass_sq_le {ρ : ℝ} {L : Lengths} {z : Coeff} (mean : MeanZero z) :
    mass ρ L z ^ 2 ≤ massW ρ L z * moment ρ L z := by
  rw [sq, mass, massW, moment]
  refine tsum_mul_le_of_pair fun l m => ?_
  by_cases hl : l = 0
  · subst hl
    simp [show z 0 = 0 from mean]
  by_cases hm : m = 0
  · subst hm
    simp [show z 0 = 0 from mean]
  have a_l := term_nonneg ρ L z l
  have a_m := term_nonneg ρ L z m
  have q_l := norm_kappa_pos L hl
  have q_m := norm_kappa_pos L hm
  rw [← ENNReal.ofReal_mul a_l, ← ENNReal.ofReal_mul a_m,
    ← ENNReal.ofReal_add (mul_nonneg a_l a_m) (mul_nonneg a_m a_l),
    ← ENNReal.ofReal_mul (W_term_nonneg ρ L z l), ← ENNReal.ofReal_mul (W_term_nonneg ρ L z m),
    ← ENNReal.ofReal_add (mul_nonneg (W_term_nonneg ρ L z l) (moment_term_nonneg ρ L z m))
      (mul_nonneg (W_term_nonneg ρ L z m) (moment_term_nonneg ρ L z l))]
  refine ENNReal.ofReal_le_ofReal ?_
  have := am_gm a_l a_m q_l q_m
  calc _ ≤ _ := this
    _ = _ := by ring

/-- Log-convexity at `H`: `A H ≤ W Q` in `ℝ≥0∞`, for mean-zero `z`. -/
theorem mass_mul_moment_le {ρ : ℝ} {L : Lengths} {z : Coeff} (mean : MeanZero z) :
    mass ρ L z * moment ρ L z ≤ massW ρ L z * dissipation ρ L z := by
  rw [mass, massW, moment, dissipation]
  refine tsum_mul_le_of_pair fun l m => ?_
  by_cases hl : l = 0
  · subst hl
    simp [show z 0 = 0 from mean]
  by_cases hm : m = 0
  · subst hm
    simp [show z 0 = 0 from mean]
  have a_l := term_nonneg ρ L z l
  have a_m := term_nonneg ρ L z m
  have q_l := norm_kappa_pos L hl
  have q_m := norm_kappa_pos L hm
  rw [← ENNReal.ofReal_mul a_l, ← ENNReal.ofReal_mul a_m,
    ← ENNReal.ofReal_add (mul_nonneg a_l (moment_term_nonneg ρ L z m))
      (mul_nonneg a_m (moment_term_nonneg ρ L z l)),
    ← ENNReal.ofReal_mul (W_term_nonneg ρ L z l), ← ENNReal.ofReal_mul (W_term_nonneg ρ L z m),
    ← ENNReal.ofReal_add
      (mul_nonneg (W_term_nonneg ρ L z l) (dissipation_term_nonneg ρ L z m))
      (mul_nonneg (W_term_nonneg ρ L z m) (dissipation_term_nonneg ρ L z l))]
  refine ENNReal.ofReal_le_ofReal ?_
  have := cubic_pair a_l a_m q_l q_m
  calc _ = _ := by ring
    _ ≤ _ := this
    _ = _ := by ring

theorem normRho_sq_le {ρ : ℝ} {L : Lengths} {z : Coeff} (mean : MeanZero z) (fx : InX ρ L z)
    (fw : InW ρ L z) (fh : InH ρ L z) : normRho ρ L z ^ 2 ≤ W ρ L z * H ρ L z := by
  have bound := mass_sq_le (ρ := ρ) (L := L) mean
  rw [mass_eq fx, massW_eq fw, moment_eq fh, ← ENNReal.ofReal_pow (normRho_nonneg ρ L z),
    ← ENNReal.ofReal_mul (W_nonneg ρ L z)] at bound
  exact (ENNReal.ofReal_le_ofReal_iff
    (mul_nonneg (W_nonneg ρ L z) (tsum_nonneg (moment_term_nonneg ρ L z)))).mp bound

theorem normRho_mul_H_le {ρ : ℝ} {L : Lengths} {z : Coeff} (mean : MeanZero z)
    (fx : InX ρ L z) (fw : InW ρ L z) (fh : InH ρ L z) (fq : InQ ρ L z) :
    normRho ρ L z * H ρ L z ≤ W ρ L z * Q ρ L z := by
  have bound := mass_mul_moment_le (ρ := ρ) (L := L) mean
  rw [mass_eq fx, massW_eq fw, moment_eq fh, dissipation_eq fq,
    ← ENNReal.ofReal_mul (normRho_nonneg ρ L z), ← ENNReal.ofReal_mul (W_nonneg ρ L z)] at bound
  exact (ENNReal.ofReal_le_ofReal_iff
    (mul_nonneg (W_nonneg ρ L z) (tsum_nonneg (dissipation_term_nonneg ρ L z)))).mp bound

/-! ### The bilinear negative moment -/

/-- `W(B(a, b)) ≤ ‖a‖_ρ ‖b‖_ρ` for solenoidal `a`: the output-frequency bound of
`Mild.multiplier_bound` with multiplier `1 / |κ l|`. -/
theorem W_B_le {ρ : ℝ} (radius : 0 ≤ ρ) {L : Lengths} {a b : Coeff}
    (solenoidal : Solenoidal L a) (fa : InX ρ L a) (fb : InX ρ L b) :
    InW ρ L (B L a b) ∧ W ρ L (B L a b) ≤ normRho ρ L a * normRho ρ L b := by
  obtain ⟨-, member, sum⟩ := multiplier_bound radius solenoidal fa fb
    (c := fun l => ‖kappa L l‖⁻¹) (K := 1) (fun l => inv_nonneg.mpr (norm_nonneg _))
    fun l => by
      by_cases zero : ‖kappa L l‖ = 0
      · simp [zero]
      · rw [inv_mul_cancel₀ zero]
  have rewrite : (fun l => weight ρ L l * (‖kappa L l‖⁻¹ * ‖B L a b l‖)) =
      fun l => weight ρ L l * ‖B L a b l‖ / ‖kappa L l‖ := funext fun l => by ring
  rw [rewrite] at member sum
  rw [one_mul] at sum
  exact ⟨member, sum⟩

theorem mass_eq_zero {ρ : ℝ} {L : Lengths} {z : Coeff} (zero : mass ρ L z = 0) : z = 0 := by
  funext l
  have term := ENNReal.tsum_eq_zero.mp zero l
  rw [ENNReal.ofReal_eq_zero] at term
  have := term_nonneg ρ L z l
  have product : weight ρ L l * ‖z l‖ = 0 := le_antisymm term this
  rcases mul_eq_zero.mp product with w | n
  · exact absurd w (weight_pos ρ L l).ne'
  · exact norm_eq_zero.mp n

theorem mass_eq_top {ρ : ℝ} {L : Lengths} {z : Coeff} (infinite : ¬InX ρ L z) :
    mass ρ L z = ∞ := by
  by_contra finite
  exact infinite ((ENNReal.summable_toReal finite).congr fun l =>
    ENNReal.toReal_ofReal (term_nonneg ρ L z l))

/-- `W(B(a, b)) ≤ ‖a‖_ρ ‖b‖_ρ` in `ℝ≥0∞`, for solenoidal `a` and no summability. -/
theorem massW_B_le {ρ : ℝ} (radius : 0 ≤ ρ) {L : Lengths} {a b : Coeff}
    (solenoidal : Solenoidal L a) : massW ρ L (B L a b) ≤ mass ρ L a * mass ρ L b := by
  by_cases za : mass ρ L a = 0
  · obtain rfl := mass_eq_zero za
    simp [massW, B_zero_left]
  by_cases zb : mass ρ L b = 0
  · obtain rfl := mass_eq_zero zb
    simp [massW, B_zero_right]
  by_cases fa : InX ρ L a
  · by_cases fb : InX ρ L b
    · obtain ⟨member, bound⟩ := W_B_le radius solenoidal fa fb
      rw [massW_eq member, mass_eq fa, mass_eq fb, ← ENNReal.ofReal_mul (normRho_nonneg ρ L a)]
      exact ENNReal.ofReal_le_ofReal bound
    · rw [mass_eq_top fb, ENNReal.mul_top za]
      exact le_top
  · rw [mass_eq_top fa, ENNReal.top_mul zb]
    exact le_top

end Navier.Stokes3Analytic.Moment

/-- info: 'Navier.Stokes3Analytic.Moment.W_term_nonneg' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Stokes3Analytic.Moment.W_term_nonneg

/-- info: 'Navier.Stokes3Analytic.Moment.W_nonneg' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Stokes3Analytic.Moment.W_nonneg

/-- info: 'Navier.Stokes3Analytic.Moment.massW_eq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Stokes3Analytic.Moment.massW_eq

/-- info: 'Navier.Stokes3Analytic.Moment.norm_kappa_pos' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Stokes3Analytic.Moment.norm_kappa_pos

/-- info: 'Navier.Stokes3Analytic.Moment.supported_top' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Stokes3Analytic.Moment.supported_top

/-- info: 'Navier.Stokes3Analytic.Moment.gap_full' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Stokes3Analytic.Moment.gap_full

/-- info: 'Navier.Stokes3Analytic.Moment.gap_of_ne' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Stokes3Analytic.Moment.gap_of_ne

/-- info: 'Navier.Stokes3Analytic.Moment.W_term_le' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Stokes3Analytic.Moment.W_term_le

/-- info: 'Navier.Stokes3Analytic.Moment.inW_of_inX' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Stokes3Analytic.Moment.inW_of_inX

/-- info: 'Navier.Stokes3Analytic.Moment.W_le_normRho_div' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Stokes3Analytic.Moment.W_le_normRho_div

/-- info: 'Navier.Stokes3Analytic.Moment.massW_le' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Stokes3Analytic.Moment.massW_le

/-- info: 'Navier.Stokes3Analytic.Moment.gap_W_term_le' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Stokes3Analytic.Moment.gap_W_term_le

/-- info: 'Navier.Stokes3Analytic.Moment.gap_term_le' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Stokes3Analytic.Moment.gap_term_le

/-- info: 'Navier.Stokes3Analytic.Moment.gap_massW_le_moment' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Stokes3Analytic.Moment.gap_massW_le_moment

/-- info: 'Navier.Stokes3Analytic.Moment.gap_mass_le_dissipation' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Stokes3Analytic.Moment.gap_mass_le_dissipation

/-- info: 'Navier.Stokes3Analytic.Moment.gap_W_le_H' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Stokes3Analytic.Moment.gap_W_le_H

/-- info: 'Navier.Stokes3Analytic.Moment.gap_normRho_le_Q' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Stokes3Analytic.Moment.gap_normRho_le_Q

/-- info: 'Navier.Stokes3Analytic.Moment.W_term_sub_le' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Stokes3Analytic.Moment.W_term_sub_le

/-- info: 'Navier.Stokes3Analytic.Moment.InW.sub' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Stokes3Analytic.Moment.InW.sub

/-- info: 'Navier.Stokes3Analytic.Moment.W_le_add' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Stokes3Analytic.Moment.W_le_add

/-- info: 'Navier.Stokes3Analytic.Moment.W_sub_comm' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Stokes3Analytic.Moment.W_sub_comm

/-- info: 'Navier.Stokes3Analytic.Moment.abs_W_sub_le' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Stokes3Analytic.Moment.abs_W_sub_le

/-- info: 'Navier.Stokes3Analytic.Moment.W_sub_le' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Stokes3Analytic.Moment.W_sub_le

/-- info: 'Navier.Stokes3Analytic.Moment.tsum_mul_tsum' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Stokes3Analytic.Moment.tsum_mul_tsum

/-- info: 'Navier.Stokes3Analytic.Moment.tsum_mul_le_of_pair' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Stokes3Analytic.Moment.tsum_mul_le_of_pair

/-- info: 'Navier.Stokes3Analytic.Moment.am_gm' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Stokes3Analytic.Moment.am_gm

/-- info: 'Navier.Stokes3Analytic.Moment.cubic_pair' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Stokes3Analytic.Moment.cubic_pair

/-- info: 'Navier.Stokes3Analytic.Moment.mass_sq_le' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Stokes3Analytic.Moment.mass_sq_le

/-- info: 'Navier.Stokes3Analytic.Moment.mass_mul_moment_le' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Stokes3Analytic.Moment.mass_mul_moment_le

/-- info: 'Navier.Stokes3Analytic.Moment.normRho_sq_le' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Stokes3Analytic.Moment.normRho_sq_le

/-- info: 'Navier.Stokes3Analytic.Moment.normRho_mul_H_le' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Stokes3Analytic.Moment.normRho_mul_H_le

/-- info: 'Navier.Stokes3Analytic.Moment.W_B_le' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Stokes3Analytic.Moment.W_B_le

/-- info: 'Navier.Stokes3Analytic.Moment.mass_eq_zero' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Stokes3Analytic.Moment.mass_eq_zero

/-- info: 'Navier.Stokes3Analytic.Moment.mass_eq_top' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Stokes3Analytic.Moment.mass_eq_top

/-- info: 'Navier.Stokes3Analytic.Moment.massW_B_le' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Stokes3Analytic.Moment.massW_B_le
