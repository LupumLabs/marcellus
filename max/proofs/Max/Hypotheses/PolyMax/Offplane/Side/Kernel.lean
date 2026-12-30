import Mathlib.Algebra.BigOperators.Field
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Data.Real.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # Algebra of the two kernels used for tangent support

The difference needed for a single source factors as a sum of four quadratic
forms. Each has a kernel built from a divided difference of a power at fifth
powers of the nodes. The factorization permits signed coefficients.
-/

namespace Max.Hypotheses.PolyMax.Offplane.Side

set_option autoImplicit false

/-- t² + t s + s², the polynomial quotient of t³ - s³ by t - s. -/
def hom2 (t s : ℝ) : ℝ :=
  t ^ 2 + t * s + s ^ 2

/-- t³ + t² s + t s² + s³, the polynomial quotient of t⁴ - s⁴ by t - s. -/
def hom3 (t s : ℝ) : ℝ :=
  t ^ 3 + t ^ 2 * s + t * s ^ 2 + s ^ 3

/-- t⁴ + t³ s + t² s² + t s³ + s⁴, the polynomial quotient of t⁵ - s⁵ by t - s. -/
def hom4 (t s : ℝ) : ℝ :=
  t ^ 4 + t ^ 3 * s + t ^ 2 * s ^ 2 + t * s ^ 3 + s ^ 4

/-- The numerator of the kernel of the defect of one source: a polynomial in the nodes t, s
and in u. -/
def numer (t s u : ℝ) : ℝ :=
  t ^ 3 * s ^ 3 + u * (t ^ 2 * s ^ 2 * (t + s)) + u ^ 2 * (t * s * hom2 t s) + u ^ 3 * hom3 t s

/-- The kernel paired with the edge weights at the base point, as a function of two ratios
x and y. -/
noncomputable def baseKernel (x y : ℝ) : ℝ :=
  (x - y) ^ 2 * (x + y) * (2 * x ^ 2 + x * y + 2 * y ^ 2) / (2 * hom4 x y)

/-- The kernel paired with the edge weights at the tip, as a function of two ratios x and
y. -/
noncomputable def tipKernel (x y : ℝ) : ℝ :=
  (x - y) ^ 2 * (x ^ 2 + 3 * x * y + y ^ 2) / (2 * hom4 x y)

/-- For positive t and s, `hom4 t s` is positive. -/
theorem hom4_pos {t s : ℝ} (ht : 0 < t) (hs : 0 < s) : 0 < hom4 t s := by
  unfold hom4; positivity

/-- `hom4 t s` times t - s is t⁵ - s⁵. -/
theorem hom4_mul_sub (t s : ℝ) : hom4 t s * (t - s) = t ^ 5 - s ^ 5 := by unfold hom4; ring

/-- `hom3 t s` times t - s is t⁴ - s⁴. -/
theorem hom3_mul_sub (t s : ℝ) : hom3 t s * (t - s) = t ^ 4 - s ^ 4 := by unfold hom3; ring

/-- `hom2 t s` times t - s is t³ - s³. -/
theorem hom2_mul_sub (t s : ℝ) : hom2 t s * (t - s) = t ^ 3 - s ^ 3 := by unfold hom2; ring

/-- The identity behind the certificate, for all real t, s and u:
u⁵ hom3 - u⁴ hom4 + t⁴ s⁴ = (t - u) (s - u) numer. -/
theorem numer_identity (t s u : ℝ) :
    u ^ 5 * hom3 t s - u ^ 4 * hom4 t s + t ^ 4 * s ^ 4 = (t - u) * (s - u) * numer t s u := by
  simp only [numer, hom3, hom4, hom2]; ring

/-- For positive x and y the kernel of the base point is nonnegative. -/
theorem baseKernel_nonneg {x y : ℝ} (hx : 0 < x) (hy : 0 < y) : 0 ≤ baseKernel x y := by
  have := hom4_pos hx hy
  unfold baseKernel; positivity

/-- For positive x and y the kernel of the tip is nonnegative. -/
theorem tipKernel_nonneg {x y : ℝ} (hx : 0 < x) (hy : 0 < y) : 0 ≤ tipKernel x y := by
  have := hom4_pos hx hy
  unfold tipKernel; positivity

/-- For positive x and y the kernel of the base point is x + y minus twice
(5/4) x y hom3 / hom4. -/
theorem baseKernel_eq {x y : ℝ} (hx : 0 < x) (hy : 0 < y) :
    baseKernel x y = x + y - 2 * ((5 / 4) * (x * y * hom3 x y) / hom4 x y) := by
  have h := (hom4_pos hx hy).ne'
  unfold baseKernel
  field_simp
  unfold hom4 hom3
  ring

/-- For positive x and y the kernel of the tip is 1/4 + 1/4 minus twice
(5/4) x² y² / hom4. -/
theorem tipKernel_eq {x y : ℝ} (hx : 0 < x) (hy : 0 < y) :
    tipKernel x y = 1 / 4 + 1 / 4 - 2 * ((5 / 4) * (x ^ 2 * y ^ 2) / hom4 x y) := by
  have h := (hom4_pos hx hy).ne'
  unfold tipKernel
  field_simp
  unfold hom4
  ring

/-- For positive x and y, x y hom3 / hom4 at x, y is hom3 / hom4 at the inverses. -/
theorem hom3_inv {x y : ℝ} (hx : 0 < x) (hy : 0 < y) :
    x * y * hom3 x y / hom4 x y = hom3 x⁻¹ y⁻¹ / hom4 x⁻¹ y⁻¹ := by
  have h := (hom4_pos hx hy).ne'
  have h' := (hom4_pos (inv_pos.mpr hx) (inv_pos.mpr hy)).ne'
  rw [div_eq_div_iff h h']
  unfold hom4 hom3
  field_simp
  ring

/-- For positive x and y, x² y² / hom4 at x, y is the same expression at the inverses. -/
theorem square_inv {x y : ℝ} (hx : 0 < x) (hy : 0 < y) :
    x ^ 2 * y ^ 2 / hom4 x y = x⁻¹ ^ 2 * y⁻¹ ^ 2 / hom4 x⁻¹ y⁻¹ := by
  have h := (hom4_pos hx hy).ne'
  have h' := (hom4_pos (inv_pos.mpr hx) (inv_pos.mpr hy)).ne'
  rw [div_eq_div_iff h h']
  unfold hom4
  field_simp
  ring

variable {ι : Type*} [Fintype ι]

/-- The defect of one source as a quadratic form. For positive nodes t i, real weights c i
and a real τ, τ⁵ times the form of hom3 / hom4 in c, minus τ⁴ times the squared sum of c,
plus the form of t⁴ t⁴ / hom4 in c, is the form of numer / hom4 in the vector
c i (t i - τ). -/
theorem master_identity (t c : ι → ℝ) (τ : ℝ) (ht : ∀ i, 0 < t i) :
    τ ^ 5 * (∑ i, ∑ j, c i * c j * (hom3 (t i) (t j) / hom4 (t i) (t j))) -
        τ ^ 4 * (∑ i, c i) ^ 2 +
        ∑ i, ∑ j, c i * c j * (t i ^ 4 * t j ^ 4 / hom4 (t i) (t j)) =
      ∑ i, ∑ j, (c i * (t i - τ)) * (c j * (t j - τ)) *
        (numer (t i) (t j) τ / hom4 (t i) (t j)) := by
  have e1 : τ ^ 5 * (∑ i, ∑ j, c i * c j * (hom3 (t i) (t j) / hom4 (t i) (t j)))
      = ∑ i, ∑ j, τ ^ 5 * (c i * c j * (hom3 (t i) (t j) / hom4 (t i) (t j))) := by
    simp only [Finset.mul_sum]
  have e2 : τ ^ 4 * (∑ i, c i) ^ 2 = ∑ i, ∑ j, τ ^ 4 * (c i * c j) := by
    rw [sq, Finset.sum_mul_sum]
    simp only [Finset.mul_sum]
  rw [e1, e2]
  simp only [← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
  have hS : hom4 (t i) (t j) ≠ 0 := (hom4_pos (ht i) (ht j)).ne'
  have key := numer_identity (t i) (t j) τ
  have e3 : (c i * (t i - τ)) * (c j * (t j - τ)) * (numer (t i) (t j) τ / hom4 (t i) (t j))
      = c i * c j * (((t i - τ) * (t j - τ) * numer (t i) (t j) τ) / hom4 (t i) (t j)) := by ring
  rw [e3, ← key]
  field_simp

/-- The four kernels 1 / hom4, (t + s) / hom4, hom2 / hom4 and hom3 / hom4 are positive
semidefinite on the nodes t. -/
structure Loewner (t : ι → ℝ) : Prop where
  /-- The kernel 1 / hom4 is positive semidefinite on the nodes. -/
  one : ∀ v : ι → ℝ, 0 ≤ ∑ i, ∑ j, v i * v j * (1 / hom4 (t i) (t j))
  /-- The kernel (t + s) / hom4 is positive semidefinite on the nodes. -/
  two : ∀ v : ι → ℝ, 0 ≤ ∑ i, ∑ j, v i * v j * ((t i + t j) / hom4 (t i) (t j))
  /-- The kernel hom2 / hom4 is positive semidefinite on the nodes. -/
  three : ∀ v : ι → ℝ, 0 ≤ ∑ i, ∑ j, v i * v j * (hom2 (t i) (t j) / hom4 (t i) (t j))
  /-- The kernel hom3 / hom4 is positive semidefinite on the nodes. -/
  four : ∀ v : ι → ℝ, 0 ≤ ∑ i, ∑ j, v i * v j * (hom3 (t i) (t j) / hom4 (t i) (t j))

/-- For positive nodes t i on which the four kernels are positive semidefinite, real weights
c i of any sign and τ ≥ 0: τ⁵ times the form of hom3 / hom4 in c, minus τ⁴ times the squared
sum of c, plus the form of t⁴ t⁴ / hom4 in c, is nonnegative. -/
theorem master_nonneg (t c : ι → ℝ) (τ : ℝ) (ht : ∀ i, 0 < t i) (hτ : 0 ≤ τ)
    (hL : Loewner t) :
    0 ≤ τ ^ 5 * (∑ i, ∑ j, c i * c j * (hom3 (t i) (t j) / hom4 (t i) (t j))) -
        τ ^ 4 * (∑ i, c i) ^ 2 +
        ∑ i, ∑ j, c i * c j * (t i ^ 4 * t j ^ 4 / hom4 (t i) (t j)) := by
  rw [master_identity t c τ ht]
  have split : ∑ i, ∑ j, (c i * (t i - τ)) * (c j * (t j - τ))
      * (numer (t i) (t j) τ / hom4 (t i) (t j))
      = (∑ i, ∑ j, (c i * (t i - τ) * t i ^ 3) * (c j * (t j - τ) * t j ^ 3)
            * (1 / hom4 (t i) (t j)))
        + τ * (∑ i, ∑ j, (c i * (t i - τ) * t i ^ 2) * (c j * (t j - τ) * t j ^ 2)
            * ((t i + t j) / hom4 (t i) (t j)))
        + τ ^ 2 * (∑ i, ∑ j, (c i * (t i - τ) * t i) * (c j * (t j - τ) * t j)
            * (hom2 (t i) (t j) / hom4 (t i) (t j)))
        + τ ^ 3 * (∑ i, ∑ j, (c i * (t i - τ)) * (c j * (t j - τ))
            * (hom3 (t i) (t j) / hom4 (t i) (t j))) := by
    simp only [Finset.mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
    have hS : hom4 (t i) (t j) ≠ 0 := (hom4_pos (ht i) (ht j)).ne'
    unfold numer
    field_simp
  rw [split]
  have a0 := hL.one fun i => c i * (t i - τ) * t i ^ 3
  have a1 := hL.two fun i => c i * (t i - τ) * t i ^ 2
  have a2 := hL.three fun i => c i * (t i - τ) * t i
  have a3 := hL.four fun i => c i * (t i - τ)
  have b1 := mul_nonneg hτ a1
  have b2 := mul_nonneg (pow_nonneg hτ 2) a2
  have b3 := mul_nonneg (pow_nonneg hτ 3) a3
  linarith

end Max.Hypotheses.PolyMax.Offplane.Side
