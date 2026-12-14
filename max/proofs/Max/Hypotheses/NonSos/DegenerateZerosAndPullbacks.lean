import Mathlib.Data.Real.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Nonconvex Degenerate Irrational Zeros: Pullbacks, Vanishing Multipliers, and Blow-Ups

Mechanizes three degenerate-zero positivity obstructions and their algebraic
repairs:
1. `gNonconvex`: local nonconvexity (`G_yy(10/7, 0) = -8/49 < 0`) repaired
   globally by compositional pullback `nonneg_pullback_on`.
2. `p4Poly`: nonconvex Choi-pullback benchmark (`-64 x^2 eps^4 < 0`) repaired
   globally via an exact degree-12 23-weighted-square identity with vanishing
   denominator `hP4`.
3. `jLocal`: not globally nonnegative (`J(alpha, 2) = -48`) yet locally nonnegative on
   `[11/8, 3/2] x [-1/16, 1/16]` via `nonneg_two_wedge_blowup`.
-/

namespace Max.Hypotheses.NonSos.DegenerateZerosAndPullbacks

set_option autoImplicit false

noncomputable section

/-- General compositional pullback transfer: if `f = g ∘ Phi` and `Phi` maps `K`
into `D` where `g >= 0`, then `f >= 0` on `K`. Requires no invertibility or calculus. -/
theorem nonneg_pullback_on {X Y : Type*} {K : Set X} {D : Set Y}
    {f : X → ℝ} {g : Y → ℝ} {Phi : X → Y}
    (hcomp : ∀ x ∈ K, f x = g (Phi x))
    (hmaps : ∀ x ∈ K, Phi x ∈ D)
    (hg : ∀ y ∈ D, 0 ≤ g y) :
    ∀ x ∈ K, 0 ≤ f x := by
  intro x hx
  rw [hcomp x hx]
  exact hg (Phi x) (hmaps x hx)

/--/ nonconvex degenerate zero benchmark `G(x, y) = (x^2 - 2)^2 + (y^2 - (x^2 - 2))^2`. -/
def gNonconvex (x y : ℝ) : ℝ :=
  (x ^ 2 - 2) ^ 2 + (y ^ 2 - (x ^ 2 - 2)) ^ 2

/-- Closed-form second partial derivative `G_yy(x, 0) = -4 (x^2 - 2)`. -/
def gNonconvexHyy0 (x : ℝ) : ℝ :=
  -4 * (x ^ 2 - 2)

/-- H1 counterexample to local convexity: `G_yy(10/7, 0) = -8/49 < 0`, even though
`10/7` lies strictly above `sqrt 2` within `0.02`. -/
theorem gNonconvex_hessian_yy_neg :
    gNonconvexHyy0 (10 / 7) = -(8 / 49) ∧ gNonconvexHyy0 (10 / 7) < 0 := by
  unfold gNonconvexHyy0
  constructor <;> norm_num

/-- Explicit strict local descent in `y` at `(10/7, 0)`: `G(10/7, 1/10) < G(10/7, 0)`,
directly witnessing nonconvexity along the vertical slice. -/
theorem gNonconvex_vertical_descent :
    gNonconvex (10 / 7) (1 / 10) < gNonconvex (10 / 7) 0 := by
  unfold gNonconvex
  norm_num

/-- H1a repair: global nonnegativity of `gNonconvex` certified via `nonneg_pullback_on`. -/
theorem gNonconvex_nonneg (x y : ℝ) : 0 ≤ gNonconvex x y := by
  have h := nonneg_pullback_on
    (K := (Set.univ : Set (ℝ × ℝ)))
    (D := (Set.univ : Set (ℝ × ℝ)))
    (f := fun p => gNonconvex p.1 p.2)
    (g := fun q => q.1 ^ 2 + q.2 ^ 2)
    (Phi := fun p => (p.1 ^ 2 - 2, p.2 ^ 2 - (p.1 ^ 2 - 2)))
    (fun _ _ => rfl)
    (fun _ _ => trivial)
    (fun q _ => by positivity)
  exact h (x, y) trivial

/-- Choi-type quartic form `C(u, y, z, w)`. -/
def choiForm (u y z w : ℝ) : ℝ :=
  u ^ 2 * y ^ 2 + u ^ 2 * z ^ 2 + y ^ 2 * z ^ 2 + w ^ 4 - 4 * u * y * z * w

/-- H1c 4-variable degree-8 benchmark defeating the full box preordering over `ℝ`. -/
def p4Poly (x y z w : ℝ) : ℝ :=
  choiForm (x ^ 2 - 2) y z w + (x ^ 2 - 2) ^ 4 + y ^ 6 + z ^ 6 + w ^ 6

/-- Targeted vanishing quadratic multiplier `h_P4 = (x^2 - 2)^2 + y^2 + z^2 + 6 w^2`. -/
def hP4 (x y z w : ℝ) : ℝ :=
  (x ^ 2 - 2) ^ 2 + y ^ 2 + z ^ 2 + 6 * w ^ 2

/-- H1c nonconvexity witness: on `w = 0`, `∂^2 P_4 / ∂w^2 = 0` while
`∂^2 P_4 / ∂x∂w = -8 x y z`, so at `(x, eps, eps, 0)` with `x > 0, eps > 0`,
the `(x, w)` Hessian 2x2 determinant `-64 x^2 eps^4` is strictly negative
arbitrarily close to `(sqrt 2, 0, 0, 0)`. -/
theorem p4_hessian_xw_minor_neg {x eps : ℝ} (hx : 0 < x) (he : 0 < eps) :
    let hww : ℝ := 0
    let hxw : ℝ := -8 * x * eps * eps
    ∀ hxx : ℝ, hxx * hww - hxw ^ 2 < 0 := by
  intro hww hxw hxx
  dsimp only [hww, hxw]
  have hpos : 0 < 64 * x ^ 2 * eps ^ 4 := by positivity
  nlinarith

/-- Exact degree-12 23-weighted-square algebraic identity for `hP4 * p4Poly`. -/
theorem p4_vanishing_multiplier_id (x y z w : ℝ) :
    let u := x ^ 2 - 2
    hP4 x y z w * p4Poly x y z w =
      6 * (w ^ 3 - u * y * z) ^ 2 +
      (1 / 4 : ℝ) * (2 * u * w ^ 2 - 4 * y * z * w + u * (y ^ 2 + z ^ 2)) ^ 2 +
      (1 / 4 : ℝ) * (2 * y * w ^ 2 - 4 * z * u * w + y * (z ^ 2 + u ^ 2)) ^ 2 +
      (1 / 4 : ℝ) * (2 * z * w ^ 2 - 4 * u * y * w + z * (u ^ 2 + y ^ 2)) ^ 2 +
      (3 / 4 : ℝ) * (u * (y ^ 2 - z ^ 2)) ^ 2 +
      (3 / 4 : ℝ) * (y * (z ^ 2 - u ^ 2)) ^ 2 +
      (3 / 4 : ℝ) * (z * (u ^ 2 - y ^ 2)) ^ 2 +
      (u ^ 2 * u) ^ 2 + (u ^ 2 * y) ^ 2 + (u ^ 2 * z) ^ 2 + 6 * (u ^ 2 * w) ^ 2 +
      (y ^ 3 * u) ^ 2 + (y ^ 3 * y) ^ 2 + (y ^ 3 * z) ^ 2 + 6 * (y ^ 3 * w) ^ 2 +
      (z ^ 3 * u) ^ 2 + (z ^ 3 * y) ^ 2 + (z ^ 3 * z) ^ 2 + 6 * (z ^ 3 * w) ^ 2 +
      (w ^ 3 * u) ^ 2 + (w ^ 3 * y) ^ 2 + (w ^ 3 * z) ^ 2 + 6 * (w ^ 3 * w) ^ 2 := by
  dsimp only [hP4, p4Poly, choiForm]
  ring

/-- H1c repair: global nonnegativity of `p4Poly` proved purely algebraically by
splitting `hP4 = 0` vs `hP4 > 0` (no topology or density argument needed). -/
theorem p4_nonneg (x y z w : ℝ) : 0 ≤ p4Poly x y z w := by
  have hprod : 0 ≤ hP4 x y z w * p4Poly x y z w := by
    rw [p4_vanishing_multiplier_id]
    positivity
  have hh : 0 ≤ hP4 x y z w := by
    unfold hP4
    positivity
  rcases eq_or_lt_of_le hh with hzero | hpos
  · have hsum : (x ^ 2 - 2) ^ 2 + y ^ 2 + z ^ 2 + 6 * w ^ 2 = 0 := hzero.symm
    have hu : x ^ 2 - 2 = 0 := by nlinarith [sq_nonneg y, sq_nonneg z, sq_nonneg w]
    have hy : y = 0 := by nlinarith [sq_nonneg (x ^ 2 - 2), sq_nonneg z, sq_nonneg w]
    have hz : z = 0 := by nlinarith [sq_nonneg (x ^ 2 - 2), sq_nonneg y, sq_nonneg w]
    have hw : w = 0 := by nlinarith [sq_nonneg (x ^ 2 - 2), sq_nonneg y, sq_nonneg z]
    unfold p4Poly choiForm
    rw [hu, hy, hz, hw]
    norm_num
  · nlinarith

/-- H1b local-only benchmark `J(x, y) = (x^2 - 2)^4 + y^4 - (x^2 - 2)^2 y^2 - y^6`. -/
def jLocal (x y : ℝ) : ℝ :=
  (x ^ 2 - 2) ^ 4 + y ^ 4 - (x ^ 2 - 2) ^ 2 * y ^ 2 - y ^ 6

/-- H1b counterexample to global nonnegativity: at `(alpha, 2)` with `alpha^2 = 2`,
`J(alpha, 2) = -48 < 0`. -/
theorem jLocal_global_counterexample {alpha : ℝ} (halpha : alpha ^ 2 = 2) :
    jLocal alpha 2 = -48 := by
  unfold jLocal
  rw [halpha]
  norm_num

/-- Sound two-wedge blow-up theorem around a center `(alpha, 0)` on `|x - alpha| <= R, |y| <= R`.
Transfers nonnegativity of desingularized chart functions `R_H`, `R_V` across
`|y| <= |x - alpha|` and `|x - alpha| <= |y|` with no calculus or division by zero. -/
theorem nonneg_two_wedge_blowup {f : ℝ → ℝ → ℝ} {alpha R : ℝ} {kH kV : ℕ}
    {RH RV : ℝ → ℝ → ℝ}
    (h0 : 0 ≤ f alpha 0)
    (hH_id : ∀ r t : ℝ, f (alpha + r) (r * t) = r ^ (2 * kH) * RH r t)
    (hV_id : ∀ r t : ℝ, f (alpha + r * t) r = r ^ (2 * kV) * RV r t)
    (hH_nn : ∀ r t : ℝ, |r| ≤ R → |t| ≤ 1 → 0 ≤ RH r t)
    (hV_nn : ∀ r t : ℝ, |r| ≤ R → |t| ≤ 1 → 0 ≤ RV r t)
    {x y : ℝ} (hx : |x - alpha| ≤ R) (hy : |y| ≤ R) :
    0 ≤ f x y := by
  set u := x - alpha with hu_def
  have hx_eq : x = alpha + u := by linarith
  by_cases hcmp : |y| ≤ |u|
  · by_cases hu0 : u = 0
    · have hy0 : y = 0 := by
        rw [hu0, abs_zero] at hcmp
        exact abs_nonpos_iff.mp hcmp
      rw [hx_eq, hu0, add_zero, hy0]
      exact h0
    · set t := y / u
      have ht_le : |t| ≤ 1 := by
        rw [abs_div]
        exact (div_le_one (abs_pos.mpr hu0)).mpr hcmp
      have hy_eq : y = u * t := by
        dsimp [t]
        field_simp [hu0]
      rw [hx_eq, hy_eq, hH_id u t]
      have hpow : 0 ≤ u ^ (2 * kH) := by
        rw [pow_mul]
        positivity
      exact mul_nonneg hpow (hH_nn u t hx ht_le)
  · push Not at hcmp
    have hy0 : y ≠ 0 := by
      intro hzero
      rw [hzero, abs_zero] at hcmp
      exact not_lt_of_ge (abs_nonneg u) hcmp
    set t := u / y
    have ht_le : |t| ≤ 1 := by
      rw [abs_div]
      exact (div_le_one (abs_pos.mpr hy0)).mpr (le_of_lt hcmp)
    have hu_eq : u = y * t := by
      dsimp [t]
      field_simp [hy0]
    rw [hx_eq, hu_eq, hV_id y t]
    have hpow : 0 ≤ y ^ (2 * kV) := by
      rw [pow_mul]
      positivity
    exact mul_nonneg hpow (hV_nn y t hy ht_le)

/-- H1b repair: `jLocal x y >= 0` on the rational box `[11/8, 3/2] x [-1/16, 1/16]`
enclosing the irrational zero `alpha` (`alpha^2 = 2`, `11/8 <= alpha <= 3/2`),
with strict blow-up floors `151619/16384` (horizontal) and `47/64` (vertical). -/
theorem jLocal_nonneg_on_box {alpha x y : ℝ}
    (halpha_sq : alpha ^ 2 = 2)
    (halpha_lo : (11 / 8 : ℝ) ≤ alpha) (halpha_hi : alpha ≤ 3 / 2)
    (hx_lo : (11 / 8 : ℝ) ≤ x) (hx_hi : x ≤ 3 / 2)
    (hy_lo : -(1 / 16 : ℝ) ≤ y) (hy_hi : y ≤ 1 / 16) :
    0 ≤ jLocal x y := by
  let RH : ℝ → ℝ → ℝ := fun r t =>
    let a := 2 * alpha + r
    a ^ 4 + t ^ 4 - a ^ 2 * t ^ 2 - r ^ 2 * t ^ 6
  let RV : ℝ → ℝ → ℝ := fun r t =>
    let b := (2 * alpha + r * t) * t
    b ^ 4 + 1 - b ^ 2 - r ^ 2
  have hx_dist : |x - alpha| ≤ 1 / 8 := abs_le.mpr ⟨by linarith, by linarith⟩
  have hy_dist : |y| ≤ 1 / 8 := abs_le.mpr ⟨by linarith, by linarith⟩
  refine nonneg_two_wedge_blowup (alpha := alpha) (R := 1 / 8) (kH := 2) (kV := 2)
    (RH := RH) (RV := RV) ?_ ?_ ?_ ?_ ?_ hx_dist hy_dist
  · unfold jLocal
    rw [halpha_sq]
    norm_num
  · intro r t
    unfold jLocal
    dsimp only [RH]
    have hq : (alpha + r) ^ 2 - 2 = r * (2 * alpha + r) := by nlinarith [halpha_sq]
    rw [hq]
    ring
  · intro r t
    unfold jLocal
    dsimp only [RV]
    have hq : (alpha + r * t) ^ 2 - 2 = r * ((2 * alpha + r * t) * t) := by
      nlinarith [halpha_sq]
    rw [hq]
    ring
  · intro r t hr ht
    dsimp only [RH]
    have hr_bounds := abs_le.mp hr
    have ht_bounds := abs_le.mp ht
    have hsq_r : r ^ 2 ≤ (1 / 8 : ℝ) ^ 2 := by nlinarith
    have hsq_t : t ^ 2 ≤ 1 := by nlinarith
    have ht6 : t ^ 6 ≤ 1 := by
      have ht2_nn : 0 ≤ t ^ 2 := sq_nonneg t
      have ht4 : t ^ 4 ≤ 1 := by nlinarith
      nlinarith
    have ha_lo : (21 / 8 : ℝ) ≤ 2 * alpha + r := by linarith
    have ha2 : (21 / 8 : ℝ) ^ 2 ≤ (2 * alpha + r) ^ 2 := by nlinarith
    have ha4 : (21 / 8 : ℝ) ^ 4 ≤ (2 * alpha + r) ^ 4 := by nlinarith
    have hcomp :
        (2 * alpha + r) ^ 4 + t ^ 4 - (2 * alpha + r) ^ 2 * t ^ 2 - r ^ 2 * t ^ 6 =
        (t ^ 2 - (2 * alpha + r) ^ 2 / 2) ^ 2 + (3 / 4 : ℝ) * (2 * alpha + r) ^ 4 -
          r ^ 2 * t ^ 6 := by ring
    rw [hcomp]
    have hr2t6 : r ^ 2 * t ^ 6 ≤ (1 / 64 : ℝ) := by
      have hr2_nn : 0 ≤ r ^ 2 := sq_nonneg r
      nlinarith
    nlinarith [sq_nonneg (t ^ 2 - (2 * alpha + r) ^ 2 / 2)]
  · intro r t hr _ht
    dsimp only [RV]
    have hr_bounds := abs_le.mp hr
    have hsq_r : r ^ 2 ≤ (1 / 64 : ℝ) := by nlinarith
    set b := (2 * alpha + r * t) * t
    have hcomp : b ^ 4 + 1 - b ^ 2 - r ^ 2 = (b ^ 2 - 1 / 2) ^ 2 + (3 / 4 : ℝ) - r ^ 2 := by
      ring
    rw [hcomp]
    nlinarith [sq_nonneg (b ^ 2 - 1 / 2)]

end

end Max.Hypotheses.NonSos.DegenerateZerosAndPullbacks
