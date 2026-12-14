import Navier.Analysis.ShearColumnPairRates
import Navier.Analysis.ShearColumnPairTail

/-!
#. Conjugate coupling into the first eigenspace

Use the Fourier representatives (1,1) and (1,-1) with coefficients p,n.
The remaining fast scalar is q. The fluctuating velocity has coefficients
a at (0,1) in the y component, b at (1,0) in the z component and higher
components y,z. Only the latter can see q. At the diagonals the same
unit-wave velocity must act twice. Solenoidality charges five times the
useful component energy at the outer ends of these two couplings.

The coefficient formulas here are instantaneous. Identifying the low
norm derivative and dissipation along a physical solution is separate.
-/

namespace Navier.Shear.Nonlinear.Column.Pair

open Real
open scoped ComplexConjugate

set_option autoImplicit false
noncomputable section

def mass (y z : Index → ℂ) (k : Index) : ℝ := ‖y k‖^2 + ‖z k‖^2

/-- The unit rolls are handled separately. Allowing the remainder to
have extra modes there does not affect the bound. -/
structure Domain (y z q : Index → ℂ) (Y D : ℝ) : Prop where
  real_y : ∀ k, y (-k) = conj (y k)
  real_z : ∀ k, z (-k) = conj (z k)
  divergence : ∀ k, (k.1 : ℂ) * y k + (k.2 : ℂ) * z k = 0
  energy : HasSum (mass y z) (2 * Y^2)
  high : Tail q D

/-- Unit roll into the two diagonal coefficients, read backwards.
The omitted common factor i is norm preserving. -/
def axial (x p n : ℂ) := conj x * p + x * conj n

/-- The two higher rolls see one diagonal apiece. -/
def outer (u v p n : ℂ) := u * conj p + conj v * n

/-- Squared norm of the fast-to-low part of the adjoint transport.
Interchanging y and z replaces n by its complex conjugate. -/
def transferSq (a b : ℂ) (y z q : Index → ℂ) (p n : ℂ) : ℝ :=
  ‖axial a p (conj n) + outer (y (2,1)) (y (-2,1)) p (conj n) + tail y q (1,0)‖^2 +
  ‖axial b p n + outer (z (1,2)) (z (1,-2)) p n + tail z q (0,1)‖^2

variable {a b p n : ℂ} {y z q : Index → ℂ} {X Y D l : ℝ}

/-- Solenoidality at each of the four outer waves pays the factor five. -/
theorem Domain.oblique (h : Domain y z q Y D) :
    5 * (‖y (2,1)‖^2 + ‖y (-2,1)‖^2 + (‖z (1,2)‖^2 + ‖z (1,-2)‖^2)) ≤ Y^2 := by
  let S : Finset Index :=
    {(2,1), (-2,1), (1,2), (1,-2), (-2,-1), (2,-1), (-1,-2), (-1,2)}
  have pos (k : Index) : 0 ≤ mass y z k := by unfold mass; positivity
  have cap := (h.energy.summable.sum_le_tsum S fun k _ => pos k).trans_eq h.energy.tsum_eq
  have mirror (k : Index) : mass y z (-k) = mass y z k := by
    simp [mass, h.real_y, h.real_z]
  have A : z (2,1) = -(2 * y (2,1)) := by
    have e := h.divergence (2,1)
    norm_num at e
    exact eq_neg_of_add_eq_zero_right e
  have B : z (-2,1) = 2 * y (-2,1) := by
    have e := h.divergence (-2,1)
    norm_num at e
    linear_combination e
  have C : y (1,2) = -(2 * z (1,2)) := by
    have e := h.divergence (1,2)
    norm_num at e
    exact eq_neg_of_add_eq_zero_left e
  have F : y (1,-2) = 2 * z (1,-2) := by
    have e := h.divergence (1,-2)
    norm_num at e
    linear_combination e
  norm_num [S, Finset.sum_insert, Prod.ext_iff] at cap
  rw [show ((-2,-1) : Index) = -(2,1) by decide, mirror,
    show ((2,-1) : Index) = -(-2,1) by decide, mirror,
    show ((-1,-2) : Index) = -(1,2) by decide, mirror,
    show ((-1,2) : Index) = -(1,-2) by decide, mirror] at cap
  simp only [mass, A, B, C, F, norm_neg, norm_mul, Complex.norm_ofNat] at cap
  linarith only [cap]

theorem Domain.tail_bound (h : Domain y z q Y D) :
    ‖tail y q (1,0)‖^2 + ‖tail z q (0,1)‖^2 ≤ Y^2 * D := by
  have hy : Summable fun k => ‖y k‖^2 :=
    .of_nonneg_of_le (fun _ => sq_nonneg _) (fun k => le_add_of_nonneg_right
      (sq_nonneg ‖z k‖)) h.energy.summable
  have hz : Summable fun k => ‖z k‖^2 :=
    .of_nonneg_of_le (fun _ => sq_nonneg _) (fun k => le_add_of_nonneg_left
      (sq_nonneg ‖y k‖)) h.energy.summable
  have budget := (hy.hasSum.add hz.hasSum).unique h.energy
  linarith only [h.high.bound hy h.real_y (Or.inr rfl),
    h.high.bound hz h.real_z (Or.inl rfl), congrArg (fun s => s * D) budget]

private theorem axial_bound (x p n : ℂ) :
    ‖axial x p n‖^2 ≤ ‖x‖^2 * (‖p‖ + ‖n‖)^2 := by
  rw [← mul_pow]
  apply pow_le_pow_left₀ (norm_nonneg _)
  refine (norm_add_le _ _).trans_eq ?_
  simp only [norm_mul, Complex.norm_conj, mul_add]

private theorem outer_bound (u v p n : ℂ) :
    ‖outer u v p n‖^2 ≤ (‖u‖^2 + ‖v‖^2) * (‖p‖^2 + ‖n‖^2) := by
  refine (pow_le_pow_left₀ (norm_nonneg _) (norm_add_le _ _) 2).trans ?_
  simp only [norm_mul, Complex.norm_conj]
  linarith only [sq_nonneg (‖u‖ * ‖n‖ - ‖v‖ * ‖p‖)]

private theorem combine {s t u v : ℂ} {A B : ℝ} (ha : 0 ≤ A) (hb : 0 ≤ B)
    (hs : ‖s‖^2 + ‖t‖^2 ≤ A^2) (hu : ‖u‖^2 + ‖v‖^2 ≤ B^2) :
    ‖s + u‖^2 + ‖t + v‖^2 ≤ (A + B)^2 := by
  have prod : (‖s‖ * ‖u‖ + ‖t‖ * ‖v‖)^2 ≤ (A * B)^2 := by
    rw [mul_pow]
    refine le_trans ?_ (mul_le_mul hs hu (by positivity) (sq_nonneg _))
    linarith only [sq_nonneg (‖s‖ * ‖v‖ - ‖t‖ * ‖u‖)]
  have cross := (le_sqrt_of_sq_le prod).trans_eq (sqrt_sq (mul_nonneg ha hb))
  linarith only [hs, hu, cross, pow_le_pow_left₀ (norm_nonneg _) (norm_add_le s u) 2,
    pow_le_pow_left₀ (norm_nonneg _) (norm_add_le t v) 2]

/-- The contribution of the two diagonal pairs, retaining both roll norms. -/
theorem diagonal (hX : ‖a‖^2 + ‖b‖^2 ≤ X^2)
    {u v w r : ℂ} (hY : 5 * (‖u‖^2 + ‖v‖^2 + (‖w‖^2 + ‖r‖^2)) ≤ Y^2)
    (hx : 0 ≤ X) (hy : 0 ≤ Y) (p n : ℂ) :
    ‖axial a p (conj n) + outer u v p (conj n)‖^2 +
      ‖axial b p n + outer w r p n‖^2 ≤
        (X * (‖p‖ + ‖n‖) + Y * √((‖p‖^2 + ‖n‖^2) / 5))^2 := by
  apply combine (by positivity) (by positivity)
  · have ybound := axial_bound a p (conj n)
    rw [Complex.norm_conj n] at ybound
    rw [mul_pow]
    linarith only [ybound, axial_bound b p n,
      mul_le_mul_of_nonneg_right hX (sq_nonneg (‖p‖ + ‖n‖))]
  have ybound := outer_bound u v p (conj n)
  rw [Complex.norm_conj n] at ybound
  rw [mul_pow, sq_sqrt (by positivity)]
  linarith only [ybound, outer_bound w r p n,
    mul_le_mul_of_nonneg_right hY (show 0 ≤ ‖p‖^2 + ‖n‖^2 by positivity)]

theorem transfer (h : Domain y z q Y D) (hX : ‖a‖^2 + ‖b‖^2 ≤ X^2)
    (hx : 0 ≤ X) (hy : 0 ≤ Y) (p n : ℂ) :
    transferSq a b y z q p n ≤
      (X * (‖p‖ + ‖n‖) + Y * (√((‖p‖^2 + ‖n‖^2) / 5) + √D))^2 := by
  rw [mul_add Y, ← add_assoc]
  apply combine (by positivity) (by positivity) (diagonal hX h.oblique hx hy p n)
  rw [mul_pow, sq_sqrt h.high.nonneg]
  exact h.tail_bound

/-- A signed scalar rate can use the full transfer allowance, including
when the first projection vanishes. -/
theorem rate (h : Domain y z q Y D) (hX : ‖a‖^2 + ‖b‖^2 ≤ X^2)
    (hx : 0 ≤ X) (hy : 0 ≤ Y) (hl : l^2 ≤ transferSq a b y z q p n) :
    l ≤ X * (‖p‖ + ‖n‖) + Y * (√((‖p‖^2 + ‖n‖^2) / 5) + √D) :=
  (le_sqrt_of_sq_le (hl.trans (transfer h hX hx hy p n))).trans_eq (sqrt_sq (by positivity))

/-- Uniform transfer coefficient with a deficit for unequal diagonals. -/
theorem rate_sq (h : Domain y z q Y D) (hX : ‖a‖^2 + ‖b‖^2 ≤ X^2)
    (hx : 0 ≤ X) (hy : 0 ≤ Y) (hl : l^2 ≤ transferSq a b y z q p n) :
    l^2 ≤ (X^2 + Y^2) * (2.35 * (‖p‖^2 + ‖n‖^2 + D) - (‖p‖ - ‖n‖)^2) :=
  (hl.trans (transfer h hX hx hy p n)).trans (price h.high.nonneg)

end
end Navier.Shear.Nonlinear.Column.Pair

/-- info: 'Navier.Shear.Nonlinear.Column.Pair.Domain.oblique' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Shear.Nonlinear.Column.Pair.Domain.oblique

/-- info: 'Navier.Shear.Nonlinear.Column.Pair.Domain.tail_bound' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Shear.Nonlinear.Column.Pair.Domain.tail_bound

/-- info: 'Navier.Shear.Nonlinear.Column.Pair.diagonal' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Shear.Nonlinear.Column.Pair.diagonal

/-- info: 'Navier.Shear.Nonlinear.Column.Pair.transfer' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Shear.Nonlinear.Column.Pair.transfer

/-- info: 'Navier.Shear.Nonlinear.Column.Pair.rate' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Shear.Nonlinear.Column.Pair.rate

/-- info: 'Navier.Shear.Nonlinear.Column.Pair.rate_sq' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Shear.Nonlinear.Column.Pair.rate_sq
