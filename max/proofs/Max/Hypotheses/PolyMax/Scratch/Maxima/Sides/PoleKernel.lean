import Mathlib.Algebra.Order.Field.Basic
import Mathlib.Data.Real.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # Algebraic kernels of the pole family (claim L1 of the sides report)

The pole family f_q = f_0 + q / r_p of `reports/Sides.txt` (section 2): in the frame (e, e⊥) at a
point x at distance r from the pole p, with w = q / r³, the Hessian of f_0 is [[a, b], [b, c]] and
that of f_q is [[a + 2w, b], [b, c - w]]. This file proves the algebra behind three Paper claims:

- `ridge_kernel` (P3): with the tangential entry negative, the determinant of the Hessian of f_q is
  positive iff the Schur complement, which is (r² G')' / r² on the ridge, is negative;
- `well_det`, `well_kernel`, `well_fold` (P6): the well family g_t = f_0 - (t/2) r², the Hessian
  A + 3 t e eᵀ of f_q (q = t r³), its determinant, its sign, and dq/dt = r³ (1 + 3 t eᵀ A⁻¹ e);
- `model_radial` (P10): in the quadratic model of a saddle with the pole on its descending axis,
  the radial entry is negative iff 3 s < d.

The analytic statements P1 to P7 are not here. Written by the side-count prover in the fifteenth
session (`PoleKernel.lean` of `max.uQiZQVNJ`, round two of the attack on M ≤ m) and recompiled by
its verifier (`max.D2371qPZ`, `reports/SidesCheck.txt`, L1 valid; all five theorems depend only on
`propext`, `Classical.choice`, `Quot.sound`). Moved here with narrower imports, a namespace and two
docstring lines rewrapped; the statements and the proofs are unchanged.
-/

namespace Max.Hypotheses.PolyMax.Scratch.Maxima.Sides.PoleKernel

/-- Ridge kernel.  With the tangential entry negative, the determinant of the Hessian of `f_q`
is positive iff the Schur complement (which equals `(r^2 G')' / r^2` on the ridge) is negative. -/
theorem ridge_kernel (a b c w : ℝ) (hc : c - w < 0) :
    0 < (a + 2 * w) * (c - w) - b ^ 2 ↔ a + 2 * w - b ^ 2 / (c - w) < 0 := by
  have hne : c - w ≠ 0 := ne_of_lt hc
  have key : a + 2 * w - b ^ 2 / (c - w) = ((a + 2 * w) * (c - w) - b ^ 2) / (c - w) := by
    field_simp
  rw [key, div_neg_iff]
  constructor
  · intro h
    exact Or.inl ⟨h, hc⟩
  · rintro (⟨h, _⟩ | ⟨_, h⟩)
    · exact h
    · exact absurd h (not_lt.mpr hc.le)

/-- Well family, determinant.  `A = [[a, b], [b, c]]` is the Hessian of `g_t = f_0 - (t/2) r^2`,
`e = (e1, e2)`; the Hessian of `f_q` (`q = t r^3`) is `A + 3 t e eᵀ`. -/
theorem well_det (a b c t e1 e2 : ℝ) :
    (a + 3 * t * e1 ^ 2) * (c + 3 * t * e2 ^ 2) - (b + 3 * t * e1 * e2) ^ 2
      = (a * c - b ^ 2) + 3 * t * (c * e1 ^ 2 - 2 * b * e1 * e2 + a * e2 ^ 2) := by
  ring

/-- Well family, sign.  If `A` is negative definite and the determinant of `A + 3 t e eᵀ` is
positive, then `A + 3 t e eᵀ` is negative definite (its first entry is negative).  No sign condition
on `t`. -/
theorem well_kernel (a b c t e1 e2 : ℝ) (ha : a < 0) (hA : 0 < a * c - b ^ 2)
    (hdet : 0 < (a + 3 * t * e1 ^ 2) * (c + 3 * t * e2 ^ 2) - (b + 3 * t * e1 * e2) ^ 2) :
    a + 3 * t * e1 ^ 2 < 0 := by
  by_cases h1 : e1 = 0
  · subst h1
    simpa using ha
  · have he : 0 < e1 ^ 2 := by positivity
    have hN : a * e2 ^ 2 - 2 * b * e1 * e2 + c * e1 ^ 2 < 0 := by
      have h2 : 0 < a * (a * e2 ^ 2 - 2 * b * e1 * e2 + c * e1 ^ 2) := by
        have h3 : a * (a * e2 ^ 2 - 2 * b * e1 * e2 + c * e1 ^ 2)
            = (a * e2 - b * e1) ^ 2 + (a * c - b ^ 2) * e1 ^ 2 := by ring
        rw [h3]
        have h4 : 0 < (a * c - b ^ 2) * e1 ^ 2 := mul_pos hA he
        have h5 : 0 ≤ (a * e2 - b * e1) ^ 2 := sq_nonneg _
        linarith
      by_contra hcon
      have h6 : 0 ≤ a * e2 ^ 2 - 2 * b * e1 * e2 + c * e1 ^ 2 := not_lt.mp hcon
      have h7 := mul_nonpos_of_nonpos_of_nonneg ha.le h6
      linarith
    have h8 : (a + 3 * t * e1 ^ 2) * (a * e2 ^ 2 - 2 * b * e1 * e2 + c * e1 ^ 2)
        = ((a + 3 * t * e1 ^ 2) * e2 - (b + 3 * t * e1 * e2) * e1) ^ 2
          + ((a + 3 * t * e1 ^ 2) * (c + 3 * t * e2 ^ 2) - (b + 3 * t * e1 * e2) ^ 2) * e1 ^ 2 := by
      ring
    have h9 : 0 < (a + 3 * t * e1 ^ 2) * (a * e2 ^ 2 - 2 * b * e1 * e2 + c * e1 ^ 2) := by
      rw [h8]
      have h10 := mul_pos hdet he
      have h11 : 0 ≤ ((a + 3 * t * e1 ^ 2) * e2 - (b + 3 * t * e1 * e2) * e1) ^ 2 := sq_nonneg _
      linarith
    by_contra hcon
    have h12 : 0 ≤ a + 3 * t * e1 ^ 2 := not_lt.mp hcon
    have h13 := mul_nonpos_of_nonneg_of_nonpos h12 hN.le
    linarith

/-- The fold function of the well family: `q = t r^3` has derivative `r^3 (1 + 3 t s)` when
`d(r^2)/dt = 2 r^2 s` (`s = eᵀ A⁻¹ e`), written without derivatives. -/
theorem well_fold (r t s : ℝ) :
    r ^ 3 + (3 / 2) * t * r * (2 * r ^ 2 * s) = r ^ 3 * (1 + 3 * t * s) := by
  ring

/-- Quadratic model of an anisotropic saddle with the pole on the descending axis at distance `d`:
`q = |μ1| s (d - s)^2` is the charge for which the axis point at distance `s` from the saddle is
critical; the radial entry `μ1 + 2 q / (d - s)^3` is negative iff `3 s < d`. -/
theorem model_radial (m s d : ℝ) (hm : 0 < m) (hsd : s < d) :
    -m + 2 * (m * s * (d - s) ^ 2) / (d - s) ^ 3 < 0 ↔ 3 * s < d := by
  have hd : 0 < d - s := sub_pos.mpr hsd
  have key : -m + 2 * (m * s * (d - s) ^ 2) / (d - s) ^ 3 = m * (3 * s - d) / (d - s) := by
    field_simp
    ring
  rw [key, div_neg_iff]
  constructor
  · rintro (⟨_, h⟩ | ⟨h, _⟩)
    · exact absurd h (not_lt.mpr hd.le)
    · by_contra hcon
      have h1 : 0 ≤ 3 * s - d := by linarith [not_lt.mp hcon]
      have h2 := mul_nonneg hm.le h1
      linarith
  · intro h
    refine Or.inr ⟨?_, hd⟩
    have h1 : 3 * s - d < 0 := by linarith
    exact mul_neg_of_pos_of_neg hm h1

end Max.Hypotheses.PolyMax.Scratch.Maxima.Sides.PoleKernel
