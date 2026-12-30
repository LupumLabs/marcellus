import Mathlib.Analysis.Calculus.FDeriv.Analytic

/-! # A scalar gradient in sheared planar coordinates

The two components are the derivatives of a potential in a local
chart. The shear precisely removes the coefficient of order `k-1`
in the first component for all small values of the second variable.
Translations in the first variable remain ordinary translations.
-/

namespace Max.Hypotheses.PolyMax.Germ

open Filter Topology

set_option autoImplicit false
noncomputable section

def dx (F : ℝ × ℝ → ℝ) (z : ℝ × ℝ) : ℝ := fderiv ℝ F z (1,0)

def dy (F : ℝ × ℝ → ℝ) (z : ℝ × ℝ) : ℝ := fderiv ℝ F z (0,1)

/-- The coefficient of the first variable to degree `i`, with the
second variable fixed. -/
def coef (F : ℝ × ℝ → ℝ) (i : ℕ) (y : ℝ) : ℝ :=
  (dx^[i]) F (0,y) / (i.factorial : ℝ)

theorem analytic_dx {F : ℝ × ℝ → ℝ} {z : ℝ × ℝ} (an : AnalyticAt ℝ F z) :
    AnalyticAt ℝ (dx F) z :=
  ((ContinuousLinearMap.apply ℝ ℝ ((1,0) : ℝ × ℝ)).analyticAt _).comp an.fderiv

theorem analytic_dy {F : ℝ × ℝ → ℝ} {z : ℝ × ℝ} (an : AnalyticAt ℝ F z) :
    AnalyticAt ℝ (dy F) z :=
  ((ContinuousLinearMap.apply ℝ ℝ ((0,1) : ℝ × ℝ)).analyticAt _).comp an.fderiv

theorem analytic_iterate_dx {F : ℝ × ℝ → ℝ} {z : ℝ × ℝ} (an : AnalyticAt ℝ F z)
    (i : ℕ) : AnalyticAt ℝ ((dx^[i]) F) z := by
  induction i with
  | zero => exact an
  | succ i ih => rw [Function.iterate_succ_apply']; exact analytic_dx ih

/-- The local conditions after choosing a common direction and
performing a separate shear at each root. Isolation is needed only
along the curve on which the first coordinate vanishes. -/
structure Prepared (F B : ℝ × ℝ → ℝ) (k K : ℕ) : Prop where
  pos : 0 < k
  le : k ≤ K
  first : AnalyticAt ℝ F 0
  second : AnalyticAt ℝ B 0
  cross : ∀ᶠ z in 𝓝 (0 : ℝ × ℝ), dy F z = dx B z
  vanish : ∀ i < k, coef F i 0 = 0 ∧ coef B i 0 = 0
  leading : coef F k 0 ≠ 0
  missing : ∀ᶠ y in 𝓝 (0 : ℝ), coef F (k-1) y = 0
  iso : ∀ᶠ y in 𝓝 (0 : ℝ), F (0,y) = 0 → B (0,y) = 0 → y = 0

variable {K : ℕ}

/-- A translated monomial sampled by the common weights. -/
def moment (w : Fin (K+1) → ℝ) (d : ℕ) (X : ℝ) : ℝ :=
  ∑ j, w j * (X + (j : ℝ)) ^ d

/-- The sampled component plus a correction at the original sites. -/
def perturbed (A C : ℝ × ℝ → ℝ) (w : Fin (K+1) → ℝ) (m t : ℝ) (z : ℝ × ℝ) : ℝ :=
  (∑ j, w j * A (z.1 + t * (j : ℝ),z.2)) + m * t^(K+1) * C z

end
end Max.Hypotheses.PolyMax.Germ
