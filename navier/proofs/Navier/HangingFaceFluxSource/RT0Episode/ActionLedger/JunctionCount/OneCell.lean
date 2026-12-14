import Navier.HangingFaceFluxSource.RT0Episode.ActionLedger.JunctionCount.Residual
import Mathlib.Analysis.Calculus.FDeriv.Mul

/-! # One cell: the two stop residuals have one sign

`G = S/m` with `S = [[S₁₁, S₁₂], [S₁₂, S₂₂]]` and `m = α + b₁ x₁ + b₂ x₂`. In progress
coordinates `x₁ = s - y`, `x₂ = y`, so `A = S`, `P = m`, `m_y = b₂ - b₁`, `D₀ m = b₁` and
`D₁ m = b₂`. The residual numerators on the two straight directions are constants:
`J(·, 0) = S₁₁ (S₁₂ b₁ - S₁₁ b₂)` and `J(·, 1) = S₂₂ (S₂₂ b₁ - S₁₂ b₂)` (`oneCell_lower_num`,
`oneCell_upper_num`). With `residual_identity` the Euler residual of the horizontal line through
a state is `R₀ = (S₁₂ b₁ - S₁₁ b₂)/(2 √S₁₁ m^(3/2))`, that of the line of slope one is
`R₁ = (S₂₂ b₁ - S₁₂ b₂)/(2 √S₂₂ m^(3/2))` (`oneCell_lower`, `oneCell_upper`). Their signs do not
depend on the state (`oneCell_lower_sign`, `oneCell_upper_sign`).
-/

namespace Navier.HangingFaceFluxSource.RT0Episode.ActionLedger.JunctionCount

section Algebra

variable {R : Type*} [CommRing R]

theorem oneCell_lower_num (S₁₁ S₁₂ S₂₂ m b₁ b₂ : R) :
    residualNum S₁₁ S₁₂ S₂₂ m 0 0 0 (b₂ - b₁) 0 0 0 b₁ 0 = S₁₁ * (S₁₂ * b₁ - S₁₁ * b₂) := by
  unfold residualNum quad cross
  ring

theorem oneCell_upper_num (S₁₁ S₁₂ S₂₂ m b₁ b₂ : R) :
    residualNum S₁₁ S₁₂ S₂₂ m 0 0 0 (b₂ - b₁) 0 0 0 b₂ 1 = S₂₂ * (S₂₂ * b₁ - S₁₂ * b₂) := by
  unfold residualNum quad cross
  ring

end Algebra

/-- The affine mass `α + b₁ x₁ + b₂ x₂` at the progress state `(s, y)`, `x₁ = s - y`, `x₂ = y`. -/
def mass (α b₁ b₂ : ℝ) (x : ℝ × ℝ) : ℝ := α + b₁ * (x.1 - x.2) + b₂ * x.2

theorem hasFDerivAt_mass (α b₁ b₂ : ℝ) (x : ℝ × ℝ) :
    HasFDerivAt (mass α b₁ b₂)
      (b₁ • (ContinuousLinearMap.fst ℝ ℝ ℝ - ContinuousLinearMap.snd ℝ ℝ ℝ) +
        b₂ • ContinuousLinearMap.snd ℝ ℝ ℝ) x := by
  have h := (((hasFDerivAt_fst (𝕜 := ℝ) (p := x)).sub
    (hasFDerivAt_snd (𝕜 := ℝ) (p := x))).const_mul b₁).add
    ((hasFDerivAt_snd (𝕜 := ℝ) (p := x)).const_mul b₂)
  exact (h.const_add α).congr_of_eventuallyEq (Filter.Eventually.of_forall fun y => by
    simp only [mass, Pi.add_apply, Pi.sub_apply]
    ring)

/-- Solve `2 (√(m S))³ R = S X` for `R`. -/
theorem solve_residual {m S X R : ℝ} (hm : 0 < m) (hS : 0 < S)
    (h : 2 * √(m * S) ^ 3 * R = S * X) : R = X / (2 * √S * √m ^ 3) := by
  have hs : 0 < √S := Real.sqrt_pos.2 hS
  have hu : 0 < √m := Real.sqrt_pos.2 hm
  have hs2 : √S ^ 2 = S := Real.sq_sqrt hS.le
  rw [Real.sqrt_mul hm.le] at h
  rw [eq_div_iff (by positivity)]
  apply mul_left_cancel₀ (pow_ne_zero 2 hs.ne')
  linear_combination h - X * hs2

/-- **N3.** The Euler residual of the horizontal line `y = y₀` (lower stop direction) for one
cell at the state `(s, y₀)`. -/
theorem oneCell_lower {S₁₁ S₁₂ S₂₂ α b₁ b₂ s y₀ : ℝ} (hS : 0 < S₁₁)
    (hm : 0 < α + b₁ * (s - y₀) + b₂ * y₀) :
    deriv (fun y => density (fun _ => S₁₁) (fun _ => S₁₂) (fun _ => S₂₂) (mass α b₁ b₂)
          (s, y) 0) y₀ -
        deriv (fun t => deriv (density (fun _ => S₁₁) (fun _ => S₁₂) (fun _ => S₂₂)
          (mass α b₁ b₂) (t, y₀)) 0) s =
      (S₁₂ * b₁ - S₁₁ * b₂) / (2 * √S₁₁ * √(α + b₁ * (s - y₀) + b₂ * y₀) ^ 3) := by
  have hN : 0 < quad S₁₁ S₁₂ S₂₂ (0 : ℝ) := by simpa [quad] using hS
  have h := residual_identity (g := fun _ => y₀) (g' := fun _ => 0) (s := s) (j := 0)
    (hasFDerivAt_const S₁₁ (s, y₀)) (hasFDerivAt_const S₁₂ (s, y₀))
    (hasFDerivAt_const S₂₂ (s, y₀)) (hasFDerivAt_mass α b₁ b₂ (s, y₀))
    (hasDerivAt_const s y₀) (hasDerivAt_const s 0) hm hN
  have e1 : quad S₁₁ S₁₂ S₂₂ (0 : ℝ) = S₁₁ := by simp [quad]
  rw [e1] at h
  refine solve_residual hm hS (h.trans ?_)
  unfold residualNum curvatureNum quad cross
  simp
  ring

/-- **N3.** The Euler residual of the line of slope one through `(s, y₀)` (upper stop direction:
`x₁` held fixed). -/
theorem oneCell_upper {S₁₁ S₁₂ S₂₂ α b₁ b₂ s y₀ : ℝ} (hS : 0 < S₂₂)
    (hm : 0 < α + b₁ * (s - y₀) + b₂ * y₀) :
    deriv (fun y => density (fun _ => S₁₁) (fun _ => S₁₂) (fun _ => S₂₂) (mass α b₁ b₂)
          (s, y) 1) y₀ -
        deriv (fun t => deriv (density (fun _ => S₁₁) (fun _ => S₁₂) (fun _ => S₂₂)
          (mass α b₁ b₂) (t, y₀ + (t - s))) 1) s =
      (S₂₂ * b₁ - S₁₂ * b₂) / (2 * √S₂₂ * √(α + b₁ * (s - y₀) + b₂ * y₀) ^ 3) := by
  have hN : 0 < quad S₁₁ S₁₂ S₂₂ (1 : ℝ) := by simpa [quad] using hS
  have hg : HasDerivAt (fun t => y₀ + (t - s)) 1 s := by
    simpa using ((hasDerivAt_id s).sub_const s).const_add y₀
  have hm' : 0 < mass α b₁ b₂ (s, y₀ + (s - s)) := by simpa [mass] using hm
  have h := residual_identity (g := fun t => y₀ + (t - s)) (g' := fun _ => 1) (s := s) (j := 0)
    (hasFDerivAt_const S₁₁ _) (hasFDerivAt_const S₁₂ _)
    (hasFDerivAt_const S₂₂ _) (hasFDerivAt_mass α b₁ b₂ _) hg (hasDerivAt_const s 1) hm' hN
  simp only [sub_self, add_zero] at h
  have e1 : quad S₁₁ S₁₂ S₂₂ (1 : ℝ) = S₂₂ := by simp [quad]
  rw [e1] at h
  refine solve_residual (by simpa [mass] using hm) hS (h.trans ?_)
  unfold residualNum curvatureNum quad cross
  simp
  ring

theorem div_pos_sign {X D : ℝ} (hD : 0 < D) :
    (0 < X / D ↔ 0 < X) ∧ (X / D = 0 ↔ X = 0) ∧ (X / D < 0 ↔ X < 0) :=
  ⟨div_pos_iff_of_pos_right hD, by simp [hD.ne'], fun h => by
    by_contra h'
    exact (not_lt.2 (div_nonneg (not_lt.1 h') hD.le)) h, fun h => div_neg_of_neg_of_pos h hD⟩

/-- **N3.** The lower residual has the sign of `S₁₂ b₁ - S₁₁ b₂` at every state with `m > 0`:
one strict sign on the whole domain, or zero throughout. -/
theorem oneCell_lower_sign {S₁₁ S₁₂ S₂₂ α b₁ b₂ s y₀ : ℝ} (hS : 0 < S₁₁)
    (hm : 0 < α + b₁ * (s - y₀) + b₂ * y₀) :
    let R₀ := deriv (fun y => density (fun _ => S₁₁) (fun _ => S₁₂) (fun _ => S₂₂)
        (mass α b₁ b₂) (s, y) 0) y₀ -
      deriv (fun t => deriv (density (fun _ => S₁₁) (fun _ => S₁₂) (fun _ => S₂₂)
        (mass α b₁ b₂) (t, y₀)) 0) s
    (0 < R₀ ↔ 0 < S₁₂ * b₁ - S₁₁ * b₂) ∧ (R₀ = 0 ↔ S₁₂ * b₁ - S₁₁ * b₂ = 0) ∧
      (R₀ < 0 ↔ S₁₂ * b₁ - S₁₁ * b₂ < 0) := by
  intro R₀
  have hR : R₀ = _ := oneCell_lower hS hm
  rw [hR]
  have : 0 < √S₁₁ := Real.sqrt_pos.2 hS
  have : 0 < √(α + b₁ * (s - y₀) + b₂ * y₀) := Real.sqrt_pos.2 hm
  exact div_pos_sign (by positivity)

/-- **N3.** The upper residual has the sign of `S₂₂ b₁ - S₁₂ b₂` at every state with `m > 0`. -/
theorem oneCell_upper_sign {S₁₁ S₁₂ S₂₂ α b₁ b₂ s y₀ : ℝ} (hS : 0 < S₂₂)
    (hm : 0 < α + b₁ * (s - y₀) + b₂ * y₀) :
    let R₁ := deriv (fun y => density (fun _ => S₁₁) (fun _ => S₁₂) (fun _ => S₂₂)
        (mass α b₁ b₂) (s, y) 1) y₀ -
      deriv (fun t => deriv (density (fun _ => S₁₁) (fun _ => S₁₂) (fun _ => S₂₂)
        (mass α b₁ b₂) (t, y₀ + (t - s))) 1) s
    (0 < R₁ ↔ 0 < S₂₂ * b₁ - S₁₂ * b₂) ∧ (R₁ = 0 ↔ S₂₂ * b₁ - S₁₂ * b₂ = 0) ∧
      (R₁ < 0 ↔ S₂₂ * b₁ - S₁₂ * b₂ < 0) := by
  intro R₁
  have hR : R₁ = _ := oneCell_upper hS hm
  rw [hR]
  have : 0 < √S₂₂ := Real.sqrt_pos.2 hS
  have : 0 < √(α + b₁ * (s - y₀) + b₂ * y₀) := Real.sqrt_pos.2 hm
  exact div_pos_sign (by positivity)

end Navier.HangingFaceFluxSource.RT0Episode.ActionLedger.JunctionCount
