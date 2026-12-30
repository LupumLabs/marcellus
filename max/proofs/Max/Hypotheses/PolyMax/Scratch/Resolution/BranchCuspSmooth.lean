import Max.Hypotheses.PolyMax.Scratch.Resolution.BranchChartCount
import Mathlib.Analysis.Calculus.InverseFunctionTheorem.ContDiff

/-! # Analyticity of the controlled line lift

The derivative of the forward coordinates remains invertible throughout
the chart, even at singularities of the original field. This proves real
analyticity of the lifted path and its scalar residual on a neighbourhood
of every height in the comparison interval, including both endpoints.
-/

namespace Max.Hypotheses.PolyMax.Scratch.Resolution.BranchCuspSmooth

open Electrostatics Conditioned SplitScale BranchCone BranchChartPlane BranchChartMap
open BranchChartLine Filter Topology Metric
open scoped RealInnerProductSpace ContDiff

set_option autoImplicit false
noncomputable section

variable {n L M : ℕ} [NeZero n] {p : Fin n → Space} {q : Fin n → ℝ}
variable {x y e : Space} {t : ℝ}

variable (c : Param p q x e L M)

/-- Derivative of the chart at an arbitrary observation. -/
def linear (y : Space) := along e + c.B.comp (fderiv ℝ (field p q) y)

theorem linear_at (off : ∀ i, y ≠ p i) :
    HasFDerivAt c.P (linear c y) y := by
  have line := (along e).hasFDerivAt.comp y ((hasFDerivAt_id (𝕜 := ℝ) y).sub_const x)
  have fld := c.B.hasFDerivAt.comp y (analyticAt_field off q).differentiableAt.hasFDerivAt
  rw [c.coe]
  exact line.add fld

theorem difference (y v : Space) : v - linear c y v =
    c.B (fderiv ℝ (field p q) x v - fderiv ℝ (field p q) y v) := by
  rw [map_sub,c.inv.left,perp]
  change v - (⟪e,v⟫ • e + _) = _
  abel

theorem change (hy : dist x y ≤ reach p x M) (v : Space) :
    (2:ℝ)^M * ‖v - linear c y v‖ ≤ 2^L * ‖v‖ / 4 := by
  rw [difference]
  apply le_of_mul_le_mul_left _ (slope_pos c.live c.root.1)
  rw [mul_left_comm]
  apply (mul_le_mul_of_nonneg_left (c.inv.bound _) (by positivity : (0:ℝ) ≤ 2^M)).trans
  rw [mul_left_comm]
  apply (mul_le_mul_of_nonneg_left (BranchShift.change c.live c.root.1 hy v)
    (by positivity : (0:ℝ) ≤ 2^L)).trans_eq
  ring

theorem lower (hy : dist x y ≤ reach p x M) (v : Space) : ‖v‖ ≤ 2 * ‖linear c y v‖ := by
  have le := (change c hy v).trans (div_le_div_of_nonneg_right
    (mul_le_mul_of_nonneg_right (pow_le_pow_right₀ (by norm_num) c.le) (norm_nonneg _))
    (by norm_num))
  rw [mul_div_assoc] at le
  have bound := le_of_mul_le_mul_left le (by positivity : (0:ℝ) < 2^M)
  linarith only [bound,norm_le_norm_sub_add v (linear c y v),norm_nonneg v]

theorem away (ht : t • e ∈ c.P.target) : ∀ i, path c t ≠ p i :=
  off_near c.root.1 (show dist x (path c t) ≤ 2 * reach p x M by
    linarith only [inside c ht,reach_pos c.root.1 M])

theorem open_target (ht : t • e ∈ c.P.target) : ∀ᶠ u in 𝓝 t, u • e ∈ c.P.target :=
  (continuous_id.smul continuous_const).continuousAt (c.P.open_target.mem_nhds ht)

theorem smooth (ht : t • e ∈ c.P.target) : AnalyticAt ℝ (path c) t := by
  let D := linear c (path c t)
  have ker : D.toLinearMap.ker = ⊥ := by
    rw [LinearMap.ker_eq_bot']
    intro v hv
    change linear c (path c t) v = 0 at hv
    have le := lower c (inside c ht).le v
    rw [hv,norm_zero,mul_zero] at le
    exact norm_le_zero_iff.mp le
  let A := ContinuousLinearEquiv.ofBijective D ker (LinearMap.range_eq_top.mpr
    (LinearMap.injective_iff_surjective.mp (LinearMap.ker_eq_bot.mp ker)))
  have cd : ContDiffAt ℝ ω c.P (path c t) := by
    have fld : ContDiffAt ℝ ω (field p q) (path c t) := (analyticAt_field (away c ht) q).contDiffAt
    rw [c.coe]
    change ContDiffAt ℝ ω (fun y => along e (y-x) + c.B (field p q y)) _
    exact ((along e).contDiff.contDiffAt.comp _ (contDiffAt_id.sub contDiffAt_const)).add
      (c.B.contDiff.contDiffAt.comp _ fld)
  have back := c.P.contDiffAt_symm (f₀' := A) ht (linear_at c (away c ht)) cd
  have line : ContDiffAt ℝ ω (fun u : ℝ => u • e) t := contDiffAt_id.smul contDiffAt_const
  exact (back.comp t line).analyticAt

theorem scalar (ht : t • e ∈ c.P.target) : AnalyticAt ℝ (residual c) t := by
  have proj : AnalyticAt ℝ (innerSL ℝ e) (field p q (path c t)) :=
    (innerSL ℝ e).contDiff.contDiffAt.analyticAt
  exact (proj.comp (analyticAt_field (away c ht) q)).comp (smooth c ht)

end
end Max.Hypotheses.PolyMax.Scratch.Resolution.BranchCuspSmooth
