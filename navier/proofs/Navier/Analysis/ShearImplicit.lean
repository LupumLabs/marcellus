import Navier.Analysis.ShearPropagation
import Mathlib.Analysis.Calculus.ImplicitContDiff
import Mathlib.Analysis.InnerProductSpace.Calculus

/-!
# Smooth dependence on the clock and signed amplitude

Use the weighted maximum norm only for inversion of the partial derivative.
The implicit equation and its local uniqueness are in the original variables.
-/

namespace Navier.Shear.Nonlinear

open Filter
open scoped ContDiff Topology

set_option autoImplicit false
noncomputable section

variable {X H : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
  [NormedAddCommGroup H] [InnerProductSpace ℝ H]

private theorem invertible_sub [CompleteSpace X] (E : X ≃L[ℝ] X)
    {g : X → X} {D : X →L[ℝ] X} {x : X} (hd : HasFDerivAt g D x)
    (hb : ∀ᶠ y in 𝓝 x, ‖E (g y - g x)‖ ≤ 0.95 * ‖E (y - x)‖) :
    (ContinuousLinearMap.id ℝ X - D).IsInvertible := by
  let T := E.toContinuousLinearMap ∘L D ∘L E.symm.toContinuousLinearMap
  have dh : HasFDerivAt (fun u => E (g (E.symm u))) T (E x) := by
    have h : HasFDerivAt g D (E.symm (E x)) := by simpa
    exact E.hasFDerivAt.comp _ (h.comp _ E.symm.hasFDerivAt)
  have hT : ‖T‖ ≤ 0.95 := by
    apply dh.le_of_lip' (by norm_num)
    have h : Tendsto E.symm (𝓝 (E x)) (𝓝 x) := by
      simpa using E.symm.continuous.continuousAt (x := E x) |>.tendsto
    filter_upwards [h.eventually hb] with u hu
    simpa [map_sub] using hu
  let U := ContinuousLinearEquiv.ofUnit
    (Units.oneSub T (hT.trans_lt (by norm_num)))
  refine ⟨(E.trans U).trans E.symm, ?_⟩
  ext y
  change E.symm (E y - E (D (E.symm (E y)))) = y - D y
  simp

private theorem smooth_fixed [CompleteSpace X] {p : ℝ × ℝ} {x : X}
    (G : (ℝ × ℝ) × X → X) (E : X ≃L[ℝ] X)
    (hs : ContDiffAt ℝ ∞ G (p, x)) (hx : G (p, x) = x)
    (hb : ∀ᶠ y in 𝓝 x, ‖E (G (p, y) - G (p, x))‖ ≤ 0.95 * ‖E (y - x)‖) :
    ∃ f : ℝ × ℝ → X, f p = x ∧ ContDiffAt ℝ ∞ f p ∧
      (∀ᶠ q in 𝓝 p, G (q, f q) = f q) ∧
      ∀ᶠ u in 𝓝 (p, x), G u = u.2 → u.2 = f u.1 := by
  let F := fun u : (ℝ × ℝ) × X => u.2 - G u
  have hF : ContDiffAt ℝ ∞ F (p, x) := contDiffAt_snd.sub hs
  have h0 : F (p, x) = 0 := sub_eq_zero.mpr hx.symm
  have hd := (hs.differentiableAt (by simp)).hasFDerivAt
  have hi : (fderiv ℝ F (p, x) ∘L .inr ℝ (ℝ × ℝ) X).IsInvertible := by
    rw [show fderiv ℝ F (p, x) = _ from (hasFDerivAt_snd.sub hd).fderiv]
    exact invertible_sub E (hd.comp x (hasFDerivAt_prodMk_right p x)) hb
  have hn : (∞ : ℕ∞ω) ≠ 0 := by simp
  refine ⟨_, hF.implicitFunction_apply_self hn hi, hF.contDiffAt_implicitFunction hn hi, ?_, ?_⟩
  · filter_upwards [hF.eventually_apply_implicitFunction hn hi] with q hq
    exact (sub_eq_zero.mp (hq.trans h0)).symm
  · filter_upwards [hF.eventually_apply_eq_iff_implicitFunction hn hi] with u hu
    exact fun h => (hu.mp ((sub_eq_zero.mpr h.symm).trans h0.symm)).symm

variable (P : Propagation X H) (B A : X →ₗ[ℝ] X →ₗ[ℝ] X) (L R : X →L[ℝ] X)

/-- Step on the fixed time interval, with clock ratio and signed amplitude. -/
def clockStep (p : ℝ × ℝ) (z : X × X) : X × X :=
  (P.launch z.2 + (p.1 - 1) • L z.1 + (p.1 * p.2) • B z.1 z.1,
   P.p + (p.1 - 1) • R z.2 + (p.1 * p.2) • A z.1 z.2)

private theorem smooth_step
    (hB : ∀ x y, ‖B x y‖ ≤ 18 * ‖x‖ * ‖y‖)
    (hA : ∀ x y, ‖A x y‖ ≤ 36 * ‖x‖ * ‖y‖)
    {z : X × X} (ht : 1 ≤ ‖P.trace z.2‖) (p : ℝ × ℝ) :
    ContDiffAt ℝ ∞ (fun u : (ℝ × ℝ) × X × X => clockStep P B A L R u.1 u.2) (p, z) := by
  let tr := P.trace.mkContinuous 1 (fun x => by simpa using P.trace_le x)
  let fr := P.free.mkContinuous 18 P.free_le
  let b := B.mkContinuous₂ 18 hB
  let a := A.mkContinuous₂ 36 hA
  have hn : tr z.2 ≠ 0 := norm_pos_iff.mp (lt_of_lt_of_le (by norm_num) ht)
  have hh : ‖tr z.2‖ ≠ 0 := norm_ne_zero_iff.mpr hn
  have hs : ContDiffAt ℝ ∞ (fun u : (ℝ × ℝ) × X × X => tr u.2.2) (p, z) := by fun_prop
  have hnorm := hs.norm ℝ hn
  change ContDiffAt ℝ ∞ (fun u : (ℝ × ℝ) × X × X =>
    (‖tr u.2.2‖⁻¹ • fr u.2.2 + (u.1.1 - 1) • L u.2.1 + (u.1.1 * u.1.2) • b u.2.1 u.2.1,
     P.p + (u.1.1 - 1) • R u.2.2 + (u.1.1 * u.1.2) • a u.2.1 u.2.2)) (p, z)
  fun_prop (disch := assumption)

theorem Propagation.launch_change {x y : X} (ht : 1 ≤ ‖P.trace x‖) (hf : ‖P.free x‖ ≤ 200)
    (hy : 0.99 ≤ ‖P.trace y‖) :
    ‖P.launch y - P.launch x‖ ≤ 225 * ‖y - x‖ := by
  have dist := P.trace_le (x - y)
  rw [map_sub, norm_sub_rev x] at dist
  have ne := (abs_norm_sub_norm_le _ _).trans dist
  have size : ‖P.launch x‖ ≤ 200 := by
    rw [Propagation.launch, norm_smul, Real.norm_eq_abs, abs_of_nonneg (by positivity),
      inv_mul_le_iff₀ (by linarith only [ht] : 0 < ‖P.trace x‖)]
    linarith only [hf, ht]
  have cancel (v : X) (hv : 0 < ‖P.trace v‖) : ‖P.trace v‖ • P.launch v = P.free v := by
    rw [Propagation.launch, smul_inv_smul₀ hv.ne']
  have eq : ‖P.trace y‖ • (P.launch y - P.launch x) =
      P.free (y-x) + (‖P.trace x‖ - ‖P.trace y‖) • P.launch x := by
    rw [smul_sub, map_sub, sub_smul, cancel x (by linarith only [ht]),
      cancel y (by linarith only [hy]), sub_add_sub_cancel]
  apply le_of_mul_le_mul_left _ (by linarith only [hy] : 0 < ‖P.trace y‖)
  nth_rw 1 [← Real.norm_of_nonneg (norm_nonneg (P.trace y))]
  rw [← norm_smul, eq]
  refine (norm_add_le _ _).trans ?_
  rw [norm_smul, Real.norm_eq_abs]
  linarith only [mul_le_mul ne size (norm_nonneg _) (norm_nonneg _), P.free_le (y-x),
    mul_le_mul_of_nonneg_right hy (norm_nonneg (y-x)), norm_nonneg (y-x)]

private def scaleAdjoint : (X × X) ≃L[ℝ] (X × X) :=
  (ContinuousLinearEquiv.refl ℝ X).prodCongr
    (ContinuousLinearEquiv.smulLeft (Units.mk0 (250 : ℝ) (by norm_num)))

private theorem scaleAdjoint_norm (y : X × X) :
    ‖scaleAdjoint y‖ = max ‖y.1‖ (250 * ‖y.2‖) := by
  change max ‖y.1‖ ‖(250 : ℝ) • y.2‖ = _
  rw [norm_smul, Real.norm_of_nonneg (by norm_num : (0:ℝ) ≤ 250)]

private theorem increment (T : X →ₗ[ℝ] X →ₗ[ℝ] X)
    {b ε M r s : ℝ} (hb : 0 ≤ b) (he : |ε| ≤ 0.00000129)
    (h : ∀ x y, ‖T x y‖ ≤ b * ‖x‖ * ‖y‖)
    {x y x₀ y₀ : X} (hx : ‖x‖ ≤ 251) (hy : ‖y₀‖ ≤ M)
    (hr : ‖x - x₀‖ ≤ r) (hs : ‖y - y₀‖ ≤ s) :
    ‖ε • T x y - ε • T x₀ y₀‖ ≤ 0.00000129 * (b * 251 * s + b * r * M) := by
  have e : T x y - T x₀ y₀ = T x (y - y₀) + T (x - x₀) y₀ := by
    rw [map_sub, map_sub, LinearMap.sub_apply, sub_add_sub_cancel]
  rw [← smul_sub, norm_smul, Real.norm_eq_abs, e]
  refine mul_le_mul he ((norm_add_le _ _).trans
    (add_le_add ((h _ _).trans ?_) ((h _ _).trans ?_))) (norm_nonneg _) (by norm_num)
  · gcongr
  · have := (norm_nonneg _).trans hr
    gcongr

private theorem step_near
    (hB : ∀ x y, ‖B x y‖ ≤ 18 * ‖x‖ * ‖y‖)
    (hA : ∀ x y, ‖A x y‖ ≤ 36 * ‖x‖ * ‖y‖)
    {ε : ℝ} {z : X × X} (he : |ε| ≤ 0.00000129)
    (hw : ‖z.1‖ ≤ 250) (hp : ‖z.2‖ ≤ 12.4) (ht : 1 ≤ ‖P.trace z.2‖)
    (hf : ‖P.free z.2‖ ≤ 200) :
    ∀ᶠ y in 𝓝 z, ‖scaleAdjoint (clockStep P B A L R (1, ε) y -
      clockStep P B A L R (1, ε) z)‖ ≤ 0.95 * ‖scaleAdjoint (y - z)‖ := by
  filter_upwards [Metric.ball_mem_nhds z (by norm_num : (0:ℝ) < 0.01)] with y hy
  rw [Metric.mem_ball, dist_eq_norm] at hy
  have hx : ‖y.1 - z.1‖ ≤ 0.01 := (norm_fst_le (y - z)).trans hy.le
  have hψ : ‖y.2 - z.2‖ ≤ 0.01 := (norm_snd_le (y - z)).trans hy.le
  have h₁ : ‖y.1‖ ≤ 251 := by
    linarith only [hw, hx, (abs_le.mp (abs_norm_sub_norm_le y.1 z.1)).2]
  let d := ‖scaleAdjoint (y - z)‖
  have hd : 0 ≤ d := norm_nonneg _
  have hr : ‖y.1 - z.1‖ ≤ d := by
    unfold d
    rw [scaleAdjoint_norm]
    exact le_max_left _ _
  have hs : ‖y.2 - z.2‖ ≤ d / 250 := by
    unfold d
    rw [scaleAdjoint_norm, le_div_iff₀ (by norm_num), mul_comm]
    exact le_max_right _ _
  rw [scaleAdjoint_norm]
  simp only [clockStep, sub_self, zero_smul, add_zero, one_mul, Prod.fst_sub, Prod.snd_sub]
  apply max_le
  · rw [add_sub_add_comm]
    refine (norm_add_le _ _).trans ?_
    have dist := P.trace_le (y.2 - z.2)
    rw [map_sub] at dist
    have floor : 0.99 ≤ ‖P.trace y.2‖ := by
      linarith only [ht, hψ, dist, (abs_le.mp (abs_norm_sub_norm_le
        (P.trace y.2) (P.trace z.2))).1]
    linarith only [P.launch_change ht hf floor, hs, hd,
      increment B (by norm_num) he hB h₁ hw hr hr]
  · rw [add_sub_add_left_eq_sub]
    linarith only [hd, increment A (by norm_num) he hA h₁ hp hr hs]

/-- Each fixed point in the indicated bounds lies on a locally unique smooth
branch in the clock ratio and signed amplitude, including at amplitude zero. -/
theorem clockBranch [CompleteSpace X]
    (hB : ∀ x y, ‖B x y‖ ≤ 18 * ‖x‖ * ‖y‖)
    (hA : ∀ x y, ‖A x y‖ ≤ 36 * ‖x‖ * ‖y‖)
    {ε : ℝ} {z : X × X} (he : |ε| ≤ 0.00000129)
    (hz : clockStep P B A L R (1, ε) z = z)
    (hw : ‖z.1‖ ≤ 250) (hp : ‖z.2‖ ≤ 12.4) (ht : 1 ≤ ‖P.trace z.2‖)
    (hf : ‖P.free z.2‖ ≤ 200) :
    ∃ f : ℝ × ℝ → X × X, f (1, ε) = z ∧ ContDiffAt ℝ ∞ f (1, ε) ∧
      (∀ᶠ q in 𝓝 ((1 : ℝ), ε), clockStep P B A L R q (f q) = f q) ∧
      ∀ᶠ u in 𝓝 (((1 : ℝ), ε), z), clockStep P B A L R u.1 u.2 = u.2 → u.2 = f u.1 :=
  smooth_fixed (fun u => clockStep P B A L R u.1 u.2) scaleAdjoint
    (smooth_step P B A L R hB hA ht (1, ε)) hz
    (step_near P B A L R hB hA he hw hp ht hf)

end
end Navier.Shear.Nonlinear

/-- info: 'Navier.Shear.Nonlinear.clockBranch' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Shear.Nonlinear.clockBranch
