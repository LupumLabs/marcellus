import Navier.HangingFaceFlux.FrozenTrace.Flux
import Navier.HangingFaceFlux.RepairContract.RectangularSweep.Reflection.Streams

/-! The cell Green identity on one square for a globally `C¹` field and a globally `C¹` scalar,
with the divergence term (`cell_green_C1`). A `Square` carries the hypothesis `0 < side`.
Regularity off one line is not enough. The step field `(1, 0)` right of `x = 1/2` on
`C0 = [0,1]²` is `C¹` off that line with zero classical divergence there, and it violates the
identity against the scalar `1` (`cell_green_needs_smooth_field`). The step scalar is `C¹` off the
same line with zero classical gradient there, and it violates the identity against the constant
field `(1, 0)` (`cell_green_needs_smooth_scalar`). On the line no classical derivative exists;
Lean's `fderiv` is zero there, and the line is a null set. -/

open MeasureTheory Set Filter
open scoped Topology

namespace Navier.HangingFaceFlux.RepairContract.PhysicalRTk.Analytic

open FrozenTrace (Square gradient dot verticalIntegral horizontalIntegral)

noncomputable section

theorem continuous_planarDivergence {F : ℂ → ℂ} (hF : ContDiff ℝ 1 F) :
    Continuous (planarDivergence F) := by
  have h := hF.continuous_fderiv (by norm_num)
  unfold planarDivergence
  fun_prop

theorem continuous_gradient {φ : ℂ → ℝ} (hφ : ContDiff ℝ 1 φ) : Continuous (gradient φ) := by
  have h := hφ.continuous_fderiv (by norm_num)
  change Continuous
    (fun z => Complex.equivRealProdCLM.symm (fderiv ℝ φ z 1, fderiv ℝ φ z Complex.I))
  fun_prop

/-- Cell Green identity: for a square and globally `C¹` `F` and `φ`, `∫ ∇φ · F` over the cell is
the outward boundary work of `φ F` minus `∫ (div F) φ` over the cell. -/
theorem cell_green_C1 (s : Square) {F : ℂ → ℂ} (hF : ContDiff ℝ 1 F) {φ : ℂ → ℝ}
    (hφ : ContDiff ℝ 1 φ) :
    ∫ z in s.cell, dot (gradient φ z) (F z) =
      (verticalIntegral φ F s.right s.bottom s.top - verticalIntegral φ F s.left s.bottom s.top) +
      (horizontalIntegral φ F s.top s.left s.right -
        horizontalIntegral φ F s.bottom s.left s.right) -
      ∫ z in s.cell, planarDivergence F z * φ z := by
  have hG : ContDiff ℝ 1 (fun z => φ z • F z) := hφ.smul hF
  have hprod : ∀ z, planarDivergence (fun z => φ z • F z) z =
      dot (gradient φ z) (F z) + planarDivergence F z * φ z := by
    intro z
    simp only [planarDivergence, dot, gradient, fderiv_fun_smul (hφ.differentiable one_ne_zero z)
      (hF.differentiable one_ne_zero z), add_apply,
      smul_apply, ContinuousLinearMap.smulRight_apply, Complex.add_re,
      Complex.add_im, Complex.smul_re, Complex.smul_im, smul_eq_mul]
    ring
  have hx : s.left ≤ s.right := by unfold Square.right; linarith [s.side_pos]
  have hy : s.bottom ≤ s.top := by unfold Square.top; linarith [s.side_pos]
  have hbox := integral_planarDivergence_box (F := fun z => φ z • F z) hx hy isOpen_univ
    (subset_univ _) hG.contDiffOn
  have hdot : Continuous fun z => dot (gradient φ z) (F z) := by
    have hg := continuous_gradient hφ
    have hf := hF.continuous
    unfold dot
    fun_prop
  have i1 : IntegrableOn (fun z => dot (gradient φ z) (F z)) s.cell :=
    s.integrable_cell hdot.continuousOn
  have i2 : IntegrableOn (fun z => planarDivergence F z * φ z) s.cell :=
    s.integrable_cell ((continuous_planarDivergence hF).mul hφ.continuous).continuousOn
  have hsplit : ∫ z in s.cell, dot (gradient φ z) (F z) =
      (∫ z in s.cell, planarDivergence (fun z => φ z • F z) z) -
        ∫ z in s.cell, planarDivergence F z * φ z := by
    have i3 : IntegrableOn (planarDivergence fun z => φ z • F z) s.cell :=
      s.integrable_cell (continuous_planarDivergence hG).continuousOn
    have he : (fun z => dot (gradient φ z) (F z)) = fun z =>
        planarDivergence (fun z => φ z • F z) z - planarDivergence F z * φ z :=
      funext fun z => by rw [hprod]; ring
    rw [he, integral_sub i3 i2]
  rw [hsplit, setIntegral_congr_set s.cell_ae_closed]
  change (∫ z in Icc s.left s.right ×ℂ Icc s.bottom s.top, _) - _ = _
  rw [hbox]
  simp only [verticalIntegral, horizontalIntegral, Complex.smul_re, Complex.smul_im, smul_eq_mul]

/-! ### Controls -/

/-- The scalar step: `1` right of `x = 1/2`, `0` elsewhere. -/
def stepScalar (z : ℂ) : ℝ := if 1 / 2 < z.re then 1 else 0

/-- The field step: `(1, 0)` right of `x = 1/2`, `0` elsewhere. -/
def stepField (z : ℂ) : ℂ := if 1 / 2 < z.re then 1 else 0

private theorem isOpen_right : IsOpen {z : ℂ | 1 / 2 < z.re} :=
  isOpen_lt continuous_const Complex.continuous_re

private theorem isOpen_left : IsOpen {z : ℂ | z.re < 1 / 2} :=
  isOpen_lt Complex.continuous_re continuous_const

private theorem fderiv_step {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {g : ℂ → E}
    {a b : E} (hab : a ≠ b) (hg : ∀ z, g z = if 1 / 2 < z.re then a else b) (z : ℂ) :
    fderiv ℝ g z = 0 := by
  rcases lt_trichotomy z.re (1 / 2) with h | h | h
  · have he : g =ᶠ[𝓝 z] fun _ => b := by
      filter_upwards [isOpen_left.mem_nhds h] with w hw
      rw [hg, if_neg (not_lt.mpr (le_of_lt hw))]
    rw [he.fderiv_eq, fderiv_const_apply]
  · apply fderiv_zero_of_not_differentiableAt
    intro hd
    have hc := hd.continuousAt
    have h0 : Tendsto (fun n : ℕ => (((1 / ((n : ℝ) + 1)) : ℝ) : ℂ)) atTop (𝓝 0) := by
      have := (Complex.continuous_ofReal.tendsto 0).comp tendsto_one_div_add_atTop_nhds_zero_nat
      rw [Complex.ofReal_zero] at this
      exact this
    have hs : Tendsto (fun n : ℕ => z + (((1 / ((n : ℝ) + 1)) : ℝ) : ℂ)) atTop (𝓝 z) := by
      simpa using (tendsto_const_nhds (x := z)).add h0
    have hlim := hc.tendsto.comp hs
    have hval : (g ∘ fun n : ℕ => z + (((1 / ((n : ℝ) + 1)) : ℝ) : ℂ)) = fun _ => a := by
      funext n
      have hp : (0 : ℝ) < 1 / ((n : ℝ) + 1) := by positivity
      simp only [Function.comp, hg, Complex.add_re, Complex.ofReal_re, h]
      rw [if_pos (by linarith)]
    rw [hval] at hlim
    have hgz : g z = b := by rw [hg, if_neg (by rw [h]; exact lt_irrefl _)]
    exact hab (hgz ▸ tendsto_nhds_unique tendsto_const_nhds hlim)
  · have he : g =ᶠ[𝓝 z] fun _ => a := by
      filter_upwards [isOpen_right.mem_nhds h] with w hw
      rw [hg, if_pos hw]
    rw [he.fderiv_eq, fderiv_const_apply]

private theorem contDiffAt_step {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {g : ℂ → E}
    {a b : E} (hg : ∀ z, g z = if 1 / 2 < z.re then a else b) {z : ℂ} (hz : z.re ≠ 1 / 2) :
    ContDiffAt ℝ 1 g z := by
  rcases lt_or_gt_of_ne hz with h | h
  · refine ContDiffAt.congr_of_eventuallyEq (contDiffAt_const (c := b)) ?_
    filter_upwards [isOpen_left.mem_nhds h] with w hw
    rw [hg, if_neg (not_lt.mpr (le_of_lt hw))]
  · refine ContDiffAt.congr_of_eventuallyEq (contDiffAt_const (c := a)) ?_
    filter_upwards [isOpen_right.mem_nhds h] with w hw
    rw [hg, if_pos hw]

private theorem c0 : RectangularSweep.Reflection.square 0 = ⟨0, 0, 1, by norm_num⟩ := rfl

/-- Control for `cell_green_C1`: a field that is `C¹` only off a line fails it. Off `x = 1/2`
the step field on `C0` is `C¹` with zero classical divergence, yet with `φ = 1` the left side is
`0` and the right side is `1`. -/
theorem cell_green_needs_smooth_field :
    (∀ z : ℂ, z.re ≠ 1 / 2 → ContDiffAt ℝ 1 stepField z ∧ planarDivergence stepField z = 0) ∧
      let s := RectangularSweep.Reflection.square 0
      (∫ z in s.cell, dot (gradient (fun _ => (1 : ℝ)) z) (stepField z)) ≠
        (verticalIntegral (fun _ => 1) stepField s.right s.bottom s.top -
          verticalIntegral (fun _ => 1) stepField s.left s.bottom s.top) +
        (horizontalIntegral (fun _ => 1) stepField s.top s.left s.right -
          horizontalIntegral (fun _ => 1) stepField s.bottom s.left s.right) -
        ∫ z in s.cell, planarDivergence stepField z * 1 := by
  have hg : ∀ z, stepField z = if 1 / 2 < z.re then 1 else 0 := fun _ => rfl
  have hdiv : ∀ z, planarDivergence stepField z = 0 := by
    intro z
    simp [planarDivergence, fderiv_step one_ne_zero hg z]
  refine ⟨fun z hz => ⟨contDiffAt_step hg hz, hdiv z⟩, ?_⟩
  simp only [c0, Square.right, Square.top, hdiv, zero_mul, integral_zero, sub_zero]
  have hgrad : ∀ z, gradient (fun _ : ℂ => (1 : ℝ)) z = 0 := by
    intro z; apply Complex.ext <;> simp [gradient]
  simp only [hgrad, dot, Complex.zero_re, Complex.zero_im, zero_mul, add_zero, integral_zero,
    verticalIntegral, horizontalIntegral, stepField, one_mul]
  have h1 : (∫ y in (0 : ℝ)..0 + 1,
      (if (1 : ℝ) / 2 < (⟨0 + 1, y⟩ : ℂ).re then (1 : ℂ) else 0).re) = 1 := by
    simp only [show (1 : ℝ) / 2 < 0 + 1 by norm_num, if_true, Complex.one_re]
    simp
  have h0 : (∫ y in (0 : ℝ)..0 + 1,
      (if (1 : ℝ) / 2 < (⟨0, y⟩ : ℂ).re then (1 : ℂ) else 0).re) = 0 := by
    simp only [show ¬ ((1 : ℝ) / 2 < 0) by norm_num, if_false, Complex.zero_re]
    simp
  rw [h1, h0]
  norm_num

/-- Control for `cell_green_C1`: a scalar that is `C¹` only off a line fails it. Off `x = 1/2` the
step scalar is `C¹` with zero classical gradient, so against the constant field `(1, 0)` on `C0`
the left side is `0`, while the right side is `1`. -/
theorem cell_green_needs_smooth_scalar :
    (∀ z : ℂ, z.re ≠ 1 / 2 → ContDiffAt ℝ 1 stepScalar z ∧ gradient stepScalar z = 0) ∧
      let s := RectangularSweep.Reflection.square 0
      (∫ z in s.cell, dot (gradient stepScalar z) 1) ≠
        (verticalIntegral stepScalar (fun _ => 1) s.right s.bottom s.top -
          verticalIntegral stepScalar (fun _ => 1) s.left s.bottom s.top) +
        (horizontalIntegral stepScalar (fun _ => 1) s.top s.left s.right -
          horizontalIntegral stepScalar (fun _ => 1) s.bottom s.left s.right) -
        ∫ z in s.cell, planarDivergence (fun _ => (1 : ℂ)) z * stepScalar z := by
  have hg : ∀ z, stepScalar z = if 1 / 2 < z.re then 1 else 0 := fun _ => rfl
  have hgrad : ∀ z, gradient stepScalar z = 0 := by
    intro z
    apply Complex.ext <;> simp [gradient, fderiv_step one_ne_zero hg z]
  refine ⟨fun z hz => ⟨contDiffAt_step hg hz, hgrad z⟩, ?_⟩
  have hdiv : ∀ z, planarDivergence (fun _ : ℂ => (1 : ℂ)) z = 0 := by
    intro z; simp [planarDivergence]
  simp only [c0, Square.right, Square.top, hdiv, zero_mul, integral_zero, sub_zero, hgrad, dot,
    Complex.zero_re, Complex.zero_im, zero_mul, add_zero, verticalIntegral, horizontalIntegral,
    Complex.one_re, Complex.one_im, mul_one, mul_zero, stepScalar]
  simp only [show (1 : ℝ) / 2 < 0 + 1 by norm_num, show ¬ ((1 : ℝ) / 2 < 0) by norm_num,
    if_true, if_false]
  simp

end

end Navier.HangingFaceFlux.RepairContract.PhysicalRTk.Analytic
