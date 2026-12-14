import Navier.HangingFaceFlux.MeshOrthogonality
import Navier.HangingFaceFluxSource.CubicReconstruction

/-! One rectangular Q3 cell with a symmetric potential mode and streamfunction. -/

namespace Navier.HangingFaceFluxSource.MidpointPairing

open InnerProductSpace MeasureTheory Navier.HangingFaceFlux Set
noncomputable section

def grid : RectGrid 0 0 where
  x := ![-3, 3]
  y := ![-2, 2]
  x_strict := Fin.strictMono_iff_lt_succ.mpr (by
    intro i
    fin_cases i
    norm_num)
  y_strict := Fin.strictMono_iff_lt_succ.mpr (by
    intro i
    fin_cases i
    norm_num)

theorem grid_domain : grid.domain = Ioo (-3) 3 ×ℂ Ioo (-2) 2 := rfl

theorem grid_closedDomain : grid.closedDomain = Icc (-3) 3 ×ℂ Icc (-2) 2 := rfl

private theorem on_boundary {z : ℂ} (hz : z ∈ grid.closedDomain) (outside : z ∉ grid.domain) :
    z.re = -3 ∨ z.re = 3 ∨ z.im = -2 ∨ z.im = 2 := by
  rw [grid_closedDomain] at hz
  by_contra interior
  push Not at interior
  apply outside
  rw [grid_domain]
  exact ⟨⟨lt_of_le_of_ne hz.1.1 interior.1.symm, lt_of_le_of_ne hz.1.2 interior.2.1⟩,
    ⟨lt_of_le_of_ne hz.2.1 interior.2.2.1.symm, lt_of_le_of_ne hz.2.2 interior.2.2.2⟩⟩

def pressure (z : ℂ) : ℝ := (z ^ 3).re

theorem pressure_eq (z : ℂ) : pressure z = z.re ^ 3 - 3 * z.re * z.im ^ 2 := by
  simp only [pressure, pow_succ, pow_zero, one_mul, Complex.mul_re, Complex.mul_im]
  ring

private theorem pressure_eq_lift : pressure = CubicReconstruction.potential :=
  funext fun z => (pressure_eq z).trans (CubicReconstruction.potential_eq z).symm

theorem pressure_harmonic {s : Set ℂ} : HarmonicOnNhd pressure s := by
  intro z _
  have ident : AnalyticAt ℂ (fun w : ℂ => w) z := analyticAt_id
  exact (ident.pow 3).harmonicAt_re

def coefficientDivisor : ℝ := 4294967296

/-- Lift the prescribed trace and add the single free symmetric Q3 mode. -/
def potential (a : ℝ) (z : ℂ) : ℝ :=
  CubicReconstruction.potential z +
    (a / coefficientDivisor) * z.re * (9 - z.re ^ 2) * (4 - z.im ^ 2)

/-- The constant streamfunction gauge has no effect on the cell flux. -/
def streamfunction (b c d : ℝ) (z : ℂ) : ℝ :=
  (b * z.im + c * z.re ^ 2 * z.im + d * z.im ^ 3) / coefficientDivisor

def flux (b c d : ℝ) (z : ℂ) : ℂ :=
  ⟨(b + c * z.re ^ 2 + 3 * d * z.im ^ 2) / coefficientDivisor,
    -(2 * c * z.re * z.im) / coefficientDivisor⟩

private theorem potential_contDiff {n : WithTop ℕ∞} (a : ℝ) :
    ContDiff ℝ n (potential a) := by
  unfold potential
  exact CubicReconstruction.potential_contDiff.add
    (((contDiff_const.mul Complex.reCLM.contDiff).mul
      (contDiff_const.sub (Complex.reCLM.contDiff.pow 2))).mul
      (contDiff_const.sub (Complex.imCLM.contDiff.pow 2)))

private theorem flux_eq_trial (b c d : ℝ) :
    flux b c d = fun z =>
      CubicReconstruction.trialFlux (c / coefficientDivisor) (3 * d / coefficientDivisor) z +
        (b / coefficientDivisor : ℝ) := by
  funext z
  apply Complex.ext <;>
    simp only [flux, CubicReconstruction.trialFlux, Complex.add_re, Complex.add_im,
      Complex.ofReal_re, Complex.ofReal_im] <;> ring

theorem flux_contDiff {n : WithTop ℕ∞} (b c d : ℝ) : ContDiff ℝ n (flux b c d) := by
  rw [flux_eq_trial]
  exact (CubicReconstruction.trialFlux_contDiff _ _).add contDiff_const

theorem flux_eq_curl (b c d : ℝ) (z : ℂ) :
    flux b c d z =
      ⟨fderiv ℝ (streamfunction b c d) z Complex.I, -fderiv ℝ (streamfunction b c d) z 1⟩ := by
  have expression :
      streamfunction b c d = fun w : ℂ =>
        (b * Complex.imCLM w + c * (Complex.reCLM w ^ 2) * Complex.imCLM w +
          d * Complex.imCLM w ^ 3) * coefficientDivisor⁻¹ := by
    funext w
    rw [streamfunction, div_eq_mul_inv]
    rfl
  have dx := Complex.reCLM.hasFDerivAt (x := z)
  have dy := Complex.imCLM.hasFDerivAt (x := z)
  have derivative := (((dy.const_mul b).add (((dx.pow 2).const_mul c).mul dy)).add
    ((dy.pow 3).const_mul d)).mul_const coefficientDivisor⁻¹
  rw [expression]
  simp only [show fderiv ℝ (fun w : ℂ =>
    (b * Complex.imCLM w + c * (Complex.reCLM w ^ 2) * Complex.imCLM w +
      d * Complex.imCLM w ^ 3) * coefficientDivisor⁻¹) z = _ from derivative.fderiv]
  apply Complex.ext <;>
    (norm_num [flux, add_apply, smul_apply, smul_eq_mul, div_eq_mul_inv]; ring)

theorem flux_divergence (b c d : ℝ) (z : ℂ) : planarDivergence (flux b c d) z = 0 := by
  rw [flux_eq_trial, planarDivergence, fderiv_add_const]
  exact CubicReconstruction.trialFlux_divergence _ _ z

theorem potential_flux (a : ℝ) (z : ℂ) :
    physicalFlux 1 (potential a) z =
      ⟨-3 * z.re ^ 2 + 3 * z.im ^ 2 -
         a / coefficientDivisor * (9 - 3 * z.re ^ 2) * (4 - z.im ^ 2),
        6 * z.re * z.im +
          2 * (a / coefficientDivisor) * z.re * (9 - z.re ^ 2) * z.im⟩ := by
  let perturbation := fun w : ℂ =>
    (a / coefficientDivisor) * Complex.reCLM w *
      (9 - Complex.reCLM w ^ 2) * (4 - Complex.imCLM w ^ 2)
  have dx := Complex.reCLM.hasFDerivAt (x := z)
  have dy := Complex.imCLM.hasFDerivAt (x := z)
  have derivative := ((dx.const_mul (a / coefficientDivisor)).mul ((dx.pow 2).const_sub 9)).mul
    ((dy.pow 2).const_sub 4)
  have ha : DifferentiableAt ℝ perturbation z := derivative.differentiableAt
  have liftDifferentiable : DifferentiableAt ℝ CubicReconstruction.potential z :=
    ((CubicReconstruction.potential_contDiff (n := 1)).differentiable one_ne_zero) z
  have liftFlux := congrFun CubicReconstruction.potential_flux z
  simp only [physicalFlux, horizontalFlux] at liftFlux
  have liftX := congrArg Complex.re liftFlux
  have liftY := congrArg Complex.im liftFlux
  dsimp only at liftX liftY
  apply Complex.ext <;>
    change -1 * (fderiv ℝ (fun w => CubicReconstruction.potential w + perturbation w) z) _ = _ <;>
    rw [fderiv_fun_add liftDifferentiable ha, add_apply, mul_add] <;>
    (first | rw [liftX] | rw [liftY]) <;>
    simp only [show fderiv ℝ perturbation z = _ from derivative.fderiv] <;>
    (norm_num [add_apply, smul_apply, neg_apply, smul_eq_mul, CubicReconstruction.trialFlux]; ring)

def reconstruction (a b c d : ℝ) : RectReconstruction grid (fun _ => 0) pressure where
  potential := fun _ => potential a
  flux := fun _ => flux b c d
  cell_smooth _ := ⟨univ, isOpen_univ, subset_univ _, (potential_contDiff a).contDiffOn,
    (flux_contDiff b c d).contDiffOn⟩
  outer_trace cell z hz outside := by
    have side := on_boundary (grid.closedCell_subset_closedDomain cell hz) outside
    rw [pressure_eq_lift]
    rcases side with h | h | h | h <;> norm_num [potential, h]
  vertical_trace _ _ _ _ := ⟨rfl, rfl⟩
  horizontal_trace _ _ _ _ := ⟨rfl, rfl⟩
  cell_divergence _ z _ := flux_divergence b c d z

def solution : RectExactPressure grid 1 (fun _ => 0) pressure pressure where
  smooth := ⟨univ, isOpen_univ, subset_univ _, by
    rw [pressure_eq_lift]
    exact CubicReconstruction.potential_contDiff.contDiffOn⟩
  outer_trace _ _ := rfl
  divergence z _ := by
    rw [pressure_eq_lift, CubicReconstruction.potential_flux, planarDivergence]
    exact CubicReconstruction.trialFlux_divergence _ _ z

theorem conforming_ae (a b c d : ℝ) :
    ⇑((reconstruction a b c d).conformingLp 1) =ᵐ[volume.restrict grid.domain]
      physicalFlux 1 (potential a) :=
  ((reconstruction a b c d).conformingLp_ae 1).trans (grid.assemble_const_ae _)

theorem equilibrated_ae (a b c d : ℝ) :
    ⇑(reconstruction a b c d).equilibratedLp =ᵐ[volume.restrict grid.domain] flux b c d :=
  (reconstruction a b c d).equilibratedLp_ae.trans (grid.assemble_const_ae _)

/-- Horizontal coordinate of the midpoint of the two decoded solver fluxes. -/
def midpointPolynomial (a b c d : ℝ) (z : ℂ) : ℝ :=
  (b - 36 * a) / (2 * coefficientDivisor) +
  (c - 3 * coefficientDivisor + 12 * a) / (2 * coefficientDivisor) * z.re ^ 2 +
  (3 * d + 3 * coefficientDivisor + 9 * a) / (2 * coefficientDivisor) * z.im ^ 2 +
  (-3 * a) / (2 * coefficientDivisor) * (z.re ^ 2 * z.im ^ 2)

theorem midpoint_real_ae (a b c d : ℝ) :
    (fun z => (fluxMidpoint ((reconstruction a b c d).conformingLp 1)
      (reconstruction a b c d).equilibratedLp z).re) =ᵐ[volume.restrict grid.domain]
      midpointPolynomial a b c d := by
  let recon := reconstruction a b c d
  unfold fluxMidpoint
  filter_upwards [Lp.coeFn_smul (1 / 2 : ℝ) (recon.conformingLp 1 + recon.equilibratedLp),
    Lp.coeFn_add (recon.conformingLp 1) recon.equilibratedLp,
    conforming_ae a b c d, equilibrated_ae a b c d] with z hsmul hadd hc hq
  simp only [Pi.smul_apply, Pi.add_apply] at hsmul hadd
  change (((1 / 2 : ℝ) • (recon.conformingLp 1 + recon.equilibratedLp)) z).re = _
  rw [hsmul, hadd, hc, hq, potential_flux]
  simp only [Complex.smul_re, Complex.add_re, smul_eq_mul, flux, midpointPolynomial,
    coefficientDivisor]
  ring

theorem contains_support {h : ℝ} (hmax : h ≤ 1) :
    upperDiskCollar h (h / 2) ∪ upperRowBox h ⊆ grid.domain := by
  intro z hz
  rw [grid_domain]
  change (-3 < z.re ∧ z.re < 3) ∧ (-2 < z.im ∧ z.im < 2)
  rcases hz with ⟨y, hy, hball⟩ | hrow
  · have distBound : ‖z - (⟨0, y⟩ : ℂ)‖ ≤ h / 2 := by
      simpa only [Metric.mem_closedBall, dist_eq_norm] using hball
    have xBound : |z.re| ≤ h / 2 := by
      simpa using (Complex.abs_re_le_norm (z - ⟨0, y⟩)).trans distBound
    have yBound : |z.im - y| ≤ h / 2 := (Complex.abs_im_le_norm _).trans distBound
    obtain ⟨left, right⟩ := abs_le.mp xBound
    obtain ⟨below, above⟩ := abs_le.mp yBound
    exact ⟨⟨by linarith only [left, hmax], by linarith only [right, hmax]⟩,
      ⟨by linarith only [below, hy.1, hmax], by linarith only [above, hy.2, hmax]⟩⟩
  · exact ⟨⟨by linarith only [hrow.1.1, hmax], by linarith only [hrow.1.2, hmax]⟩,
      ⟨by linarith only [hrow.2.1, hmax], by linarith only [hrow.2.2, hmax]⟩⟩

end

end Navier.HangingFaceFluxSource.MidpointPairing
