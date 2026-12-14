import Mathlib.Analysis.Calculus.ContDiff.Polynomial
import Navier.HangingFaceFlux.RepairContract.DyadicProjection.Interval
import Navier.HangingFaceFlux.RepairContract.RectangularSweep.RT0Weak.Pairing
import Navier.HangingFaceFlux.RepairContract.RectangularSweep.WeakSpace.Primitive

/-! Interior tests and incomplete exterior moments can miss physical weak work. -/

open MeasureTheory Polynomial Set

namespace Navier.HangingFaceFlux.RepairContract.RectangularSweep.WeakSpace

open FrozenTrace (Square gradient dot)
open Reflection (V square)
open RT0Weak (gradientField gradientField_ae weakKernel weakKernel_iff)
open DyadicProjection (pairing pairing_self_pos)

noncomputable section

private def horizontal (p : ℝ[X]) (z : ℂ) : ℂ := (p.eval z.im : ℝ)

private theorem profile_smooth (p : ℝ[X]) : ContDiff ℝ 1 (fun z : ℂ => p.eval z.im) :=
  (show ContDiff ℝ 1 p.eval by
    simpa only [coe_aeval_eq_eval] using p.contDiff_aeval (𝕜 := ℝ) 1).comp Complex.imCLM.contDiff

private theorem horizontal_smooth (p : ℝ[X]) : ContDiff ℝ 1 (horizontal p) :=
  Complex.ofRealCLM.contDiff.comp (profile_smooth p)

private theorem horizontal_memLp (p : ℝ[X]) (i : Cell) :
    MemLp (horizontal p) 2 (volume.restrict (square i).cell) :=
  (memLp_two_iff_integrable_sq_norm (horizontal_smooth p).continuous.aestronglyMeasurable).2
    ((square i).integrable_cell ((horizontal_smooth p).continuous.norm.pow 2).continuousOn)

/-- An everywhere smooth horizontal flux, represented in the measured five-cell space. -/
def horizontalProfile (p : ℝ[X]) : Broken V :=
  WithLp.toLp 2 fun i => (horizontal_memLp p i).toLp (horizontal p)

private theorem cell_profile_pairing (p : ℝ[X]) (i : Cell) {φ : ℂ → ℝ} (hφ : ContDiff ℝ 1 φ) :
    let K := square i
    inner ℝ (gradientField φ hφ i) (horizontalProfile p i) =
      (∫ y in K.bottom..K.top, p.eval y * φ ⟨K.right, y⟩) -
        ∫ y in K.bottom..K.top, p.eval y * φ ⟨K.left, y⟩ := by
  let K := square i
  let F := fun z => φ z • horizontal p z
  have hp := horizontal_smooth p
  have hF : ContDiff ℝ 1 F := hφ.smul hp
  have hpair : inner ℝ (gradientField φ hφ i) (horizontalProfile p i) =
      ∫ z in K.cell, dot (gradient φ z) (horizontal p z) := by
    rw [L2.inner_def]
    apply integral_congr_ae
    filter_upwards [gradientField_ae φ hφ i, (horizontal_memLp p i).coeFn_toLp] with z hg hz
    change (horizontalProfile p i : ℂ → ℂ) z = horizontal p z at hz
    rw [hg, hz]
    simp [dot, Complex.inner, Complex.mul_re, mul_comm]
  have hder (z : ℂ) (u : ℂ) :
      fderiv ℝ (horizontal p) z u = ((p.derivative.eval z.im * u.im : ℝ) : ℂ) := by
    have h := Complex.ofRealCLM.hasFDerivAt.comp z
      ((p.hasDerivAt z.im).hasFDerivAt.comp z Complex.imCLM.hasFDerivAt)
    change fderiv ℝ (fun w : ℂ => ((p.eval w.im : ℝ) : ℂ)) z u = _
    simpa [Function.comp_def, smul_eq_mul, mul_comm] using DFunLike.congr_fun h.fderiv u
  have hdiv (z : ℂ) : planarDivergence F z = dot (gradient φ z) (horizontal p z) := by
    have hFder := fderiv_fun_smul (hφ.differentiable one_ne_zero z) (hp.differentiable one_ne_zero z)
    change fderiv ℝ F z = _ at hFder
    unfold planarDivergence dot gradient
    rw [hFder]
    simp only [add_apply, smul_apply, ContinuousLinearMap.smulRight_apply, hder]
    simp [horizontal, mul_comm]
  have hx : K.left ≤ K.right := by unfold Square.right; linarith [K.side_pos]
  have hy : K.bottom ≤ K.top := by unfold Square.top; linarith [K.side_pos]
  have hboundary := integral_planarDivergence_box (F := F) hx hy isOpen_univ
    (subset_univ _) hF.contDiffOn
  rw [hpair, setIntegral_congr_set K.cell_ae_closed]
  simp_rw [hdiv] at hboundary
  simpa [Square.closed, F, horizontal, Complex.smul_re, Complex.smul_im, smul_eq_mul, mul_comm]
    using hboundary

private theorem sum_cells (f : Cell → ℝ) : ∑ i, f i = f 0 + (f 1 + (f 2 + (f 3 + f 4))) := by
  simp only [Fin.sum_univ_succ, Fin.sum_univ_zero, add_zero]
  rfl

/-- The same profile appears on every cell. The internal boundaries cancel and
the only work comes from the two vertical exterior sides. -/
theorem horizontal_profile_weak_work (p : ℝ[X]) {φ : ℂ → ℝ} (hφ : ContDiff ℝ 1 φ) :
    inner ℝ (gradientField φ hφ) (horizontalProfile p) =
      ∫ y in (0 : ℝ)..1, p.eval y * (φ ⟨2, y⟩ - φ ⟨0, y⟩) := by
  let edge (x y : ℝ) := p.eval y * φ ⟨x, y⟩
  have hc (x : ℝ) : Continuous (edge x) := p.continuous.mul
    (hφ.continuous.comp (Complex.equivRealProdCLM.symm.continuous.comp
      (continuous_const.prodMk continuous_id)))
  have hhalf (x : ℝ) :
      (∫ y in (0 : ℝ)..1/2, edge x y) + (∫ y in (1/2 : ℝ)..1, edge x y) =
        ∫ y in (0 : ℝ)..1, edge x y :=
    intervalIntegral.integral_add_adjacent_intervals ((hc x).intervalIntegrable ..)
      ((hc x).intervalIntegrable ..)
  rw [PiLp.inner_apply, sum_cells]
  simp only [cell_profile_pairing]
  rw [show (2 : Cell) = ⟨2, by decide⟩ from rfl,
    show (3 : Cell) = ⟨3, by decide⟩ from rfl,
    show (4 : Cell) = ⟨4, by decide⟩ from rfl]
  norm_num [square, Square.right, Square.top]
  rw [show (fun y : ℝ => p.eval y * (φ ⟨2, y⟩ - φ ⟨0, y⟩)) =
      fun y => edge 2 y - edge 0 y by funext y; simp only [edge, mul_sub]]
  rw [intervalIntegral.integral_sub ((hc 2).intervalIntegrable ..) ((hc 0).intervalIntegrable ..)]
  change _ = (∫ y in (0 : ℝ)..1, edge 2 y) - ∫ y in (0 : ℝ)..1, edge 0 y
  linarith only [hhalf 1, hhalf 2]

/-- Testing the full global gradient of `x * p(y)` detects every nonzero profile. -/
theorem horizontal_profile_mem_weak_iff (p : ℝ[X]) : horizontalProfile p ∈ weakKernel ↔ p = 0 := by
  constructor
  · intro hw
    by_contra hp
    let φ : ℂ → ℝ := fun z => z.re * p.eval z.im
    have hφ : ContDiff ℝ 1 φ := Complex.reCLM.contDiff.mul (profile_smooth p)
    have h := (weakKernel_iff _).mp hw φ hφ
    rw [horizontal_profile_weak_work p hφ] at h
    change (∫ y in (0 : ℝ)..1, p.eval y * (2 * p.eval y - 0 * p.eval y)) = 0 at h
    simp only [zero_mul, sub_zero] at h
    simp_rw [mul_left_comm _ (2 : ℝ), intervalIntegral.integral_const_mul] at h
    have hpMass := pairing_self_pos (a := 0) (b := 1) (by norm_num) hp
    change 0 < ∫ y in (0 : ℝ)..1, p.eval y * p.eval y at hpMass
    linarith only [h, hpMass]
  · rintro rfl
    apply (weakKernel_iff _).mpr
    intro φ hφ
    simp [horizontal_profile_weak_work 0 hφ]

/-- A missed nonzero profile has positive error for the full weak problem. -/
theorem horizontal_profile_weak_error_pos {p : ℝ[X]} (hp : p ≠ 0) :
    0 < FiniteComparison.minimumError weakKernel 0 (horizontalProfile p) := by
  have h : FiniteComparison.minimumError weakKernel 0 (horizontalProfile p) ≠ 0 := by
    intro hz
    apply hp
    apply (horizontal_profile_mem_weak_iff p).mp
    simpa only [sub_zero] using (FiniteComparison.minimumError_eq_zero_iff weakKernel).mp hz
  exact lt_of_le_of_ne (norm_nonneg _) h.symm

theorem horizontal_profile_interior_test (p : ℝ[X]) {φ : ℂ → ℝ} (hφ : ContDiff ℝ 1 φ)
    (supported : Function.support φ ⊆ patchInterior) :
    inner ℝ (gradientField φ hφ) (horizontalProfile p) = 0 := by
  have hleft (y : ℝ) : φ ⟨0, y⟩ = 0 := by
    by_contra hz
    exact (lt_irrefl 0) (supported hz).1.1
  have hright (y : ℝ) : φ ⟨2, y⟩ = 0 := by
    by_contra hz
    exact (lt_irrefl 2) (supported hz).1.2
  simp [horizontal_profile_weak_work p hφ, hleft, hright]

/-- Even a constant horizontal flux separates the interior tests from the full weak space. -/
theorem interior_tests_insufficient :
    (∀ (φ : ℂ → ℝ) (hφ : ContDiff ℝ 1 φ), Function.support φ ⊆ patchInterior →
      inner ℝ (gradientField φ hφ) (horizontalProfile 1) = 0) ∧
      horizontalProfile 1 ∉ weakKernel := by
  exact ⟨fun _ hφ h => horizontal_profile_interior_test 1 hφ h,
    fun h => one_ne_zero ((horizontal_profile_mem_weak_iff 1).mp h)⟩

/-- On the admitted polynomial space, moments through the full degree detect the profile. -/
theorem horizontal_profile_mem_weak_iff_moments {n : ℕ} {p : ℝ[X]} (hp : p ∈ degreeLT ℝ n) :
    horizontalProfile p ∈ weakKernel ↔ ∀ q ∈ degreeLT ℝ n, pairing 0 (1/2) p q = 0 := by
  rw [horizontal_profile_mem_weak_iff]
  constructor
  · rintro rfl q _
    simp
  · intro h
    by_contra hn
    exact (ne_of_gt (pairing_self_pos (by norm_num) hn)) (h p hp)

/-- A single horizontal polynomial flux can have zero moments below any prescribed cutoff
on both half edges and still produce nonzero global work. The degree
bound on the profile leaves one more coefficient than the number of constraints. -/
theorem truncated_edge_moments_insufficient (n : ℕ) :
    ∃ p ∈ degreeLT ℝ (2 * n + 1), horizontalProfile p ∉ weakKernel ∧
      ∀ q ∈ degreeLT ℝ n, pairing 0 (1/2) p q = 0 ∧ pairing (1/2) 1 p q = 0 := by
  classical
  let left (i : Fin 2) : ℝ := ![0, 1/2] i
  let right (i : Fin 2) : ℝ := ![1/2, 1] i
  let P := degreeLT ℝ (2 * n + 1)
  let moments : P →ₗ[ℝ] (Fin 2 × Fin n → ℝ) := LinearMap.pi fun i =>
    ((pairing (left i.1) (right i.1)).flip ((X : ℝ[X]) ^ (i.2 : ℕ))).domRestrict P
  have insufficient : ¬ Function.Injective moments := by
    intro injective
    have h := LinearMap.finrank_le_finrank_of_injective injective
    change Module.finrank ℝ (degreeLT ℝ (2 * n + 1)) ≤
      Module.finrank ℝ (Fin 2 × Fin n → ℝ) at h
    rw [Module.finrank_eq_card_basis (degreeLT.basis ℝ (2 * n + 1)), Module.finrank_pi] at h
    simp at h
  unfold Function.Injective at insufficient
  push Not at insufficient
  obtain ⟨u, v, heq, hne⟩ := insufficient
  let p : P := u - v
  have hp : (p : ℝ[X]) ≠ 0 := by
    intro hz
    exact hne (sub_eq_zero.mp (Subtype.ext hz : p = 0))
  have zeroMoments : moments p = 0 := by rw [show p = u - v from rfl, map_sub, heq, sub_self]
  have all (i : Fin 2) : degreeLT ℝ n ≤ LinearMap.ker (pairing (left i) (right i) p) := by
    rw [degreeLT_eq_span_X_pow]
    apply Submodule.span_le.mpr
    intro q hq
    obtain ⟨j, hj, rfl⟩ := Finset.mem_image.mp hq
    exact LinearMap.mem_ker.mpr (congrFun zeroMoments (i, ⟨j, Finset.mem_range.mp hj⟩))
  refine ⟨p, p.property, fun h => hp ((horizontal_profile_mem_weak_iff p).mp h), fun q hq => ?_⟩
  exact ⟨LinearMap.mem_ker.mp (all 0 hq), LinearMap.mem_ker.mp (all 1 hq)⟩

/-- A quadratic witness has zero signed means on every exterior segment of the patch. -/
theorem exterior_means_insufficient :
    let p : ℝ[X] := X ^ 2 - X + C (1/6)
    (∫ y in (0 : ℝ)..1/2, p.eval y) = 0 ∧ (∫ y in (1/2 : ℝ)..1, p.eval y) = 0 ∧
      (∫ y in (0 : ℝ)..1, -p.eval y) = 0 ∧ horizontalProfile p ∉ weakKernel := by
  intro p
  have moment (a b : ℝ) : (∫ y in a..b, p.eval y) =
      (b^3 - a^3)/3 - (b^2 - a^2)/2 + (b-a)/6 := by
    simp only [p, eval_add, eval_sub, eval_pow, eval_X, eval_C]
    have hsub : IntervalIntegrable (fun y : ℝ => y^2 - y) volume a b :=
      ((continuous_id.pow 2).sub continuous_id).intervalIntegrable a b
    have hpow : IntervalIntegrable (fun y : ℝ => y^2) volume a b :=
      (continuous_id.pow 2).intervalIntegrable a b
    have hid : IntervalIntegrable (fun y : ℝ => y) volume a b := continuous_id.intervalIntegrable a b
    have hconst : IntervalIntegrable (fun _ : ℝ => (1/6 : ℝ)) volume a b :=
      continuous_const.intervalIntegrable a b
    rw [intervalIntegral.integral_add hsub hconst, intervalIntegral.integral_sub hpow hid,
      integral_pow, integral_id, intervalIntegral.integral_const]
    ring
  refine ⟨by norm_num [moment], by norm_num [moment], by
    rw [intervalIntegral.integral_neg, moment]; norm_num, ?_⟩
  intro h
  have hz := congrArg (fun q : ℝ[X] => q.coeff 2) ((horizontal_profile_mem_weak_iff p).mp h)
  norm_num [p, coeff_X_pow, coeff_X] at hz

end
end Navier.HangingFaceFlux.RepairContract.RectangularSweep.WeakSpace
