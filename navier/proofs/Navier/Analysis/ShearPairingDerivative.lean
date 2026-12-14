import Navier.Analysis.ShearFourierObservation
import Mathlib.Analysis.Calculus.SmoothSeries
import Mathlib.Analysis.InnerProductSpace.Calculus

/-!
# Time derivative of the energy pairing

Each derivative loses a frequency weight. Place the other factor in
the weighted trajectory norm before differentiating the series.
-/

namespace Navier.Shear.Nonlinear.Fourier

open Set Filter Topology
open scoped InnerProductSpace

set_option autoImplicit false
noncomputable section

variable {T : ℝ} (hT : T ∈ Icc (0.598 : ℝ) 0.7)

private def row (x y : Trajectory T) (k : K) (s : ℝ) :=
  ⟪heatEval hT (coeff k x.val) s, heatEval hT (coeff k y.val) s⟫_ℝ / 2

private theorem row_sum (x y : Trajectory T) (s : ℝ) :
    HasSum (fun k => row hT x y k s) ⟪eval hT s x, eval hT s y⟫_ℝ := by
  rw [eval, LinearMap.comp_apply, LinearMap.comp_apply, atTime, insert_inner]
  refine (lp.hasSum_inner _ _).congr_fun fun k => ?_
  rw [readout_apply, readout_apply, real_inner_smul_left, real_inner_smul_right,
    ← mul_assoc, ← sq, inv_pow, Real.sq_sqrt (by norm_num), inv_mul_eq_div]
  rfl

private theorem row_bound (x : Trajectory T) (g : K → Path T) (k : K) (s : ℝ) :
    ‖dtRow (atTime hT s x).val g (clamp hT s) k‖ ≤ ‖x.val‖ * (‖g k‖ / wt k) := by
  rw [dtRow, atTime, insert_apply, if_pos rfl, Real.norm_eq_abs, abs_div,
    abs_of_pos (by norm_num : (0:ℝ) < 2)]
  refine (div_le_self (abs_nonneg _) (by norm_num : (1:ℝ) ≤ 2)).trans
    ((abs_real_inner_le_norm _ _).trans ((mul_le_mul
      ((coeff k x.val).norm_coe_le_norm _) ((g k).norm_coe_le_norm _)
        (norm_nonneg _) (norm_nonneg _)).trans ?_))
  rw [← mul_div_assoc, le_div_iff₀ (wt_pos k), mul_right_comm, coeff_norm]
  exact mul_le_mul_of_nonneg_right (lp.norm_apply_le_norm (by norm_num) _ _) (norm_nonneg _)

theorem graph_pairing {x y : Trajectory T} {u v : ℝ → Form →ₗ[ℝ] ℝ}
    (hx : (x,u) ∈ graph hT) (hy : (y,v) ∈ graph hT) {t : ℝ} (ht : t ∈ Ioo 0 T) :
    HasDerivAt (fun s => ⟪eval hT s x, eval hT s y⟫_ℝ)
      (v t (atTime hT t x) + u t (atTime hT t y)) t := by
  obtain ⟨g,hg,dg,sg⟩ := hx
  obtain ⟨f,hf,df,sf⟩ := hy
  let r (k : K) (s : ℝ) := dtRow (atTime hT s x).val f (clamp hT s) k +
    dtRow (atTime hT s y).val g (clamp hT s) k
  have deriv (k : K) (s : ℝ) (hs : s ∈ Ioo 0 T) :
      HasDerivAt (row hT x y k) (r k s) s := by
    have dm := Icc_mem_nhds hs.1 hs.2
    have dx := (dg k s (Ioo_subset_Icc_self hs)).hasDerivAt dm
    have dy := (df k s (Ioo_subset_Icc_self hs)).hasDerivAt dm
    refine ((dx.inner ℝ dy).div_const 2).congr_deriv ?_
    simp only [r, dtRow, atTime, insert_apply, if_true, heatEval, clamp,
      projIcc_of_mem _ (Ioo_subset_Icc_self hs), add_div]
    rw [real_inner_comm (g k _)]
  have sum := hasDerivAt_tsum_of_isPreconnected
    ((hf.mul_left ‖x.val‖).add (hg.mul_left ‖y.val‖)) isOpen_Ioo isPreconnected_Ioo deriv
    (fun k s _ => (norm_add_le _ _).trans
      (add_le_add (row_bound hT x f k s) (row_bound hT y g k s))) ht
    (row_sum hT x y t).summable ht
  have rates : HasSum (fun k => r k t) (v t (atTime hT t x) + u t (atTime hT t y)) := by
    unfold r
    rw [clamp_mem hT (Ioo_subset_Icc_self ht)]
    exact (sf _ _).add (sg _ _)
  rw [rates.tsum_eq] at sum
  exact sum.congr_of_eventuallyEq (Eventually.of_forall fun s => (row_sum hT x y s).tsum_eq.symm)

/-- Free forward propagation is exactly dual to the free detector. -/
theorem free_detector (x : Trajectory T) :
    (coeff (1,1) ((seed hT).free x).val (heatTime hT true) 0).re =
      ⟪(seed hT).trace x, (seed hT).trace (seed hT).p⟫_ℝ := by
  let y := (seed hT).free x
  let p := (seed hT).p
  let f (s : ℝ) := ⟪eval hT s y, eval hT s p⟫_ℝ
  have ct (z : Trajectory T) : Continuous (fun s => eval hT s z) :=
    (insert_continuous z).comp (continuous_projIcc (h := by linarith [hT.1]))
  have pos : 0 < T := by linarith [hT.1]
  have hd (s : ℝ) (hs : s ∈ Ioo 0 T) : HasDerivAt f 0 s := by
    have a := (evolution hT).free_eq x
    have b := (evolution hT).p_eq
    refine (graph_pairing hT a b hs).congr_deriv ?_
    simp only [EnergyForms.adjoint, LinearMap.coe_mk, AddHom.coe_mk, map_zero,
      LinearMap.zero_apply, add_zero]
    exact neg_add_cancel _
  obtain ⟨c,_,hc⟩ := exists_hasDerivAt_eq_slope f (fun _ => 0) pos
    ((ct y).inner (𝕜 := ℝ) (ct p)).continuousOn hd
  have eq := sub_eq_zero.mp ((div_eq_zero_iff.mp hc.symm).resolve_right (by linarith))
  unfold f at eq
  simp only [eval, LinearMap.comp_apply, atTime, insert_inner, clamp_terminal, clamp_zero] at eq
  rw [readout_detector _ _ p.val y.property.1 (detectorPath_terminal hT)] at eq
  change _ = ⟪(seed hT).trace ((seed hT).free x), (seed hT).trace p⟫_ℝ at eq
  rwa [(seed hT).initial] at eq

theorem launch_gain :
    (coeff (1,1) ((seed hT).launch (seed hT).p).val (heatTime hT true) 0).re ^ 2 = G T := by
  let P := seed hT
  have energy : ‖P.trace P.p‖^2 = G T := by
    change ‖readout _ (detectorPath hT)‖^2 = _
    rw [readout_sq, detectorPath_energy, mul_div_cancel_left₀ _ (by norm_num : (2:ℝ) ≠ 0)]
  have pos : 0 < ‖P.trace P.p‖ := by linarith [P.energy]
  change ((coeff (1,1) (‖P.trace P.p‖⁻¹ • (P.free P.p).val)) (heatTime hT true) 0).re^2 = _
  rw [map_smul, ContinuousMap.smul_apply, PiLp.smul_apply, Complex.real_smul,
    Complex.re_ofReal_mul, free_detector, real_inner_self_eq_norm_sq]
  change (‖P.trace P.p‖⁻¹ * ‖P.trace P.p‖^2)^2 = _
  rw [← energy]
  field_simp

end
end Navier.Shear.Nonlinear.Fourier


/-- info: 'Navier.Shear.Nonlinear.Fourier.graph_pairing' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Shear.Nonlinear.Fourier.graph_pairing

/-- info: 'Navier.Shear.Nonlinear.Fourier.free_detector' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Shear.Nonlinear.Fourier.free_detector

/-- info: 'Navier.Shear.Nonlinear.Fourier.launch_gain' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Shear.Nonlinear.Fourier.launch_gain
