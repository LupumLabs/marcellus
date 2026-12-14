import Navier.Analysis.ShearSelectedValue

/-!
# Integrated shear interaction pairings

Pairing the forward interaction with the detector and pairing the free
field with the adjoint interaction give opposite derivatives. Both use
the same two ordered convection terms.
-/

namespace Navier.Shear.Nonlinear.Fourier

open Set
open scoped InnerProductSpace

set_option autoImplicit false
noncomputable section

variable {T : ℝ} (hT : T ∈ Icc (0.598 : ℝ) 0.7)

def jetPair (x y z : Trajectory T) (s : ℝ) :=
  transport (atTime hT s x) (atTime hT s y) (atTime hT s z)

theorem jetPair_add (f g p : Trajectory T) {s : ℝ} (hs : s ∈ Icc 0 T) :
    jetPair hT f g p s + jetPair hT g f p s =
      ∑' k, ⟪coeff k g.val ⟨s,hs⟩, pressure (A f.val p.val) k ⟨s,hs⟩⟫_ℝ / 2 := by
  unfold jetPair atTime
  rw [clamp_mem hT hs, ← (transport_backward (insert ⟨s,hs⟩ g) f p ⟨s,hs⟩).tsum_eq]
  simp only [dtRow, insert_apply, if_true]

theorem jetPair_continuous (x y z : Trajectory T) : Continuous (jetPair hT x y z) := by
  let g := pressure (B x.val y.val)
  have hg : Summable fun k => ‖g k‖ / wt k :=
    (series_summable g).of_nonneg_of_le (fun k => div_nonneg (norm_nonneg _) (wt_pos k).le)
      (fun k => div_le_self (norm_nonneg _) (one_le_wt k))
  have hc := pairing_continuous z g hg
  have eq (s) := (transport_forward (insert s z) x y s).tsum_eq
  unfold jetPair atTime
  simp_rw [← eq]
  exact hc.comp (continuous_projIcc (h := by linarith [hT.1]))

private theorem eval_ct (x : Trajectory T) : Continuous fun s => eval hT s x :=
  (insert_continuous x).comp (continuous_projIcc (h := by linarith [hT.1]))

private theorem detector_integral (x y : Trajectory T) :
    detectorCLM hT (interaction hT false x y) =
      ∫ s in (0 : ℝ)..T, jetPair hT x y (seed hT).p s := by
  let b := interaction hT false x y
  let p := (seed hT).p
  have hd (s : ℝ) (hs : s ∈ Ioo 0 T) :
      HasDerivAt (fun t => ⟪eval hT t b, eval hT t p⟫_ℝ) (jetPair hT x y p s) s := by
    refine (graph_pairing hT ((evolution hT).B_eq x y) (evolution hT).p_eq hs).congr_deriv ?_
    simp only [EnergyForms.adjoint, LinearMap.coe_mk, AddHom.coe_mk,
      LinearMap.add_apply, map_zero, LinearMap.zero_apply, add_zero]
    exact neg_add_cancel_left _ _
  have hzero : eval hT 0 b = 0 := (evolution hT).B_zero x y
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le (by linarith [hT.1] : 0 ≤ T)
    ((eval_ct hT b).inner (𝕜 := ℝ) (eval_ct hT p)).continuousOn hd
    ((jetPair_continuous hT x y p).intervalIntegrable _ _), hzero, inner_zero_left, sub_zero]
  rw [eval, LinearMap.comp_apply, LinearMap.comp_apply, atTime, insert_inner, clamp_terminal,
    real_inner_comm]
  rfl

theorem detector_pair (x y : Trajectory T) :
    detectorCLM hT (interaction hT false x y) + detectorCLM hT (interaction hT false y x) =
      ∫ s in (0 : ℝ)..T, jetPair hT x y (seed hT).p s + jetPair hT y x (seed hT).p s := by
  rw [detector_integral, detector_integral, intervalIntegral.integral_add
    ((jetPair_continuous hT x y _).intervalIntegrable _ _)
    ((jetPair_continuous hT y x _).intervalIntegrable _ _)]

theorem detector_adjoint (x z : Trajectory T) :
    let P := seed hT
    detectorCLM hT (interaction hT false x (P.free z)) +
      detectorCLM hT (interaction hT false (P.free z) x) =
        ⟪P.trace z, P.trace (interaction hT true x P.p)⟫_ℝ := by
  intro P
  let y := P.free z
  let a := interaction hT true x P.p
  let d (s) := jetPair hT x y P.p s + jetPair hT y x P.p s
  have hd (s : ℝ) (hs : s ∈ Ioo 0 T) :
      HasDerivAt (fun t => -⟪eval hT t y, eval hT t a⟫_ℝ) (d s) s := by
    refine (graph_pairing hT ((evolution hT).free_eq z)
      ((evolution hT).A_eq x P.p) hs).neg.congr_deriv ?_
    simp only [EnergyForms.adjoint, LinearMap.coe_mk, AddHom.coe_mk, LinearMap.add_apply,
      LinearMap.sub_apply, map_zero, LinearMap.zero_apply, add_zero]
    rw [add_assoc (forms.L _ _)]
    let q := diffusion (atTime hT s y) (atTime hT s a)
    let r := diffusion (atTime hT s y) (atTime hT s P.p)
    change -(-q + (-(r + d s) - -r) + q) = _
    ring
  have ct : Continuous d := (jetPair_continuous hT x y P.p).add (jetPair_continuous hT y x P.p)
  have hz : eval hT T a = 0 := (evolution hT).A_zero x P.p
  rw [detector_pair, intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le (by linarith [hT.1] : 0 ≤ T)
    ((eval_ct hT y).inner (𝕜 := ℝ) (eval_ct hT a)).neg.continuousOn hd
    (ct.intervalIntegrable _ _), hz, inner_zero_right, neg_zero, zero_sub, neg_neg]
  rw [eval, LinearMap.comp_apply, LinearMap.comp_apply, atTime, insert_inner, clamp_zero]
  change ⟪P.trace (P.free z), P.trace a⟫_ℝ = _
  rw [P.initial]

end
end Navier.Shear.Nonlinear.Fourier

/-- info: 'Navier.Shear.Nonlinear.Fourier.jetPair_add' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Shear.Nonlinear.Fourier.jetPair_add

/-- info: 'Navier.Shear.Nonlinear.Fourier.jetPair_continuous' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Shear.Nonlinear.Fourier.jetPair_continuous

/-- info: 'Navier.Shear.Nonlinear.Fourier.detector_pair' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Shear.Nonlinear.Fourier.detector_pair

/-- info: 'Navier.Shear.Nonlinear.Fourier.detector_adjoint' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Shear.Nonlinear.Fourier.detector_adjoint
