import Max.Hypotheses.PolyMax.Scratch.Diagonal.JointMixedRowBound
import Max.Hypotheses.PolyMax.SignSpread.FoldDetRate

/-! # Three physical checks for a merge fold

The first tests how the force change meets the kernel, including a
possible cancellation between the donor and receiver. The second
tests the common nonzero singular value of the spatial derivative.
The third tests the axial cubic of the potential. All are measured
at the actual event, with the charges interpolated to that time.
-/
namespace Max.Hypotheses.PolyMax.Scratch.Diagonal.JointMixedChecks

open Electrostatics Conditioned Resolution.SplitScale SignSpread FoldSpectral FoldDetRate
open JointMixedRows JointMixedComponent JointMixedDifferential JointWeakDeleteSpine
open scoped RealInnerProductSpace
open Filter Topology

set_option autoImplicit false
noncomputable section

variable {n : ℕ} [NeZero n] {p : Fin n → Space} {q b Q : Fin n → ℝ}
  {x : Space} {w : Input} {K R : ℝ} {E : Axes}

def size (p : Fin n → Space) (b : Fin n → ℝ) (x : Space) :=
  max (gap p x * slope p b x) ‖field p b x‖

structure Checks (p : Fin n → Space) (q b : Fin n → ℝ) (x e : Space) (K : ℝ) : Prop where
  change : size p b x ≤ K * |⟪e,field p b x⟫|
  transverse : slope p q x ≤ K * ‖fderiv ℝ (field p q) x‖
  axial : slope p q x ≤ K * gap p x * |cubic p q x e|

omit [NeZero n] in
theorem frame (s : w ∈ singular p q Q) :
    ∃ E, Frame (fderiv ℝ (field p (load q Q w.1)) w.2) E :=
  FoldSpectral.frame (symmetric_fderiv_field s.2.1.1 _) (trace_fderiv_field s.2.1.1 _)
    (fun bij => (det_ne_iff_bijective _).mpr bij s.2.2)

theorem axial (s : w ∈ singular p q Q) (live : JointMixedTube.ActiveLine q Q)
    (h : Frame (fderiv ℝ (field p (load q Q w.1)) w.2) E) :
    JointMixedVolume.linear p (load q Q w.1) (Q-q) w.2 0 (E 1) =
      -(‖fderiv ℝ (field p (load q Q w.1)) w.2‖^2) * cubic p (load q Q w.1) w.2 (E 1) := by
  have off : ∀ᶠ y in 𝓝 w.2, ∀ k, y ≠ p k :=
    eventually_all.mpr fun k => continuousAt_id.eventually_ne (s.2.1.1 k)
  have d := (actual s live).snd.comp (f := fun y : Space => (w.1,y)) w.2
    (hasFDerivAt_prodMk_right (𝕜 := ℝ) w.1 w.2)
  have eq : FoldDemand.det p (load q Q w.1) =ᶠ[𝓝 w.2]
      (fun z => (equations p q Q z).2) ∘ (fun y => (w.1,y)) := by
    filter_upwards [off] with y hy
    rw [FoldDemand.physical]
    exact (JointMixedJacobian.exact_det hy _).symm
  rw [← FoldDetRate.axial s.2.1.1 h,(d.congr_of_eventuallyEq eq).fderiv]
  rfl

theorem lower (checks : Checks p q b x (E 1) K) (one : 1 ≤ K)
    (off : ∀ k, x ≠ p k)
    (eq : JointMixedVolume.linear p q b x 0 (E 1) =
      -(‖fderiv ℝ (field p q) x‖^2) * cubic p q x (E 1)) :
    slope p q x ^ 3 ≤ K^3 * gap p x * |JointMixedVolume.linear p q b x 0 (E 1)| := by
  have kp : 0 < K := lt_of_lt_of_le zero_lt_one one
  have gp := gap_pos off
  have sp := JointMixedLinear.slope_nonneg p q x
  rw [eq,abs_mul,abs_neg,abs_of_nonneg (sq_nonneg _),pow_succ (slope p q x) 2]
  exact (mul_le_mul (pow_le_pow_left₀ sp checks.transverse 2) checks.axial sp
    (sq_nonneg _)).trans_eq (by ring)

private theorem angle (checks : Checks p q b x (E 1) K) (one : 1 ≤ K)
    (off : ∀ k, x ≠ p k) (h : Frame (fderiv ℝ (field p q) x) E) (u : ℝ) (v : Space) :
    |u| * size p b x ≤ K * ‖JointMixedImpulse.linear p q b x u v‖ := by
  have ortho : ⟪E 1,fderiv ℝ (field p q) x v⟫ = 0 := by
    have sy := symmetric_fderiv_field off q (E 1) v
    rw [← sy,h.mid,inner_zero_left]
  have small := abs_real_inner_le_norm (E 1) (JointMixedImpulse.linear p q b x u v)
  rw [JointMixedImpulse.linear,inner_add_right,ortho,zero_add,real_inner_smul_right,
    abs_mul,E.norm_eq_one,one_mul] at small
  exact (mul_le_mul_of_nonneg_left checks.change (abs_nonneg u)).trans
    ((mul_left_comm ..).le.trans (mul_le_mul_of_nonneg_left small (zero_le_one.trans one)))

theorem transverse (checks : Checks p q b x (E 1) K) (one : 1 ≤ K)
    (off : ∀ k, x ≠ p k) (active : ∃ k, q k ≠ 0) (h : Frame (fderiv ℝ (field p q) x) E)
    (u : ℝ) (v : Space) (rp : 0 ≤ R)
    (budget : ‖JointMixedImpulse.linear p q b x u v‖ ≤ R * (gap p x * slope p q x)) :
    JointMixedGain.radius p q b x u (v - ⟪E 1,v⟫ • E 1) ≤ 2*K^2*R := by
  let F := JointMixedImpulse.linear p q b x u v
  let y := v - ⟪E 1,v⟫ • E 1
  have gp := gap_pos off
  have sp := slope_pos active off
  have kp := zero_le_one.trans one
  have bound := angle checks one off h u v
  have delta : |u| * ‖field p b x‖ ≤ K * ‖F‖ :=
    (mul_le_mul_of_nonneg_left (le_max_right ..) (abs_nonneg _)).trans bound
  have fine : K*R ≤ 2*K^2*R := by
    have hh := mul_le_mul_of_nonneg_right one (mul_nonneg kp rp)
    linarith only [hh,mul_nonneg kp rp]
  apply max_le
  · have eq : fderiv ℝ (field p q) x y = fderiv ℝ (field p q) x v := by
      unfold y
      rw [map_sub,map_smul,h.mid,smul_zero,sub_zero]
    have perp : ⟪E 1,y⟫ = 0 := by
      simp [y,inner_sub_right,real_inner_smul_right,E.norm_eq_one]
    have tri : ‖fderiv ℝ (field p q) x y‖ ≤ ‖F‖ + |u| * ‖field p b x‖ := by
      rw [eq,← Real.norm_eq_abs,← norm_smul]
      exact (show fderiv ℝ (field p q) x v = F - u • field p b x from
        (add_sub_cancel_right ..).symm) ▸ norm_sub_le F _
    have mul := mul_le_mul_of_nonneg_right checks.transverse (norm_nonneg y)
    rw [mul_assoc,← h.stretch y perp] at mul
    have lim : ‖fderiv ℝ (field p q) x y‖ ≤ 2*K*‖F‖ := by
      linarith only [tri,delta,mul_le_mul_of_nonneg_right one (norm_nonneg F)]
    apply (div_le_iff₀ gp).mpr
    apply le_of_mul_le_mul_left _ sp
    have high := mul.trans (mul_le_mul_of_nonneg_left (lim.trans
      (mul_le_mul_of_nonneg_left budget (by positivity))) kp)
    exact high.trans_eq (by ring)
  apply le_trans _ fine
  apply (div_le_iff₀ sp).mpr
  apply le_of_mul_le_mul_left _ gp
  have pay := (mul_le_mul_of_nonneg_left (le_max_left ..) (abs_nonneg _)).trans
    (bound.trans (mul_le_mul_of_nonneg_left budget kp))
  linarith only [pay]

end
end Max.Hypotheses.PolyMax.Scratch.Diagonal.JointMixedChecks
