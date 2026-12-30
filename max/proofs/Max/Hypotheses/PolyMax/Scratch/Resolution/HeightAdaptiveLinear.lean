import Max.Hypotheses.PolyMax.Scratch.Resolution.HeightAdaptiveCubic
import Max.Hypotheses.PolyMax.Scratch.Resolution.HeightAdaptiveFrame
import Max.Hypotheses.PolyMax.Scratch.Resolution.HeightAdaptiveScale

/-! # Enlarged linear chart using two coefficient bounds

The inverse only needs to work at the centre, and may cost 2^(j+k+152)
in units of the reciprocal unsigned slope. The second and third tests
give the required contraction when the radius is gap / 2^(k+162).
-/

namespace Max.Hypotheses.PolyMax.Scratch.Resolution.HeightAdaptiveLinear

open Electrostatics Conditioned SplitScale BranchFlatMoment BranchFlatCost BranchSpectrum
open HeightAdaptiveScale HeightMomentFrame HeightMomentIsolation BranchChartPlane
open HeightAdaptiveKernelCover HeightAdaptiveFrame

set_option autoImplicit false
noncomputable section

variable {n j k : ℕ} [NeZero n] {p : Fin n → Space} {q : Fin n → ℝ} {c : Space}
  {ι : Type} [Fintype ι] {v : ι → Space} {R : ℝ} {B : Space →L[ℝ] Space}

theorem residual (box : UnitBox v) (live : ∃ i, q i ≠ 0) (root : Equilibrium p q c)
    (weak : HeightAdaptiveCubic.Weak p q c k) (small : HeightAdaptiveCost.Weak p q c j)
    (eq : R = gap p c / (2:ℝ)^(k+162)) (roots : ∀ i, Equilibrium p q (point c R v i))
    (a : Fin 3) :
    Cost v (fun i => fderiv ℝ (field p q) c (v i) a)
      (R⁻¹ * (65536*R^3/(gap p c)^2*slope p q c/2^k + R^2*(81/gap p c*slope p q c/2^j))) := by
  have gp := gap_pos root.1
  have rp : 0 < R := by rw [eq]; positivity
  have tiny : 2^(k+20)*R ≤ gap p c := by
    rw [eq,← mul_div_assoc,div_le_iff₀ (by positivity),mul_comm]
    exact mul_le_mul_of_nonneg_left (pow_le_pow_right₀ (by norm_num) (by omega)) gp.le
  have rem := HeightAdaptiveCubic.residual box root.1 weak rp tiny a
  have part := (HeightAdaptiveCost.quadratic v live root.1 small a).scale (R^2)
  refine (((rem.add part).scale (-R⁻¹)).mono ?_).congr ?_
  · rw [abs_neg,abs_of_pos (inv_pos.mpr rp),abs_of_nonneg (sq_nonneg R)]
  intro i
  rw [sub_add_cancel,show field p q (c+R • v i) = 0 from (roots i).2,
    root.2,PiLp.zero_apply]
  field_simp
  ring

theorem model (live : ∃ i, q i ≠ 0) (root : Equilibrium p q c)
    (weak : HeightAdaptiveCubic.Weak p q c k) (small : HeightAdaptiveCost.Weak p q c j)
    (order : j ≤ 2*k+74) (inv : Inverse p q c axis (level k j) B)
    (eq : R = gap p c / (2:ℝ)^(k+162)) : Model p q c R (fun _ => 1) := by
  intro ι _ v w link box roots
  have same : v = w := by
    ext i a
    exact (link i a).trans (one_mul _)
  subst v
  have sp := slope_pos live root.1
  have bound (z : Space) : ‖B z‖ ≤ ((2:ℝ)^level k j / slope p q c) * ‖z‖ := by
    rw [div_mul_eq_mul_div,le_div_iff₀ sp,mul_comm]
    exact inv.bound _
  have base := HeightMomentPlane.applied (w := fun i => fderiv ℝ (field p q) c (w i))
    (residual box live root weak small eq roots) bound
  apply fit
  intro a na
  refine ((base a).mono (linear (gap_pos root.1) sp order eq)).congr ?_
  intro i
  rw [inv.left]
  simp [BranchCone.perp,axis,na]

theorem chart (live : ∃ i, q i ≠ 0) (root : Equilibrium p q c)
    (weak : HeightAdaptiveCubic.Weak p q c k) (small : HeightAdaptiveCost.Weak p q c j)
    (order : j ≤ 2*k+74) (high : ¬ Flat p q c (level k j)) : Chart p q (grid k) 0 c := by
  obtain ⟨e,along,trans⟩ := (alternative root.1 q _).resolve_left high
  obtain ⟨D,inv⟩ := exists_inverse live root.1 along trans
  obtain ⟨U,ax⟩ := place inv.unit
  obtain ⟨B,rot⟩ := inverse U root.1 inv
  rw [ax] at rot
  let R := HeightMomentBox.radius p c (grid k)
  have eq : R = gap (U ∘ p) (U c) / (2:ℝ)^(k+162) := by rw [gap_eq]; rfl
  exact HeightAdaptiveFrame.chart live root.1 (HeightMomentBox.positive root.1 _)
    (HeightMomentBox.small root.1 _) (fun _ => (one_mul _).symm.le) (fun _ => le_rfl)
    (model live (HeightMomentFrame.root U root) (weak.rotate root.1 U)
      (small.rotate root.1 U) order rot eq)

end
end Max.Hypotheses.PolyMax.Scratch.Resolution.HeightAdaptiveLinear
