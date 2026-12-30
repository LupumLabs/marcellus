import Max.Hypotheses.PolyMax.Scratch.Resolution.BranchPairsRayFocusFrame
import Max.Hypotheses.PolyMax.Diagonal.JointTailDebit

/-! # No hidden angle charge inside the common window

At the limiting array the vertical vector Z belongs to the
kernel. At nearby starts every transverse eigenaxis is close to
the vertical line. This controls all the hidden-angle exclusions
simultaneously on the whole physical zone.
-/

namespace Max.Hypotheses.PolyMax.Scratch.Resolution.BranchPairsRaySendAxis

open Electrostatics BranchCircleInverse BranchPairsMoments BranchPairsData
open BranchArcSystem BranchPairsDirections BranchPairsChart BranchPairsRayJet
open Diagonal RaySurface RayAngle BranchPairsRayWeakWide
open Set Metric Filter Topology
open scoped RealInnerProductSpace ContDiff
open PolyMax.Resolution.BranchCone PolyMax.Resolution.BranchEigen

set_option autoImplicit false
noncomputable section


variable {m n L K : ℕ} {u : Idx m → Space} {p : Fin n → Space} {q : Fin n → ℝ}
  {x e : Space} {γ : ℝ} {v : Plane}

def Low (p : Fin n → Space) (q : Fin n → ℝ) (x : Space) (L : ℕ) (γ : ℝ) :=
  4*(2:ℝ)^L * ‖fderiv ℝ (field p q) x Z‖ < γ * Conditioned.slope p q x

theorem narrow (off : ∀ i, x ≠ p i) (active : ∃ i, q i ≠ 0) (signal : Low p q x L γ)
    (axis : Axis p q x e) (tr : Transverse p q x e L) :
    4*‖perp e Z‖ < γ := by
  obtain ⟨unit,r,eq⟩ := axis
  let D := fderiv ℝ (field p q) x
  have zero : ⟪D (perp e Z),D (⟪e,Z⟫ • e)⟫ = 0 := by
    rw [map_smul,real_inner_smul_right,show D e = r • e from eq,real_inner_smul_right]
    unfold D
    rw [symmetric_fderiv_field off q,eq,real_inner_smul_right,
      real_inner_comm e (perp e Z),projection unit,mul_zero,mul_zero,mul_zero]
  have sum := norm_add_sq_real (D (perp e Z)) (D (⟪e,Z⟫ • e))
  rw [← map_add,show perp e Z + ⟪e,Z⟫ • e = Z by rw [perp,sub_add_cancel],zero] at sum
  have bound : ‖D (perp e Z)‖ ≤ ‖D Z‖ := by
    nlinarith only [sum,sq_nonneg ‖D (⟪e,Z⟫ • e)‖,norm_nonneg (D Z)]
  apply lt_of_mul_lt_mul_right _ (Conditioned.slope_pos active off).le
  have le := (tr _ (projection unit Z)).trans
    (mul_le_mul_of_nonneg_left bound (by positivity))
  change 4*(2:ℝ)^L * ‖D Z‖ < _ at signal
  linarith only [signal,le]

theorem visible (off : ∀ i, x ≠ p i) (active : ∃ i, q i ≠ 0) (signal : Low p q x L γ)
    (axis : Axis p q x e) (tr : Transverse p q x e L) (room : 2 ≤ (2:ℝ)^K * γ)
    (view : v ∈ window γ) : ¬ JointTailSweep.prone e v K := by
  have angle := narrow off active signal axis tr
  have bound := (abs_real_inner_le_norm (perp e Z) (dir v)).trans
    (mul_le_mul_of_nonneg_left (RayRows.narrow view.1) (norm_nonneg _))
  have z : ⟪Z,dir v⟫ = v.2 := by
    simp [Z,BranchCircleData.e,EuclideanSpace.inner_single_left,dir]
  have proj : |⟪e,Z⟫| ≤ 1 := by
    simpa [axis.1,BranchSixData.norm_Z] using abs_real_inner_le_norm e Z
  have upper : ⟪e,Z⟫ * ⟪e,dir v⟫ ≤ |⟪e,dir v⟫| :=
    (le_abs_self _).trans (by
      rw [abs_mul]; exact mul_le_of_le_one_left (abs_nonneg _) proj)
  rw [perp,inner_sub_left,real_inner_smul_left,z] at bound
  unfold perp at angle
  have low : γ < 2*|⟪e,dir v⟫| := by
    linarith only [view.2,angle,upper,(abs_le.mp bound).2]
  unfold JointTailSweep.prone
  linarith only [room,mul_lt_mul_of_pos_left low (by positivity : (0:ℝ) < 2^K)]

theorem small (mp : 0 < m) (good : Good u) (gp : 0 < γ) (L : ℕ) :
    ∀ᶠ z in 𝓝 ((base u,0) : Joint (N m)), Low z.1.1 z.1.2 z.2 L γ := by
  obtain ⟨M,⟨C⟩⟩ := BranchPairsFrame.chart mp good
  let b : Joint (N m) := (base u,0)
  have root := BranchPairsFrame.root mp good
  have ca : ContinuousAt (BranchPairsRayRank.A (m := m)) b :=
    ((BranchPairsRayJet.smooth C).continuousAt_fderiv (by simp)).clm_comp continuousAt_const
  have cs : ContinuousAt (fun z : Joint (N m) => Conditioned.slope z.1.1 z.1.2 z.2) b := by
    have far (i) : dist b.2 (b.1.1 i) ≠ 0 := dist_ne_zero.mpr (root.1 _)
    unfold Conditioned.slope
    fun_prop (disch := exact pow_ne_zero _ (far _))
  have sp : 0 < Conditioned.slope b.1.1 b.1.2 b.2 :=
    Conditioned.slope_pos ⟨0,live _⟩ root.1
  have eq : BranchPairsRayRank.A b Z = 0 := by
    rw [BranchPairsRayRank.exact_deriv _ ((BranchPairsRayJet.smooth C).differentiableAt
      (by simp))]
    exact BranchArcKernel.tangent (BranchPairsFrame.frame good) root
      (BranchPairsFrame.balanced mp good)
  have bound : ∀ᶠ z in 𝓝 b, 4*(2:ℝ)^L * ‖BranchPairsRayRank.A z Z‖ <
      γ * Conditioned.slope z.1.1 z.1.2 z.2 := by
    apply (continuousAt_const.mul (ca.clm_apply continuousAt_const).norm).eventually_lt
      (continuousAt_const.mul cs)
    change 4*(2:ℝ)^L * ‖BranchPairsRayRank.A b Z‖ < γ * _
    rw [eq,norm_zero,mul_zero]
    exact mul_pos gp sp
  filter_upwards [bound,(BranchPairsRayJet.smooth C).eventually (by simp)] with z test reg
  rw [BranchPairsRayRank.exact_deriv _ (reg.differentiableAt (by simp))] at test
  exact test

end
end Max.Hypotheses.PolyMax.Scratch.Resolution.BranchPairsRaySendAxis
