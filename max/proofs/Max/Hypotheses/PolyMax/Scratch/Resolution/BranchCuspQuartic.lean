import Max.Hypotheses.PolyMax.Scratch.Resolution.BranchCuspImplicit
import Mathlib.Analysis.Calculus.FDeriv.Symmetric

/-! # The effective third derivative of the reduced field

For the convention U = ∑ q/dist, the field is −∇U. The third derivative
of the scalar residual is minus the fourth derivative of the restricted
potential. It has a straight axial term and three identical corrections
from transverse acceleration.
At the central root the velocity is the distinguished eigenvector, and
the acceleration is minus the transverse inverse applied to the second
field derivative. The test can differ from a straight axial derivative
even at an exactly vanishing eigenvalue.
-/

namespace Max.Hypotheses.PolyMax.Scratch.Resolution.BranchCuspQuartic

open Electrostatics BranchChartLine BranchCuspSmooth BranchCuspImplicit Filter Topology
open scoped RealInnerProductSpace ContDiff

set_option autoImplicit false
noncomputable section

variable {n L M : ℕ} {p : Fin n → Space} {q : Fin n → ℝ} {x y e : Space} {t : ℝ}

/-- Fourth-order expression along a curve with given velocity and acceleration. -/
def quartic (p : Fin n → Space) (q : Fin n → ℝ) (y v a : Space) : ℝ :=
  ⟪v,T p q y v v v⟫ + 3 * ⟪a,H p q y v v⟫

/-- Corrected axial test at the central equilibrium. -/
def effective (p : Fin n → Space) (q : Fin n → ℝ) (x e : Space) (B : Space →L[ℝ] Space) :=
  ⟪e,T p q x e e e⟫ - 3 * ⟪B (H p q x e e),H p q x e e⟫

theorem symmetric (off : ∀ i, y ≠ p i) (q : Fin n → ℝ) (v a : Space) :
    H p q y a v = H p q y v a :=
  (analyticAt_field off q).contDiffAt.isSymmSndFDerivAt_of_omega a v

theorem exchange (off : ∀ i, y ≠ p i) (q : Fin n → ℝ) (v a : Space) :
    ⟪v,H p q y v a⟫ = ⟪a,H p q y v v⟫ := by
  let z (s : ℝ) := y + s • v
  have at0 : z 0 = y := by simp [z]
  have dz : HasDerivAt z v 0 := by
    simpa only [one_smul] using (((hasDerivAt_id' (0:ℝ)).smul_const v).const_add y)
  have hd : HasFDerivAt (J p q) (H p q y) (z 0) := by
    rw [at0]
    exact (analyticAt_field off q).fderiv.differentiableAt.hasFDerivAt
  have dj := hd.comp_hasDerivAt 0 dz
  have left := (hasDerivAt_const 0 v).inner ℝ (dj.clm_apply (hasDerivAt_const 0 a))
  have right := (hasDerivAt_const 0 a).inner ℝ (dj.clm_apply (hasDerivAt_const 0 v))
  have near : ∀ᶠ s in 𝓝 (0:ℝ), ∀ i, z s ≠ p i :=
    eventually_all.mpr fun i => (dz.continuousAt.ne_iff_eventually_ne continuousAt_const).mp
      (by rw [at0]; exact off i)
  have same : (fun s => ⟪v,J p q (z s) a⟫) =ᶠ[𝓝 (0:ℝ)] (fun s => ⟪a,J p q (z s) v⟫) := by
    filter_upwards [near] with s hs
    exact (symmetric_fderiv_field hs q v a).symm.trans (real_inner_comm a _)
  simpa only [map_zero,add_zero,inner_zero_left] using
    left.unique (right.congr_of_eventuallyEq same)

variable [NeZero n] (c : Param p q x e L M)

theorem third (ht : t • e ∈ c.P.target) :
    HasDerivAt (deriv (deriv (residual c)))
      (quartic p q (path c t) (vel c t) (acc c t)) t := by
  have off := away c ht
  have hd : HasFDerivAt (H p q) (T p q (path c t)) (path c t) :=
    (analyticAt_field off q).fderiv.fderiv.differentiableAt.hasFDerivAt
  have dh := HasFDerivAt.comp_hasDerivAt (l := H p q) (l' := T p q (path c t))
    t hd (velocity c ht)
  have a := acceleration c ht
  have d := a.inner ℝ ((dh.clm_apply a).clm_apply a)
  apply (d.congr_of_eventuallyEq ((open_target c ht).mono fun _ h => reduced c h)).congr_deriv
  simp only [Function.comp_apply,add_apply,inner_add_right,
    symmetric off q (vel c t) (acc c t),exchange off q (vel c t) (acc c t),quartic]
  ring

theorem central : quartic p q (path c 0) (vel c 0) (acc c 0) = effective p q x e c.B := by
  have rp := SplitScale.reach_pos c.root.1 M
  have ht := axis_mem c (t := 0) (by
    change (0:ℝ) ∈ Set.Icc (-BranchChartLine.radius p x M) (BranchChartLine.radius p x M)
    unfold BranchChartLine.radius
    constructor <;> linarith)
  have id (v : Space) : linear c x v = v := by
    have b := difference c x v
    rw [sub_self,map_zero] at b
    exact (sub_eq_zero.mp b).symm
  have v := linear_vel c ht
  have a := linear_acc c ht
  rw [center,id] at v
  rw [center,id,v] at a
  rw [center,v,a,quartic,effective,inner_neg_left]
  ring

/-- A uniform test along the physical transverse solution curve. -/
theorem count {W j : ℕ}
    (gain : ∀ t ∈ segment p x M, BranchChartCount.threshold p q x W 3 ≤
      |quartic p q (path c t) (vel c t) (acc c t)|)
    (fine : W+3*M+82 ≤ 2^j) : (BranchPhysical.cluster p q x j).encard ≤ 3 := by
  let h : ℕ → ℝ → ℝ
    | 0 => residual c
    | 1 => deriv (residual c)
    | 2 => deriv (deriv (residual c))
    | _ => fun t => quartic p q (path c t) (vel c t) (acc c t)
  refine BranchChartCount.three c (h := h) rfl ?_ gain fine
  intro i hi t ht
  have mem := axis_mem c ht
  interval_cases i
  · exact (scalar c mem).differentiableAt.hasDerivAt
  · exact (scalar c mem).deriv.differentiableAt.hasDerivAt
  · exact third c mem

end
end Max.Hypotheses.PolyMax.Scratch.Resolution.BranchCuspQuartic
