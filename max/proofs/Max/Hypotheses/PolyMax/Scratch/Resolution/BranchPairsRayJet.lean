import Max.Hypotheses.PolyMax.Scratch.Resolution.BranchPairsFrame
import Max.Hypotheses.PolyMax.Scratch.Resolution.BranchPairsChart

/-! # A uniform transverse estimate for the physical field

At the reference circle the normal is in the derivative kernel.
Use strict differentiability in the sites, charges and observation
to compare a perturbed field with the unperturbed field on the axis
at the same height. The transverse error can be absorbed into the
fixed inverse, with no condition on the relative size of t and h.
-/

namespace Max.Hypotheses.PolyMax.Scratch.Resolution.BranchPairsRayJet

open Electrostatics BranchArcSystem BranchPairsMoments BranchPairsData BranchPairsDirections
open BranchPairsChart BranchCircleInverse Metric Set
open scoped RealInnerProductSpace ContDiff

set_option autoImplicit false
noncomputable section

variable {m L : ℕ} {u : Idx m → Space} {C : Model u L}

def axial (y : Space) := ⟪Z,y⟫
def side (y : Space) := y - axial y • Z

def evaluate (a : Data (N m)) := field a.1 a.2

def J (u : Idx m → Space) := fderiv ℝ (evaluate (base u)) 0

theorem kills (mp : 0 < m) (good : Good u) (v : Space) : ⟪Z,J u v⟫ = 0 := by
  have root := BranchPairsFrame.root mp good
  have eq := BranchArcKernel.tangent (BranchPairsFrame.frame good) root
    (BranchPairsFrame.balanced mp good)
  change ⟪Z,fderiv ℝ (field (p u 0) (q 0 0)) 0 v⟫ = 0
  rw [← symmetric_fderiv_field root.1,eq,inner_zero_left]

variable (C)

theorem recover (y : Space) : C.B (J u (side y)) = side y := by
  have zero : ⟪Z,side y⟫ = 0 := BranchCone.projection BranchSixData.norm_Z y
  rw [J,evaluate,base,show data u (0:ℝ × ℝ) = (p u 0,q 0 0) from rfl,C.inv.left,
    BranchCone.perp,zero,zero_smul,sub_zero]

def full (m : ℕ) (z : Joint (N m)) := evaluate z.1 z.2

def slope (u : Idx m → Space) := fderiv ℝ (full m) (base u,0)

include C in
theorem smooth : ContDiffAt ℝ ω (full m) (base u,0) :=
  BranchCircleInverse.smooth contDiffAt_fst contDiffAt_snd C.root.1

include C in
theorem spatial (v : Space) : slope u (0,v) = J u v := by
  have d : HasFDerivAt (fun y => (base u,y)) (ContinuousLinearMap.inr ℝ (Data (N m)) Space) 0 :=
    (hasFDerivAt_const (base u) 0 (𝕜 := ℝ)).prodMk (hasFDerivAt_id 0)
  have eq := ((smooth C).differentiableAt (by simp)).hasFDerivAt.comp 0 d
  exact (DFunLike.congr_fun eq.fderiv v).symm

def cost := ‖C.B‖ + ‖slope u‖ + 1

theorem positive : 0 < cost C := by unfold cost; positivity

theorem uniform :
    ∃ r > 0, ∀ a ∈ ball (base u) r, ∀ b ∈ ball (base u) r, ∀ y : Space, ‖y‖ < r →
      ‖evaluate a y - evaluate b (axial y • Z) - J u (side y)‖ ≤
        ‖side y‖ / (64 * cost C) + cost C * dist a b := by
  have cp := positive C
  have little := ((smooth C).hasStrictFDerivAt (by simp)).isLittleO.def
    (by positivity : 0 < 1/(64 * cost C))
  obtain ⟨r,rp,near⟩ := Metric.eventually_nhds_iff.mp little
  refine ⟨r,rp,fun a ha b hb y hy => ?_⟩
  let z := axial y • Z
  have small : ‖z‖ < r := by
    unfold z
    rw [norm_smul,Real.norm_eq_abs,BranchSixData.norm_Z,mul_one]
    exact (abs_real_inner_le_norm Z y).trans_lt (by rwa [BranchSixData.norm_Z,one_mul])
  have step : dist ((a,y),(b,z)) ((base u,0),(base u,0)) < r := by
    change max (max (dist a (base u)) (dist y 0)) (max (dist b (base u)) (dist z 0)) < r
    rw [dist_zero_right,dist_zero_right]
    exact max_lt (max_lt ha hy) (max_lt hb small)
  let e := evaluate a y - evaluate b z - J u (side y)
  let d := slope u (a-b,0)
  have err : ‖e-d‖ ≤ 1/(64 * cost C)*max ‖a-b‖ ‖side y‖ := by
    have h := near step
    rw [show (a,y)-(b,z) = ((a-b),side y) by rfl, Prod.norm_def] at h
    change ‖evaluate a y - evaluate b z - slope u (a-b,side y)‖ ≤ _ at h
    have eq : slope u (a-b,side y) = J u (side y) + d := by
      rw [← spatial C]
      unfold d
      rw [← map_add]
      simp
    rwa [eq,← sub_sub] at h
  have dc : ‖d‖ ≤ ‖slope u‖ * ‖a-b‖ := by
    have h := (slope u).le_opNorm ((a-b),(0:Space))
    rw [Prod.norm_def,norm_zero,max_eq_left (norm_nonneg _)] at h
    exact h
  have lo : 1/(64 * cost C) ≤ 1 := by
    rw [div_le_iff₀ (by positivity)]
    unfold cost
    linarith [norm_nonneg C.B,norm_nonneg (slope u)]
  have bound : 1/(64 * cost C)*‖a-b‖ ≤ ‖a-b‖ :=
    mul_le_of_le_one_left (norm_nonneg _) lo
  have mx := mul_le_mul_of_nonneg_left
    (max_le_add_of_nonneg (norm_nonneg (a-b)) (norm_nonneg (side y)))
    (show 0 ≤ 1/(64*cost C) by positivity)
  rw [dist_eq_norm]
  change ‖e‖ ≤ _
  have ge : ‖slope u‖ + 1 ≤ cost C := by unfold cost; linarith [norm_nonneg C.B]
  rw [div_eq_inv_mul]
  simp only [one_div] at err bound mx
  linarith only [norm_le_norm_sub_add e d,err,dc,mx,bound,
    mul_le_mul_of_nonneg_right ge (norm_nonneg (a-b))]

end
end Max.Hypotheses.PolyMax.Scratch.Resolution.BranchPairsRayJet
