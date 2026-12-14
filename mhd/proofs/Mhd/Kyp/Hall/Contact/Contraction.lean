import Mhd.Kyp.Hall.Contact.Secants
import Mathlib.LinearAlgebra.FiniteDimensional.Basic
import Mathlib.Analysis.Normed.Module.FiniteDimension
import Mathlib.Topology.MetricSpace.Contracting
import Mathlib.Tactic.Abel

/-!
# A single contraction on the normalized secants

An entrywise defect of at most 1/20 gives a row sum of at most 7/20.
The defect bound also implies injectivity of the preconditioner, so a
fixed point solves the original seven equations.
-/

namespace Mhd.HallContrast.Continuation

open Metric

private theorem action_bound {M : Mat} (h : ∀ i j, |M i j| ≤ 1/20) (v : Vec) :
    ‖M.mulVec v‖ ≤ 7/20 * ‖v‖ := by
  apply (pi_norm_le_iff_of_nonneg (by positivity)).mpr
  intro i
  rw [Real.norm_eq_abs, Matrix.mulVec, dotProduct]
  refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
  calc
    _ ≤ ∑ _j : Fin 7, 1/20 * ‖v‖ := by
      apply Finset.sum_le_sum
      intro j _
      rw [abs_mul, ← Real.norm_eq_abs (v j)]
      exact mul_le_mul (h i j) (norm_le_pi_norm v j) (norm_nonneg _) (by norm_num)
    _ = _ := by simp; ring

private theorem injective_of_defect {Y J : Mat}
    (h : ∀ i j, |(1 - Y * J : Mat) i j| ≤ 1/20) : Function.Injective Y.mulVec := by
  have hi : Function.Injective (Y * J).mulVecLin := by
    rw [injective_iff_map_eq_zero]
    intro v hv
    have hb := action_bound h v
    rw [Matrix.mulVecLin_apply] at hv
    rw [Matrix.sub_mulVec, Matrix.one_mulVec, hv, sub_zero] at hb
    exact norm_eq_zero.mp (le_antisymm (by linarith only [hb]) (norm_nonneg _))
  have hs : Function.Surjective Y.mulVecLin := by
    intro v
    obtain ⟨u,hu⟩ := LinearMap.injective_iff_surjective.mp hi v
    exact ⟨J.mulVec u, (Matrix.mulVec_mulVec u Y J).trans hu⟩
  exact LinearMap.injective_iff_surjective.mpr hs

private theorem mem_ball {v : Vec} : v ∈ closedBall center 0.001 ↔ InBox v := by
  rw [mem_closedBall, dist_eq_norm, pi_norm_le_iff_of_nonneg (by norm_num)]
  simp only [Real.norm_eq_abs, Pi.sub_apply, InBox]

theorem solve_in_box (Y : Mat) (f : Vec → Vec)
    (hc : ∀ i, |Y.mulVec (f center) i| ≤ 1/2000)
    (hp : ∀ v, InBox v → ∀ w, InBox w → ∃ J : Mat,
      f v - f w = J.mulVec (v-w) ∧ ∀ i j, |(1 - Y * J : Mat) i j| ≤ 1/20) :
    ∃! v, InBox v ∧ f v = 0 := by
  let T (v : Vec) := v - Y.mulVec (f v)
  let B := closedBall center 0.001
  have ht (v : Vec) (hv : InBox v) (w : Vec) (hw : InBox w) :
      ‖T v - T w‖ ≤ 7/20 * ‖v-w‖ := by
    obtain ⟨J,hj,he⟩ := hp v hv w hw
    have h := action_bound he (v-w)
    rw [Matrix.sub_mulVec, Matrix.one_mulVec, ← Matrix.mulVec_mulVec, ← hj,
      Matrix.mulVec_sub] at h
    rwa [show T v - T w = v - w - (Y.mulVec (f v) - Y.mulVec (f w)) by unfold T; abel]
  have hr : ‖Y.mulVec (f center)‖ ≤ 1/2000 := by
    apply (pi_norm_le_iff_of_nonneg (by norm_num)).mpr
    simpa only [Real.norm_eq_abs] using hc
  have hm : Set.MapsTo T B B := by
    intro v hv
    have ha := ht v (mem_ball.mp hv) center center_mem
    rw [mem_closedBall, dist_eq_norm] at hv ⊢
    have he : T v - center = T v - T center - Y.mulVec (f center) := by unfold T; abel
    rw [he]
    exact (norm_sub_le _ _).trans (by linarith only [hr, ha, hv])
  let K : NNReal := ⟨7/20, by norm_num⟩
  have hcontr : ContractingWith K (hm.restrict T B B) := by
    refine ⟨show (7:ℝ)/20 < 1 by norm_num, ?_⟩
    rw [lipschitzWith_iff_dist_le_mul]
    intro v w
    rw [Subtype.dist_eq, Subtype.dist_eq, dist_eq_norm, dist_eq_norm]
    exact ht v.1 (mem_ball.mp v.2) w.1 (mem_ball.mp w.2)
  obtain ⟨v,hv,hfix,_⟩ := hcontr.exists_fixedPoint' isClosed_closedBall.isComplete hm
    (mem_ball.mpr center_mem) (edist_ne_top _ _)
  have hinj := injective_of_defect (hp center center_mem center center_mem).choose_spec.2
  have hzero : f v = 0 := by
    apply hinj
    rw [Matrix.mulVec_zero]
    exact sub_eq_self.mp (show T v = v from hfix)
  refine ⟨v, ⟨mem_ball.mp hv, hzero⟩, ?_⟩
  rintro w ⟨hw, hw'⟩
  have h := ht w hw v (mem_ball.mp hv)
  simp only [T, hw', hzero, Matrix.mulVec_zero, sub_zero] at h
  exact sub_eq_zero.mp (norm_eq_zero.mp (le_antisymm (by linarith only [h]) (norm_nonneg _)))

/-- Existence for every positive real contrast gap in the prescribed interval. -/
theorem root (A : SplitContact) (ha : A.Enclosure) (δ : ℝ) (hd : 0 < δ)
    (hu : δ ≤ 0.0001) :
    ∃ v, InBox v ∧ residual (design A δ v) (A.contrast - δ) (δ * v 6) = 0 := by
  have hp (v : Vec) (hv : InBox v) (w : Vec) (hw : InBox w) :=
    And.intro (normalized_pair A δ hd v w)
      (defect_entry (point_mem A ha δ hd hu w hw) (point_mem A ha δ hd hu v hv))
  obtain ⟨v, ⟨hv,hf⟩, _⟩ := solve_in_box preconditioner (normalized A δ)
    (center_residual A ha δ hd hu) (fun v hv w hw => ⟨_, hp v hv w hw⟩)
  exact ⟨v,hv,normalized_zero A δ hd v hf⟩

end Mhd.HallContrast.Continuation
