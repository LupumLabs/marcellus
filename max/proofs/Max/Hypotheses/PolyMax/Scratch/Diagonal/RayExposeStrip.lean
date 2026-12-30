import Max.Hypotheses.PolyMax.Scratch.Diagonal.RayExposeFive
import Max.Hypotheses.PolyMax.Scratch.Diagonal.RayExposeExtend
import Max.Hypotheses.PolyMax.Scratch.Diagonal.RayExposeTilt

/-! # One critical preimage per line on a transverse direction strip

The five-site model persists on a single closed ball as the strengths
approach their limiting values. The ball may depend on the width of the
strip. Its two-preimage estimate applies in every direction.
-/

namespace Max.Hypotheses.PolyMax.Scratch.Diagonal.RayExposeStrip

open Electrostatics RayExposeFive RayExposeLocal RayBiasSites RayBiasReach
open RayAngle RaySurface Metric Filter Topology
open scoped RealInnerProductSpace

set_option autoImplicit false
noncomputable section

variable {η : ℝ} {a : Plane}

def modelFor (high : 0 < η) := RayExposeTilt.narrow model (η/4) (by positivity)

theorem tilt (high : 0 < η) (h : a ∈ strip η) :
    (modelFor high).α * ‖dir a‖ < ⟪(modelFor high).e,dir a⟫ := by
  have bound : ‖dir a‖ ≤ 2 := by
    apply le_of_sq_le_sq _ (by norm_num)
    rw [EuclideanSpace.norm_sq_eq,Fin.sum_univ_three]
    norm_num [dir,Matrix.cons_val_two]
    have lo : 0 ≤ a.2 := high.le.trans h.2.1
    nlinarith only [pow_le_one₀ (n := 2) h.1.1 h.1.2,pow_le_one₀ (n := 2) lo h.2.2]
  rw [show (modelFor high).e = RayDipoleCritical.axis from rfl,RayDipoleAxis.third]
  have small : (modelFor high).α ≤ η/4 := min_le_right ..
  apply (mul_le_mul small bound (norm_nonneg _) (by positivity)).trans_lt
  change η/4*2 < a.2
  linarith only [high,h.2.1]

theorem ball (high : 0 < η) :
    ∃ r : ℝ, 0 < r ∧ ∀ᶠ t in 𝓝 (0:ℝ),
      Region sites (charges t) (closedBall 0 r) (modelFor high) := by
  obtain ⟨r,rp,ok⟩ := RayExposeExtend.uniform (q := charges 0) (M := modelFor high) off rfl rfl
  have c : Continuous (fun t => (sites,charges t)) := continuous_const.prodMk varying
  exact ⟨r,rp,c.continuousAt.eventually ok⟩

theorem unique (high : 0 < η) {t r : ℝ}
    (h : Region sites (charges t) (closedBall 0 r) (modelFor high))
    (ha : a ∈ strip η) {x y : Space} (hx : ‖x‖ ≤ r) (hy : ‖y‖ ≤ r)
    (cx : RayDirection.Critical sites (charges t) (dir a) x)
    (cy : RayDirection.Critical sites (charges t) (dir a) y) : x = y := by
  obtain ⟨bx,s,_,fx⟩ := cx
  obtain ⟨by',u,_,fy⟩ := cy
  exact RayExposeTilt.unique (c := 0) h (tilt high ha)
    (by simpa only [mem_closedBall,dist_zero_right] using hx)
    (by simpa only [mem_closedBall,dist_zero_right] using hy)
    bx by' (fx.trans (zero_add _).symm) (fy.trans (zero_add _).symm)

end
end Max.Hypotheses.PolyMax.Scratch.Diagonal.RayExposeStrip
