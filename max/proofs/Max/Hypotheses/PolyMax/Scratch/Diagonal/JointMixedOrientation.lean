import Max.Hypotheses.PolyMax.Scratch.Diagonal.JointMixedCrossings
import Max.Hypotheses.PolyMax.Scratch.Diagonal.JointMixedTurn

/-! # Two distinct starts at one transverse terminal have opposite signs

A shifted inverse chart provides a real height on the target line.
The two components fill its punctured interval. Both approach from
below. Equal starting orientations would force the derivative to have
one strict sign throughout that punctured interval, even if it vanishes
to high order at the center.
-/
namespace Max.Hypotheses.PolyMax.Scratch.Diagonal.JointMixedOrientation

open Electrostatics Level RayChart RayEnd RayCapacity RayTransverse RayDirection
open JointMixedSlope
open JointMixedCrossings
open Set Filter Topology Metric
open scoped Classical

set_option autoImplicit false
noncomputable section

variable {n : ℕ} {p : Fin n → Space} {q : Fin n → ℝ} {c x : Space} {R : ℝ}
  {e : OpenPartialHomeomorph Space Space} {L : Space →L[ℝ] ℝ}
  {a b : locus p q (path c R)} {s : ℝ}

theorem chain {u v w : ℝ} (uv : 0 < u*v) (vw : 0 < v*w) : 0 < u*w := by
  rcases mul_pos_iff.mp uv with ⟨hu,hv⟩|⟨hu,hv⟩
  · exact mul_pos hu (pos_of_mul_pos_right vw hv.le)
  exact mul_pos_of_neg_of_neg hu (neg_of_mul_pos_right vw hv.le)

theorem sign (cov : covers e x b s) (agree : 0 < volume a * volume b) :
    0 < volume a * (fderiv ℝ (field p q) (e.symm (axis e x c s))).det := by
  obtain ⟨z,hz,inside,eq⟩ := cov
  rw [← eq,e.left_inv inside]
  exact chain agree (RayChart.orientation hz)

theorem ratio {a b d e : ℝ} (ab : 0 < a*b) (de : 0 < d*e) : 0 < a*d*(b/e) := by
  rw [← mul_div_assoc,mul_right_comm,show a*b*d/e = a*b*(d/e) by ring]
  apply mul_pos ab
  rcases mul_pos_iff.mp de with h|h
  · exact div_pos h.1 h.2
  exact div_pos_of_neg_of_neg h.1 h.2

theorem opposite (hc : c ≠ 0) (hr : 0 < R) (tr : Transverse p q c x)
    (ha : Reaches a 1 x) (hb : Reaches b 1 x) (same : time a = time b)
    (ne : a ≠ b) : volume a * volume b < 0 := by
  by_contra! low
  have agree := lt_of_le_of_ne low (mul_ne_zero (RayChart.live a) (RayChart.live b)).symm
  obtain ⟨L,e,hx,form,nz⟩ := JointMixedChart.choose ha.1.1 tr
  let y := fun s => e.symm (axis e x c s)
  let g := fun s => (fderiv ℝ (field p q) (y s)).det / (matrix p q c L (y s)).det
  have near := JointMixedChart.interval ha.1.1 hx form nz
  refine JointMixedTurn.impossible (height e x c L) g (volume a * (matrix p q c L x).det)
    (near.mono fun _ h => h.2) ?_
  filter_upwards [both hc hr hx form ha hb same ne,near.filter_mono nhdsWithin_le_nhds]
    with t ht h
  rw [center hx]
  rcases ht with u|v
  · exact ⟨below hc hr form ha u,ratio (sign u (mul_self_pos.mpr (RayChart.live a))) h.1⟩
  exact ⟨below hc hr form hb v,ratio (sign v agree) h.1⟩

end
end Max.Hypotheses.PolyMax.Scratch.Diagonal.JointMixedOrientation
