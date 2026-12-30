import Max.Hypotheses.PolyMax.Scratch.SignSpread.ReplayReach
import Max.Hypotheses.PolyMax.Scratch.SignSpread.ReplayTurn

/-! # One actual incoming branch for the larger initial charge

The left-hand arc can be followed from charge 9/8 to charge 1. The two
transverse eigenvalues stay away from zero along this arc. This certifies
accessibility from the original array during the same reversal that passes
the second turn, with no appeal to genericity or a numerical continuation.
-/
namespace Max.Hypotheses.PolyMax.Scratch.SignSpread.ReplayLeft

open Electrostatics ReplaySites ReplayAxis ReplayTurn Set

set_option autoImplicit false
noncomputable section


variable {s : ℝ}

def interval := Icc (-(1:ℝ)/10) 0

theorem inside (h : s ∈ interval) : Inside s := by
  constructor <;> linarith [h.1,h.2]

theorem radius_bound (h : s ∈ interval) : 1 ≤ radius s ∧ radius s ≤ 51/50 := by
  constructor
  · apply (sq_le_sq₀ zero_le_one (radius_pos s).le).mp
    rw [radius_sq]
    nlinarith
  apply (sq_le_sq₀ (radius_pos s).le (by norm_num : (0:ℝ) ≤ 51/50)).mp
  rw [radius_sq]
  nlinarith [h.1,h.2]

theorem high : 9/8 < demand (-1/10) := by
  have h : -(1:ℝ)/10 ∈ interval := ⟨le_rfl,by norm_num⟩
  have a : (1:ℝ)^3 ≤ radius (-1/10)^3 := by gcongr; exact (radius_bound h).1
  have e : -(3:ℝ)/5 ≤ 6*(-1/10)/radius (-1/10)^3 :=
    (le_div_iff₀ (pow_pos (radius_pos _) _)).mpr (by linarith)
  unfold demand background
  linarith

theorem falling (h : s ∈ interval) (lo : s < 0) : axial s (demand s) < 0 := by
  have c : Continuous turn := continuous_iff_continuousAt.mpr fun x => (dt x).continuousAt
  have m : StrictMonoOn turn interval := by
    apply strictMonoOn_of_deriv_pos (convex_Icc ..) c.continuousOn
    rw [interior_Icc]
    intro x hx
    rw [(dt x).deriv,speed]
    have a : 0 < 1+2*x := by linarith [hx.1]
    have b : 0 < 3-28*x-20*x^2 := by nlinarith [hx.1,hx.2]
    exact sub_pos.mpr ((mul_neg_of_neg_of_pos (by linarith [hx.2] : 5*x < 0)
      (pow_pos (radius_pos _) _)).trans (mul_pos (pow_pos a _) b))
  have v := m h (show (0:ℝ) ∈ interval from ⟨by norm_num,le_rfl⟩) lo
  rw [factor (inside h)]
  exact mul_neg_of_pos_of_neg (ReplayTurn.pos (inside h))
    (v.trans_eq (by norm_num [turn,radius]))

theorem cont : ContinuousOn demand interval :=
  fun _ h => (ReplayCalculus.dd (inside h)).continuousAt.continuousWithinAt

theorem down : StrictAntiOn demand interval := by
  apply strictAntiOn_of_deriv_neg (convex_Icc ..) cont
  rw [interior_Icc]
  intro s hs
  have h := Ioo_subset_Icc_self hs
  rw [(ReplayCalculus.dd (inside h)).deriv]
  exact mul_neg_of_pos_of_neg (pow_pos (sub_pos.mpr (inside h).2) _) (falling h hs.2)

theorem regular (h : s ∈ interval) (lo : s < 0) (a : 1 ≤ demand s)
    (b : demand s ≤ 9/8) : Nondegenerate p (q (demand s)) (point s) := by
  have r := radius_bound h
  have d : 0 < demand s := zero_lt_one.trans_le a
  have l : 0 < 1-s := by linarith
  have k : 0 < s+1/2 := by linarith [h.1]
  have g := radius_pos s
  refine ReplaySign.regular (root (inside h)) (inside h) (falling h lo).ne ?_ ?_
  · have t : base s (demand s) + 6/radius s^3 ≤ (9/8)/1^3 + (1/4)/(2/5)^3 + 6/1^3 := by
      unfold base
      gcongr <;> linarith [h.1,r.1]
    have u : 18/(51/50)^5 ≤ 18/radius s^5 := by gcongr; exact r.2
    exact (sub_neg.mpr (t.trans_lt (lt_of_lt_of_le (by norm_num) u))).ne
  unfold normal base
  positivity

end
end Max.Hypotheses.PolyMax.Scratch.SignSpread.ReplayLeft
