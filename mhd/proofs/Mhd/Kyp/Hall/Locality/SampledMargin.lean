import Mhd.Kyp.Hall.Locality.SampledEndpoint
import Mhd.Kyp.Hall.Locality.SampledLimit

/-!
# A sampled margin from a quadratic rate budget

A finite bound on the normalized rate buys a uniform margin in the
scalar problem. It is enough to control rules of mass at most seven.
-/

namespace Mhd.Kyp.Hall.Model.Cycle.Sampled
noncomputable section

open Mhd.HallCycle Mhd.Kyp.Hall.Locality.CosineExchange
open Mhd.Certificates.Polynomial.SignedMoments
open Mhd.Certificates.Polynomial.SignedMoments.Exchange

variable {m R : ℕ} {c l : ℝ}

/-- Slack available at every size, with no compactness argument. -/
def slack (c : ℝ) := 1/(6000*(1+c^2))

theorem slack_pos (c : ℝ) : 0 < slack c := by unfold slack; positivity

private theorem slack_le (c : ℝ) : slack c ≤ 1/6000 := by
  unfold slack
  exact one_div_le_one_div_of_le (by norm_num) (by nlinarith only [sq_nonneg c])

private theorem enough {M : ℝ} (h : 6 < M)
    (hb : 75*(5/14)^4 ≤ 16*c^2*(M+1)*(M-6)) : 1 < M*(1/6-slack c) := by
  rcases le_total M 7 with hu|hu
  · have he := mul_le_mul_of_nonneg_right (show M+1 ≤ 8 by linarith only [hu])
      (mul_nonneg (sq_nonneg c) (sub_nonneg.mpr h.le))
    unfold slack
    field_simp
    linarith only [h,hu,hb,he]
  have hl := slack_le c
  linarith only [hu,hl,mul_le_mul_of_nonneg_left hl (show 0 ≤ M by linarith)]

theorem passes_budget [NeZero (2*m)] {B : Storage m} (hm : 3 ≤ m) (hs : LiveSymm B)
    (hw : Weak 0 l B) (hr : Radius R B) (hc : |l| ≤ c*(m:ℝ)^2) :
    PassesAt m (R/2+1) (1/6-slack c) := by
  apply (strict_iff (node_injective m) (fun i => (node_lt_one i).ne)
    (show 0 < 1/6-slack c by linarith only [slack_le c])).mpr
  intro s hcard
  have h := rule_moments (node_injective m) hcard
  exact enough (mass_gt_six hm hs hw hr h) (mass_gap hm hs hw hr h hc)

theorem fraction_upper : fraction ≤ 161/200 := by
  obtain ⟨_,_,B,hr,hs,hw⟩ := local_subset _ _ (stencil_mem (m := 200) (by decide))
  have h := necessary (by decide : 3 ≤ 200) hs hw hr
  have hu : 2*(scalarDegree 200:ℝ) ≤ 160 := by
    exact_mod_cast (show 2*scalarDegree 200 ≤ 160 from h)
  have ha := (fraction_bounds (by decide : 0 < 200)).2
  push_cast at ha
  linarith only [ha,hu]

end
end Mhd.Kyp.Hall.Model.Cycle.Sampled
