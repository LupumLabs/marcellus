import Mhd.Kyp.Hall.Locality.Envelope

/-!
# Selecting the minimizing frequency

At the balanced budget the depressed quartic has two equal negative
minima. Above it the linear term breaks the symmetry. A difference
identity proves global minimality directly at a right-hand critical point.
-/

namespace Mhd.Kyp.Hall.Model.Cycle.Envelope
noncomputable section

open Real

variable {s t g : ℝ}

private theorem balanced (s w : ℝ) :
    quartic s (s*(s^2-10)/28-w) (4/(4+s^2)) =
      343*(4/(4+s^2))^2*(w^2-(s^2+4)*(s^4-4*s^2+84)/784)^2-25*s^4/7 := by
  unfold quartic
  field_simp
  ring

theorem budget_guard (hs : 0 < s) (hu : s ≤ 1) (hg : 0 ≤ g)
    (h : ∀ t, s*t < 1 → 0 ≤ quartic s t g) : 4/(4+s^2) < g := by
  let w := Real.sqrt ((s^2+4)*(s^4-4*s^2+84)/784)
  have h₁ : s^2 ≤ 1 := by nlinarith
  have hw : w^2 = (s^2+4)*(s^4-4*s^2+84)/784 :=
    sq_sqrt (div_nonneg (mul_nonneg (by positivity) (by linarith [sq_nonneg (s^2)])) (by norm_num))
  let t := s*(s^2-10)/28-w
  have ht : s*t < 1 := by
    have : t ≤ 0 := sub_nonpos.mpr (le_trans
      (div_nonpos_of_nonpos_of_nonneg (mul_nonpos_of_nonneg_of_nonpos hs.le
        (by linarith)) (by norm_num)) (sqrt_nonneg _))
    exact lt_of_le_of_lt (mul_nonpos_of_nonneg_of_nonpos hs.le this) zero_lt_one
  by_contra! hbad
  have h₀ := (quartic_iff hs ht (by positivity : 0 ≤ 4/(4+s^2))).1.mpr fun y =>
    ((quartic_iff hs ht hg).1.mp (h t ht) y).trans (cost_mono ht hbad y)
  unfold t at h₀
  rw [balanced,hw,sub_self] at h₀
  linarith only [h₀,pow_pos hs 4]

private theorem tilt_pos (hs : 0 < s) (hg : 4/(4+s^2) < g) :
    0 < 28*s*((4+s^2)*g-4) := by
  have h := (div_lt_iff₀ (by positivity)).mp hg
  exact mul_pos (by positivity) (sub_pos.mpr (by rwa [mul_comm]))

private theorem center_neg (hs : 0 < s) (hu : s ≤ 1) (hg : 4/(4+s^2) < g) :
    -s/2+s/(7*g) < 0 := by
  have hb : 4/5 < g := lt_of_le_of_lt (by
    exact div_le_div_of_nonneg_left (by norm_num) (by positivity) (by nlinarith)) hg
  have hp : 0 < g := by linarith
  have : s/(7*g) < s/2 := by
    rw [div_lt_iff₀ (by positivity)]
    linarith only [hs,mul_lt_mul_of_pos_left hb hs]
  linarith

private theorem right_slope (hs : 0 < s) (hu : s ≤ 1) (hg : 0 < g) :
    0 < slope s (1/s) g := by
  have h₁ : s^2 ≤ 1 := by nlinarith
  have h₂ : s^4 ≤ 1 := by nlinarith [sq_nonneg s]
  have e : s^3/2*slope s (1/s) g =
      (343*s^2+686)*g^2+g*s^2*(98-28*s^2-49*s^4)+10*s^6+28*s^4 := by
    unfold slope
    field_simp
    ring
  apply pos_of_mul_pos_right _ (by positivity : 0 ≤ s^3/2)
  rw [e]
  have : 0 < 98-28*s^2-49*s^4 := by linarith
  positivity

theorem critical (hs : 0 < s) (hu : s ≤ 1) (hg : 4/(4+s^2) < g) :
    ∃ t, -s/2+s/(7*g) < t ∧ s*t < 1 ∧ slope s t g = 0 := by
  have hp : 0 < g := lt_trans (by positivity) hg
  let c := -s/2+s/(7*g)
  have hl : slope s c g < 0 := by
    have e : slope s c g = -(28*s*((4+s^2)*g-4)) := by
      unfold c slope
      field_simp
      ring
    rw [e]
    exact neg_neg_of_pos (tilt_pos hs hg)
  have hr := right_slope hs hu hp
  have h : c ≤ 1/s := (center_neg hs hu hg).le.trans (by positivity)
  have hc : Continuous (fun z => slope s z g) := by unfold slope; fun_prop
  obtain ⟨t,⟨ht,hb⟩,he⟩ := intermediate_value_Icc h hc.continuousOn ⟨hl.le,hr.le⟩
  refine ⟨t,ht.lt_of_ne (fun e => hl.ne (e.symm ▸ he)),?_,he⟩
  rw [mul_comm,← lt_div_iff₀ hs]
  exact hb.lt_of_ne fun e => hr.ne' (e ▸ he)

theorem minimum_gap (hs : 0 < s) (hg : 4/(4+s^2) < g) (ht : -s/2+s/(7*g) < t)
    (hd : slope s t g = 0) {z : ℝ} (hne : z ≠ t) : quartic s t g < quartic s z g := by
  have hp : 0 < g := lt_trans (by positivity) hg
  let c := -s/2+s/(7*g)
  have hu : 0 < t-c := sub_pos.mpr ht
  have e : 2*(t-c)*(quartic s z g-quartic s t g) =
      (z-t)^2*(686*g^2*(t-c)*(z+t-2*c)^2+28*s*((4+s^2)*g-4)) +
      (z-t)*(z+t-2*c)*slope s t g := by
    unfold quartic c slope
    field_simp
    ring
  rw [hd,mul_zero,add_zero] at e
  apply sub_pos.mp
  apply pos_of_mul_pos_right _ (by positivity : 0 ≤ 2*(t-c))
  rw [e]
  exact mul_pos (sq_pos_of_ne_zero (sub_ne_zero.mpr hne))
    (add_pos_of_nonneg_of_pos (by positivity) (tilt_pos hs hg))

end
end Mhd.Kyp.Hall.Model.Cycle.Envelope
