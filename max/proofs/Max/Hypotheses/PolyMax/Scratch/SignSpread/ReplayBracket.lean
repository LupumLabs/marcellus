import Max.Hypotheses.PolyMax.Scratch.SignSpread.ReplayTurn

/-! # A second simple turning point before removal of the charge

All inequalities are strict and use rational endpoints. The height of the
second turn lies strictly between 1 and 9/8. The same descending reversal
therefore passes this point before it passes the rational fold.
-/
namespace Max.Hypotheses.PolyMax.Scratch.SignSpread.ReplayBracket

open ReplaySites ReplayAxis ReplayTurn Set

set_option autoImplicit false
noncomputable section


variable {s : ℝ}

def Band (s : ℝ) := 4/25 < s ∧ s < 1/6

theorem inside (h : Band s) : Inside s := by
  constructor <;> linarith [h.1,h.2]

theorem negative (h : Band s) : speed s < 0 := by
  have a : 0 < s := by linarith [h.1]
  have b : 3-28*s-20*s^2 < 0 := by linarith [h.1,sq_nonneg s]
  have c := radius_pos s
  exact sub_neg.mpr ((mul_neg_of_pos_of_neg (by positivity) b).trans (by positivity))

theorem bounds (h : Band s) : 1 < demand s ∧ demand s < 9/8 := by
  have a : 0 < s := by linarith [h.1]
  have b : 1 ≤ radius s :=
    (sq_le_sq₀ zero_le_one (radius_pos s).le).mp (by rw [radius_sq]; nlinarith)
  have c : radius s < 51/50 :=
    (sq_lt_sq₀ (radius_pos s).le (by norm_num : (0:ℝ) ≤ 51/50)).mp
      (by rw [radius_sq]; nlinarith [h.2])
  have l : (5/6)^2 < (1-s)^2 := by gcongr; linarith [h.2]
  have r : (1-s)^2 < (21/25)^2 := by gcongr <;> linarith [h.1,h.2]
  have y : (1/4)/(2/3)^2 + 6*(4/25)/(51/50)^3 < background s := by
    unfold background
    gcongr <;> linarith [h.1,h.2]
  have z : background s < (1/4)/(33/50)^2 + 6*(1/6)/1^3 := by
    unfold background
    gcongr <;> linarith [h.1,h.2]
  unfold demand
  constructor
  · calc
      1 < (5/6:ℝ)^2 * ((1/4)/(2/3)^2 + 6*(4/25)/(51/50)^3) := by norm_num
      _ < _ := by gcongr
  calc
    _ < (21/25:ℝ)^2 * ((1/4)/(33/50)^2 + 6*(1/6)/1^3) := by
      have hb : 0 < background s := lt_trans (by norm_num) y
      gcongr
    _ < _ := by norm_num

theorem exists_turn : ∃ s, Band s ∧ turn s = 0 := by
  have lo : 0 < turn (4/25) := by
    unfold turn
    apply sub_pos.mpr
    apply (sq_lt_sq₀ (by have := radius_pos (4/25); positivity) (by norm_num)).mp
    rw [← pow_mul,show 5*2 = 2*5 by decide,pow_mul,radius_sq]
    norm_num
  have hi : turn (1/6) < 0 := by
    unfold turn
    apply sub_neg.mpr
    apply (sq_lt_sq₀ (by norm_num) (by have := radius_pos (1/6); positivity)).mp
    rw [← pow_mul (radius (1/6)),show 5*2 = 2*5 by decide,pow_mul,radius_sq]
    norm_num
  have c : Continuous turn := continuous_iff_continuousAt.mpr fun s => (dt s).continuousAt
  obtain ⟨s,h,e⟩ := intermediate_value_Icc' (by norm_num : (4:ℝ)/25 ≤ 1/6)
    c.continuousOn (show (0:ℝ) ∈ Icc _ _ from ⟨hi.le,lo.le⟩)
  exact ⟨s,⟨h.1.lt_of_ne (by rintro rfl; exact lo.ne' e),
    h.2.lt_of_ne (by rintro rfl; exact hi.ne e)⟩,e⟩

end
end Max.Hypotheses.PolyMax.Scratch.SignSpread.ReplayBracket
