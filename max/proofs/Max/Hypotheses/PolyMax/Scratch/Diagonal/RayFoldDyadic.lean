import Max.Hypotheses.PolyMax.Scratch.Diagonal.RayFoldWeight

/-! # Majorizing the fold ratio without a field floor

Write u for field magnitude, h for a lower bound attained or approached
on the patch and s for its linear scale. The cubic denominator is paid
by three planar series. The h contribution disappears exactly at h=0.
-/

namespace Max.Hypotheses.PolyMax.Scratch.Diagonal.RayFoldDyadic

open RaySurface RayRadial RayFoldWeight
open scoped ENNReal

set_option autoImplicit false
noncomputable section

variable {v : Space} {h s a : ℝ} {k : Fin 3}

theorem term (R : ℕ → ℝ) (j : ℕ) (ok : ‖v‖ ≤ R j) (k : Fin 3) :
    ENNReal.ofReal (1/(2^j * (R j)^2)) ≤ series R (drop k v) := by
  apply le_trans _ (ENNReal.le_tsum (f := fun n => box (R n) n (drop k v)) j)
  rw [box,Set.indicator_of_mem (mem ok k)]

theorem high (hp : 0 ≤ h) (hu : h ≤ ‖v‖) (k : Fin 3) :
    ∃ w : ℝ, 0 ≤ w ∧ ENNReal.ofReal w ≤ series (out h) (drop k v) ∧
      h ≤ 4*w*‖v‖^3 := by
  rcases hp.eq_or_lt with z|pos
  · exact ⟨0,le_rfl,by simp,by simp [← z]⟩
  obtain ⟨j,a,b⟩ := exists_nat_pow_near ((one_le_div pos).mpr hu) one_lt_two
  rw [le_div_iff₀ pos] at a
  rw [div_lt_iff₀ pos] at b
  refine ⟨_,by unfold out; positivity,term (out h) j b.le k,?_⟩
  apply le_trans _ (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) a 3)
    (by unfold out; positivity))
  rw [out,pow_succ (2:ℝ) j]
  exact le_of_eq (by field_simp; norm_num)

theorem low (up : 0 < ‖v‖) (hu : ‖v‖ ≤ s) (k : Fin 3) :
    ∃ w : ℝ, 0 ≤ w ∧ ENNReal.ofReal w ≤ series (inward s) (drop k v) ∧
      1 ≤ 2*w*s*‖v‖ := by
  have sp := up.trans_le hu
  obtain ⟨j,a,b⟩ := exists_nat_pow_near ((one_le_div up).mpr hu) one_lt_two
  rw [le_div_iff₀ up,mul_comm] at a
  rw [div_lt_iff₀ up,pow_succ] at b
  have hit : ‖v‖ ≤ inward s j := (le_div_iff₀ (by positivity)).mpr a
  refine ⟨_,by unfold inward; positivity,term (inward s) j hit k,?_⟩
  rw [inward]
  field_simp
  linarith only [b]

theorem control (hp : 0 ≤ h) (sp : 0 < s) (up : 0 < ‖v‖) (hu : h ≤ ‖v‖)
    (near : a*s ≤ h*s + 9*‖v‖^2) (far : a ≤ h+s) (k : Fin 3) :
    ∃ w : ℝ, 0 ≤ w ∧ ENNReal.ofReal w ≤ weight h s (drop k v) ∧
      32*a ≤ w*‖v‖^3 := by
  obtain ⟨u,np,fee,le⟩ := high hp hu k
  have aux : ∃ t : ℝ, 0 ≤ t ∧ ENNReal.ofReal t ≤
      series (out s) (drop k v) + series (inward s) (drop k v) ∧
      a ≤ h + 18*t*‖v‖^3 := by
    rcases le_total ‖v‖ s with small|large
    · obtain ⟨t,tn,c,pay⟩ := low up small k
      refine ⟨t,tn,c.trans le_add_self,le_of_mul_le_mul_right ?_ sp⟩
      linarith only [near,mul_le_mul_of_nonneg_right pay (sq_nonneg ‖v‖)]
    obtain ⟨t,tn,c,pay⟩ := high sp.le large k
    exact ⟨t,tn,c.trans le_self_add,by linarith only [far,pay,sp]⟩
  obtain ⟨t,tn,c,pay⟩ := aux
  refine ⟨1024*(u+t),by positivity,?_,?_⟩
  · rw [weight,add_assoc,ENNReal.ofReal_mul (by norm_num),ENNReal.ofReal_add np tn]
    norm_num
    exact mul_le_mul_right (add_le_add fee c) _
  linarith only [pay,le,mul_nonneg np (pow_nonneg up.le 3),
    mul_nonneg tn (pow_nonneg up.le 3)]

end
end Max.Hypotheses.PolyMax.Scratch.Diagonal.RayFoldDyadic
