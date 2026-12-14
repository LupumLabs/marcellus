import Mhd.Kyp.Hall.Locality.ContactCost

/-!
# Rigidity of the four-entry storage at harmonic contact

The cost identity fixes the entries 02 and 13 in terms of 23. The
vanishing first block evaluation then fixes 01. Thus the construction
parametrizes every solution of the scalar test at contact.
-/

namespace Mhd.Kyp.Hall.Model.Cycle.Envelope.Contact
noncomputable section

variable {s t g k u p w e y : ℝ}

private theorem mix_eq (hg : 0 < g) (hq : 0 < 1-s*t)
    (hy : y = mix s t (2/(7*g))) :
    den s t (2/(7*g))*y = -(s+2*t) := by
  have hd : 0 < den s t (2/(7*g)) := by
    unfold den
    have : 0 < 2-s*t := by linarith
    positivity
  rw [hy,mix,mul_div_cancel₀ _ hd.ne']

private theorem mix_cost (hs : 0 < s) (hg : 0 < g) (hq : 0 < 1-s*t)
    (hp : quartic s t g = 0) (hy : y = mix s t (2/(7*g))) :
    cost s t g y = 0 := by
  have hw := weight_pos hs (by linarith only [hq] : s*t < 1) hg.le
  have h : weight s t g*y + linear s t g = 0 := by
    rw [show weight s t g = 49/10*g*den s t (2/(7*g)) by
      unfold weight den
      field_simp
      ring,mul_assoc,mix_eq hg hq hy]
    unfold linear
    ring
  apply mul_left_cancel₀ hw.ne'
  rw [complete,hp,h]
  ring

private theorem vanish (hg : 0 < g) (hq : 0 < 1-s*t)
    (h : valid s (2/(7*g)) u p w e) (hc : cost s t g y = 0) :
    left s (2/(7*g)) u p w e y = 0 ∧ p = edge02 s t y e ∧ w = edge13 s t y e := by
  have he := cost_split hg s t u p w e y
  dsimp only at he
  rw [hc,mul_zero] at he
  obtain ⟨ha,hb⟩ := evaluations h t y
  have ha' := mul_nonneg hq.le ha
  have hp := mul_nonneg hq.le (sq_nonneg (p-edge02 s t y e))
  have hw := sq_nonneg (w-edge13 s t y e)
  refine ⟨(mul_eq_zero.mp (le_antisymm ?_ ha')).resolve_left hq.ne',?_,?_⟩
  · linarith only [he,hb,hp,hw]
  · apply sub_eq_zero.mp
    apply sq_eq_zero_iff.mp
    exact (mul_eq_zero.mp (le_antisymm (by linarith only [he,ha',hb,hw]) hp)).resolve_left hq.ne'
  · exact sub_eq_zero.mp (sq_eq_zero_iff.mp
      (le_antisymm (by linarith only [he,ha',hb,hp]) hw))

theorem line (hs : 0 < s) (hg : 0 < g) (hq : 0 < 1-s*t)
    (hp : quartic s t g = 0) (hy : y = mix s t (2/(7*g)))
    (h : valid s (2/(7*g)) u p w e) :
    u = edge01 s t (2/(7*g)) y e ∧ p = edge02 s t y e ∧ w = edge13 s t y e := by
  obtain ⟨ha,rfl,rfl⟩ := vanish hg hq h (mix_cost hs hg hq hp hy)
  refine ⟨?_,rfl,rfl⟩
  have hm := mix_eq hg hq hy
  unfold den at hm
  unfold left edge02 edge13 first at ha
  unfold edge01 edge02 edge13
  linear_combination (y*hm-ha)/2

end
end Mhd.Kyp.Hall.Model.Cycle.Envelope.Contact
