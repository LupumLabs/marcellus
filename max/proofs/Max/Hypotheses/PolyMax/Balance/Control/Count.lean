import Max.Hypotheses.PolyMax.Balance.Control.Jacobian

/-! # Counting the four exceptional points exactly

On the positive vertical axis the profile is above two at 1 and 8,
and below two at 2. A strict tangent comparison excludes three roots
at different heights up to sign.
-/

namespace Max.Hypotheses.PolyMax.Balance.Control

open Electrostatics

set_option autoImplicit false
noncomputable section

private theorem profile_one : 2 < profile 1 := by
  have h : u 1 ^ 2 = 2 := by rw [u, div_pow, a_sq, sq_abs]; norm_num
  have lt : 1 < u 1 :=
    (sq_lt_sq₀ zero_le_one (up one_ne_zero).le).mp (by rw [h]; norm_num)
  rw [profile, pow_succ, h]
  linarith [pow_pos (vp 1) 3]

private theorem profile_eight : 2 < profile 8 := by
  have h : 1 < u 8 := (sq_lt_sq₀ zero_le_one (up (by norm_num)).le).mp
    (by rw [u, div_pow, a_sq, sq_abs]; norm_num)
  have k : 4 / 5 < v 8 := (sq_lt_sq₀ (by norm_num) (vp 8).le).mp
    (by rw [v, div_pow, div_pow, a_sq, c_sq]; norm_num)
  rw [profile]
  linarith [pow_lt_pow_left₀ h zero_le_one (by decide : 3 ≠ 0),
    pow_lt_pow_left₀ k (by norm_num) (by decide : 3 ≠ 0)]

private theorem profile_continuous : ContinuousOn profile (Set.Ioi 0) := by
  intro z hz
  change 0 < z at hz
  have hn := (abs_pos.mpr hz.ne').ne'
  have hc := (cp z).ne'
  have ha : Continuous a := by unfold a; fun_prop
  have hb : Continuous c := by unfold c; fun_prop
  unfold profile u v
  exact ContinuousAt.continuousWithinAt (by fun_prop)

theorem exists_heights :
    ∃ z w : ℝ, 1 < z ∧ z < 2 ∧ 2 < w ∧ w < 8 ∧ profile z = 2 ∧ profile w = 2 := by
  have hz : ContinuousOn profile (Set.Icc 1 2) :=
    profile_continuous.mono fun _ h => zero_lt_one.trans_le h.1
  have hw : ContinuousOn profile (Set.Icc 2 8) :=
    profile_continuous.mono fun _ h => (by norm_num : (0 : ℝ) < 2).trans_le h.1
  obtain ⟨z, l, he⟩ := intermediate_value_Icc' (by norm_num) hz
    (show (2 : ℝ) ∈ Set.Icc (profile 2) (profile 1) from ⟨profile_two.le, profile_one.le⟩)
  obtain ⟨w, r, hf⟩ := intermediate_value_Icc (by norm_num) hw
    (show (2 : ℝ) ∈ Set.Icc (profile 2) (profile 8) from ⟨profile_two.le, profile_eight.le⟩)
  exact ⟨z, w, l.1.lt_of_ne (fun e => profile_one.ne' (e.symm ▸ he)),
    l.2.lt_of_ne (fun e => profile_two.ne (e ▸ he)),
    r.1.lt_of_ne (fun e => profile_two.ne (e.symm ▸ hf)),
    r.2.lt_of_ne (fun e => profile_eight.ne' (e ▸ hf)), he, hf⟩

private theorem no_middle {x y z : ℝ} (hx : x ≠ 0) (hy : y ≠ 0) (hz : z ≠ 0)
    (ex : profile x = 2) (ey : profile y = 2) (ez : profile z = 2)
    (xy : scale x < scale y) (yz : scale y < scale z) : False := by
  have a := support hy hx xy.ne'
  have b := support hy hz yz.ne
  rw [ey, ex, sub_self, mul_zero] at a
  rw [ey, ez, sub_self, mul_zero] at b
  rcases le_total (3 * slope y) 0 with h | h
  · exact a.not_ge (mul_nonneg_of_nonpos_of_nonpos h (sub_nonpos.mpr xy.le))
  exact b.not_ge (mul_nonneg h (sub_nonneg.mpr yz.le))

theorem possibilities {z w t : ℝ} (hz : 0 < z) (lt : z < w) (ht : t ≠ 0)
    (ez : profile z = 2) (ew : profile w = 2) (et : profile t = 2) :
    t = z ∨ t = -z ∨ t = w ∨ t = -w := by
  have hw := hz.trans lt
  have h := scale_lt hz lt
  have choice : scale t = scale z ∨ scale t = scale w := by
    rcases lt_trichotomy (scale t) (scale w) with l | e | r
    · exact (no_middle ht hw.ne' hz.ne' et ew ez l h).elim
    · exact .inr e
    rcases lt_trichotomy (scale t) (scale z) with l' | e' | r'
    · exact (no_middle hw.ne' ht hz.ne' ew et ez r l').elim
    · exact .inl e'
    exact (no_middle hw.ne' hz.ne' ht ew ez et h r').elim
  simpa only [scale_eq_iff, or_assoc] using choice

/-- The full exceptional set, with no omitted planar points. -/
theorem exceptional_set {z w : ℝ} (hz : 0 < z) (lt : z < w)
    (ez : profile z = 2) (ew : profile w = 2) :
    {x | Exceptional sites charges x} = {axis z, axis (-z), axis w, axis (-w)} := by
  ext x
  simp only [Set.mem_setOf_eq, Set.mem_insert_iff, Set.mem_singleton_iff]
  constructor
  · intro hx
    have e := axis_eq_of_total_zero hx.1 hx.2
    have zero : total (axis (x 2)) = 0 := by rw [← e]; exact hx.2
    have ne : x 2 ≠ 0 := by
      intro bad
      rw [bad] at e
      exact hx.1.1 4 (e.trans (by rw [site₄]; ext i; fin_cases i <;> rfl))
    rcases possibilities hz lt ne ez ew (profile_of_total ne zero) with h | h | h | h
    · exact .inl (e.trans (congrArg axis h))
    · exact .inr (.inl (e.trans (congrArg axis h)))
    · exact .inr (.inr (.inl (e.trans (congrArg axis h))))
    exact .inr (.inr (.inr (e.trans (congrArg axis h))))
  · have hw := hz.trans lt
    rintro (rfl | rfl | rfl | rfl)
    · exact vertical_root hz.ne' ez
    · exact vertical_root (neg_ne_zero.mpr hz.ne') ((profile_neg z).trans ez)
    · exact vertical_root hw.ne' ew
    exact vertical_root (neg_ne_zero.mpr hw.ne') ((profile_neg w).trans ew)

end
end Max.Hypotheses.PolyMax.Balance.Control
