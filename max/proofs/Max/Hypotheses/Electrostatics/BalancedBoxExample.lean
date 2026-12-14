import Max.Hypotheses.Electrostatics.BalancedBoxes

/-! # The central rectangle in the one-box control -/

namespace Max.Hypotheses.Electrostatics.Balanced.Central

set_option autoImplicit false
noncomputable section

def Q (z : (ℝ × ℝ) × ℝ) : ℝ :=
  100 * (z.1.1 ^ 2 + z.1.2 ^ 2 + (z.2 - 1 / 2) ^ 2)

private theorem edge {x y : ℝ}
    (h : margin (-3/25, -3/25) (3/25, 3/25) (x, y) = 0) :
    36 / 25 ≤ restrict Q (x, y) := by
  have wall : x = -3/25 ∨ x = 3/25 ∨ y = -3/25 ∨ y = 3/25 := by
    simp only [margin, min_def] at h
    split_ifs at h <;> grind
  simp only [restrict, Q]
  have hz := sq_nonneg (height x y - 1 / 2)
  rcases wall with rfl | rfl | rfl | rfl <;> nlinarith

def box : Box Q (99/100) (101/100) where
  lo := (-3/25, -3/25)
  hi := (3/25, 3/25)
  witness := (0, 0)
  inside := by norm_num [margin]
  contained := by
    rintro ⟨x, y⟩ h
    simp only [margin, le_min_iff, sub_nonneg] at h
    have hx : |x| ≤ 3/25 := abs_le.mpr ⟨by linarith [h.1.1], h.1.2⟩
    have hy : |y| ≤ 3/25 := abs_le.mpr ⟨by linarith [h.2.1], h.2.2⟩
    change |x| + |y| < 1
    linarith
  low := by norm_num [restrict, Q, center.height_eq]
  high := fun _ e => lt_of_lt_of_le (by norm_num : (101 : ℝ)/100 < 36/25) (edge e)

theorem level {s : ℝ} (hs : s ∈ Set.Icc (99/100) (101/100)) :
    Nonempty (Unit ↪ ConnectedComponents {p // p ∈ diamond ∧ restrict Q p = s}) :=
  box_components (fun _ => box) (by unfold Q; fun_prop) (fun _ _ => Subsingleton.elim _ _)
    (S := {s}) (Set.singleton_subset_iff.mpr hs.2) ⟨s, rfl, hs⟩

end
end Max.Hypotheses.Electrostatics.Balanced.Central
