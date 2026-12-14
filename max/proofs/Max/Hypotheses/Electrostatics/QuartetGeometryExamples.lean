import Max.Hypotheses.Electrostatics.QuartetGeometry

/-! # Tests of the distance-ratio obstruction on the unit sphere -/

namespace Max.Hypotheses.Electrostatics.Quartet.GeometryExamples

set_option autoImplicit false
noncomputable section

attribute [local simp] Matrix.cons_val_two

abbrev Point := EuclideanSpace ℝ (Fin 3)

def plane : Set Point := {x | x 0 = 0}

def axis : Set Point := Set.range (fun t : ℝ => !₂[0, 0, t])

theorem axis_infinite : axis.Infinite := by
  apply Set.infinite_range_of_injective
  intro t s h
  simpa using congrArg (fun x : Point => x 2) h

theorem plane_escape : ¬∃ T, plane ⊆ T ∧ (IsLine T ∨ IsCircle T) := by
  let y : Point := !₂[0, 1, 0]
  let z : Point := !₂[0, 0, 1]
  rintro ⟨T, sub, shape⟩
  have zero := sub (show (0 : Point) ∈ plane by simp [plane])
  have hy := sub (show y ∈ plane by simp [y, plane])
  rcases shape with ⟨o, e, _, rfl⟩ | ⟨o, e, f, R, _, he, hf, ef, rfl⟩
  · obtain ⟨a, ha⟩ := zero
    obtain ⟨b, hb⟩ := hy
    obtain ⟨c, hc⟩ := sub (show z ∈ plane by simp [z, plane])
    have y₁ := congrArg (fun x : Point => x 1) (congrArg₂ (· - ·) hb ha)
    have z₁ := congrArg (fun x : Point => x 1) (congrArg₂ (· - ·) hc ha)
    have z₂ := congrArg (fun x : Point => x 2) (congrArg₂ (· - ·) hc ha)
    simp [y, z, ← sub_mul] at y₁ z₁ z₂
    rcases z₁ with h | h
    · simp [h] at z₂
    · simp [h] at y₁
  have eq (x : Point) (hx : x ∈ circle o e f R) : ‖x - o‖ ^ 2 = R ^ 2 := by
    obtain ⟨a, b, hab, rfl⟩ := hx
    rw [add_sub_cancel_left, norm_add_sq_real, real_inner_smul_left, real_inner_smul_right,
      ef, norm_smul, norm_smul, he, hf, Real.norm_eq_abs, Real.norm_eq_abs, mul_one, mul_one,
      sq_abs, sq_abs]
    linear_combination hab
  have h₀ := eq 0 zero
  have h₁ := eq y hy
  have h₂ := eq (-y) (sub (show -y ∈ plane by simp [y, plane]))
  simp only [zero_sub, norm_neg] at h₀
  rw [norm_sub_sq_real] at h₁
  rw [norm_sub_sq_real, norm_neg, inner_neg_left] at h₂
  have ne : y ≠ 0 := fun h => by simpa [y] using congrArg (fun x : Point => x 1) h
  linarith [sq_pos_of_ne_zero (norm_ne_zero_iff.mpr ne)]

def a : Point := !₂[1, 0, 0]
def b : Point := !₂[-1, 0, 0]
def c : Point := !₂[4/5, 0, 3/5]
def d : Point := !₂[-4/5, 0, 3/5]
def e : Point := !₂[0, 4/5, 3/5]
def f : Point := !₂[0, -4/5, 3/5]

theorem unit_sites : ∀ x ∈ ({a, b, c, d, e, f} : Set Point), ‖x‖ ^ 2 = 1 := by
  intro x hx
  simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hx
  rcases hx with rfl | rfl | rfl | rfl | rfl | rfl <;>
    norm_num [EuclideanSpace.norm_sq_eq, Fin.sum_univ_three, Real.norm_eq_abs, sq_abs,
      a, b, c, d, e, f]

private theorem ab : FixedRatio plane a b 1 := by
  refine ⟨fun h => ?_, one_pos, ?_⟩
  · norm_num [a, b] at h
  intro x hx
  change x 0 = 0 at hx
  norm_num [EuclideanSpace.dist_sq_eq, Fin.sum_univ_three, Real.dist_eq, sq_abs, a, b, hx]

/-- Two reflected pairs on the unit sphere realize the hypotheses. -/
theorem reflected :
    plane.Infinite ∧ (¬∃ T, plane ⊆ T ∧ (IsLine T ∨ IsCircle T)) ∧
      FixedRatio plane a b 1 ∧ FixedRatio plane c d 1 := by
  refine ⟨axis_infinite.mono ?_, plane_escape, ab, ?_, one_pos, ?_⟩
  · rintro _ ⟨t, rfl⟩
    simp [plane]
  · intro h
    norm_num [c, d] at h
  intro x hx
  change x 0 = 0 at hx
  norm_num [EuclideanSpace.dist_sq_eq, Fin.sum_univ_three, Real.dist_eq, sq_abs, c, d, hx]

/-- On an infinite line, two disjoint frozen pairs need not obey the cross identity. -/
theorem line_failure :
    axis.Infinite ∧ FixedRatio axis a b 1 ∧ FixedRatio axis c e 1 ∧
      dist b e ^ 2 ≠ dist a c ^ 2 := by
  have sub : axis ⊆ plane := by
    rintro _ ⟨t, rfl⟩
    simp [plane]
  refine ⟨axis_infinite, ⟨ab.distinct, one_pos, fun x hx => ab.law x (sub hx)⟩,
    ⟨?_, one_pos, ?_⟩, ?_⟩
  · intro h
    norm_num [c, e] at h
  · rintro _ ⟨t, rfl⟩
    norm_num [EuclideanSpace.dist_sq_eq, Fin.sum_univ_three, Real.dist_eq, sq_abs, c, e]
  norm_num [EuclideanSpace.dist_sq_eq, Fin.sum_univ_three, Real.dist_eq, sq_abs, a, b, c, e]

/-- With a third pair the scale inferred from the other pairs disagrees. -/
theorem six_sites_failure :
    axis.Infinite ∧ FixedRatio axis a b 1 ∧ FixedRatio axis c e 1 ∧ FixedRatio axis d f 1 ∧
      dist b c ^ 2 * dist b e ^ 2 * (dist a d ^ 2 * dist a f ^ 2) ≠
        dist b d ^ 2 * dist b f ^ 2 * (dist a c ^ 2 * dist a e ^ 2) := by
  obtain ⟨inf, hab, hce, _⟩ := line_failure
  refine ⟨inf, hab, hce, ⟨?_, one_pos, ?_⟩, ?_⟩
  · intro h
    norm_num [d, f] at h
  · rintro _ ⟨t, rfl⟩
    norm_num [EuclideanSpace.dist_sq_eq, Fin.sum_univ_three, Real.dist_eq, sq_abs, d, f]
  norm_num [EuclideanSpace.dist_sq_eq, Fin.sum_univ_three, Real.dist_eq, sq_abs, a, b, c, d, e, f]

end
end Max.Hypotheses.Electrostatics.Quartet.GeometryExamples
