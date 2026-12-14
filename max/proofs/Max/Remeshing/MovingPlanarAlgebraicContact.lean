import Max.Remeshing.MovingPlanar
import Mathlib.NumberTheory.Real.Irrational
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith

/-! A rational affine pair of edges whose first contact time is irrational. -/

namespace Max.MovingPlanar.AlgebraicContact

set_option autoImplicit false

def A : Trajectory := ⟨(-1, 0), (-1, 1)⟩

def B : Trajectory := ⟨(1, -1 / 2), (2, -3 / 2)⟩

def C : Trajectory := ⟨(0, 0), (0, 0)⟩

def D : Trajectory := ⟨(0, 1), (0, 1)⟩

noncomputable def firstTime : ℝ := Real.sqrt (1 / 2)

private theorem A_position (t : ℝ) : A.position t = (-1, t) := by
  simp [A, Trajectory.position, segmentPoint]

private theorem B_position (t : ℝ) : B.position t = (1 + t, -t - 1 / 2) := by
  apply Prod.ext <;> dsimp [B, Trajectory.position, segmentPoint] <;> push_cast <;> ring

private theorem C_position (t : ℝ) : C.position t = (0, 0) := by
  simp [C, Trajectory.position, segmentPoint]

private theorem D_position (t : ℝ) : D.position t = (0, 1) := by
  simp [D, Trajectory.position, segmentPoint]

theorem contact_polynomial : orientPoly A B C = ⟨1 / 2, 0, -1⟩ := by
  norm_num [orientPoly, A, B, C, Trajectory.velocity]

theorem firstTime_root : 2 * firstTime ^ 2 - 1 = 0 := by
  have h := Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 1 / 2)
  unfold firstTime
  linarith only [h]

theorem firstTime_bracket : 7 / 10 < firstTime ∧ firstTime < 3 / 4 := by
  exact ⟨(Real.lt_sqrt (by norm_num)).mpr (by norm_num), (Real.sqrt_lt (by norm_num) (by norm_num)).mpr (by norm_num)⟩

theorem firstTime_irrational : Irrational firstTime := by
  have h : Irrational (Real.sqrt ((1 / 2 : ℚ) : ℝ)) :=
    (irrational_sqrt_ratCast_iff_of_nonneg (by decide +kernel)).mpr (by decide +kernel)
  simpa [firstTime] using h

/-- The point of the moving line at horizontal coordinate zero. -/
theorem vertical_section (t : ℝ) (ht : 0 ≤ t) :
    segmentPoint (A.position t) (B.position t) (1 / (2 + t)) = (0, (t ^ 2 - 1 / 2) / (2 + t)) := by
  rw [A_position, B_position]
  have nonzero : 2 + t ≠ 0 := by linarith
  apply Prod.ext <;> dsimp [segmentPoint] <;> field_simp [nonzero] <;> ring

private theorem fixed_section (t v : ℝ) : segmentPoint (C.position t) (D.position t) v = (0, v) := by
  rw [C_position, D_position]
  simp [segmentPoint]

/-- The supporting lines have a unique pair of parameters throughout the step. -/
theorem contact_parameters (t u v : ℝ) (ht : 0 ≤ t) :
    segmentPoint (A.position t) (B.position t) u = segmentPoint (C.position t) (D.position t) v ↔
      u = 1 / (2 + t) ∧ v = (t ^ 2 - 1 / 2) / (2 + t) := by
  constructor
  · intro equal
    have x := congrArg Prod.fst equal
    rw [A_position, B_position, fixed_section] at x
    dsimp [segmentPoint] at x
    have hu : u = 1 / (2 + t) := (eq_div_iff (by linarith : 2 + t ≠ 0)).mpr (by linarith only [x])
    rw [hu, vertical_section t ht, fixed_section] at equal
    exact ⟨hu, (congrArg Prod.snd equal).symm⟩
  · rintro ⟨rfl, rfl⟩
    rw [vertical_section t ht, fixed_section]

/-- On the whole closed unit step the contact times form the interval beginning at `√(1/2)`. -/
theorem contact_iff (t : ℝ) (nonneg : 0 ≤ t) (within : t ≤ 1) :
    Intersect (A.position t) (B.position t) (C.position t) (D.position t) ↔ firstTime ≤ t := by
  have den : 0 < 2 + t := by linarith
  constructor
  · rintro ⟨p, ⟨u, _, _, hu⟩, ⟨v, hv, _, heq⟩⟩
    have params := (contact_parameters t u v nonneg).mp (hu.trans heq.symm)
    rw [params.2] at hv
    apply (Real.sqrt_le_left nonneg).mpr
    have h := (le_div_iff₀ den).mp hv
    linarith only [h]
  · intro hit
    have square := (Real.sqrt_le_left nonneg).mp hit
    have below : (t ^ 2 - 1 / 2) / (2 + t) ≤ 1 := by
      apply (div_le_one₀ den).mpr
      nlinarith only [mul_nonneg nonneg (sub_nonneg.mpr within)]
    exact ⟨_, ⟨_, by positivity, (div_le_one₀ den).mpr (by linarith), vertical_section t nonneg⟩,
      ⟨_, div_nonneg (sub_nonneg.mpr square) den.le, below, fixed_section t _⟩⟩

theorem first_contact_parameters (u v : ℝ) :
    segmentPoint (A.position firstTime) (B.position firstTime) u =
      segmentPoint (C.position firstTime) (D.position firstTime) v ↔
      u = 1 / (2 + firstTime) ∧ v = 0 := by
  have ht : 0 ≤ firstTime := Real.sqrt_nonneg _
  rw [contact_parameters firstTime u v ht, show firstTime ^ 2 - 1 / 2 = 0 by linarith only [firstTime_root], zero_div]

/-- The point shared by the two closed edges at first contact is exactly the fixed endpoint `C`. -/
theorem first_contact_point {p : Point ℝ} (moving : OnSegment (A.position firstTime) (B.position firstTime) p)
    (fixed : OnSegment (C.position firstTime) (D.position firstTime) p) : p = C.position firstTime := by
  obtain ⟨u, _, _, hu⟩ := moving
  obtain ⟨v, _, _, hv⟩ := fixed
  have params := (first_contact_parameters u v).mp (hu.trans hv.symm)
  simpa [params.2] using hv.symm

/-- The irrational time is the least contact time of the two edges on the closed step. -/
theorem firstTime_isLeast : IsLeast
    {t : ℝ | t ∈ Set.Icc 0 1 ∧ Intersect (A.position t) (B.position t) (C.position t) (D.position t)}
    firstTime := by
  have interval : firstTime ∈ Set.Icc (0 : ℝ) 1 := by
    obtain ⟨lo, hi⟩ := firstTime_bracket
    exact ⟨by linarith, by linarith⟩
  exact ⟨⟨interval, (contact_iff firstTime interval.1 interval.2).mpr le_rfl⟩,
    fun _ ⟨bounds, hit⟩ => (contact_iff _ bounds.1 bounds.2).mp hit⟩

end Max.MovingPlanar.AlgebraicContact
