import Max.Hypotheses.Electrostatics.FourCapsBounds
import Mathlib.Tactic.FinCases

/-! # An explicit positive profile with four separated high regions

Use the three equatorial unit directions at angles 0, 120 and 240 degrees.
Their projections sum to zero. The second moment determines the absolute height.
Below the separating latitude, two projections can tie for first place only
on one of the three low bisectors.
-/

namespace Max.Hypotheses.Electrostatics.FourCaps

set_option autoImplicit false
noncomputable section

attribute [local simp] Matrix.cons_val_two

def north : Point := !₂[0, 0, 1]

def direction : Fin 3 → Point :=
  ![!₂[1, 0, 0], !₂[-1/2, Real.sqrt 3 / 2, 0], !₂[-1/2, -Real.sqrt 3 / 2, 0]]

def sources (i : Fin 3) : Point :=
  (3 / 8 : ℝ) • direction i + (3 / 4 : ℝ) • north

def value := profile sources (fun _ => 1)

def height (p : Point) := inner ℝ north p

def projection (p : Point) (i : Fin 3) := inner ℝ (direction i) p

theorem north_sq : inner ℝ north north = 1 := by
  rw [PiLp.inner_apply]
  norm_num [north, RCLike.inner_apply, Fin.sum_univ_three]

theorem orthogonal (i : Fin 3) : inner ℝ (direction i) north = 0 := by
  fin_cases i <;> norm_num [direction, north, PiLp.inner_apply, RCLike.inner_apply,
    Fin.sum_univ_three]

theorem direction_inner (i j : Fin 3) :
    inner ℝ (direction i) (direction j) = if i = j then 1 else -1/2 := by
  rw [PiLp.inner_apply]
  fin_cases i <;> fin_cases j <;>
    norm_num [direction, Fin.ext_iff, RCLike.inner_apply, Fin.sum_univ_three] <;>
    nlinarith [Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 3)]

theorem sources_norm_sq (i : Fin 3) : ‖sources i‖ ^ 2 = 45 / 64 := by
  rw [← real_inner_self_eq_norm_sq]
  simp only [sources, inner_add_left, inner_add_right, inner_smul_right, real_inner_smul_left,
    direction_inner, north_sq, orthogonal, real_inner_comm (direction i) north]
  norm_num

theorem sources_inside (i : Fin 3) : ‖sources i‖ < 1 := by
  nlinarith [sources_norm_sq i]

theorem sources_independent : LinearIndependent ℝ sources := by
  rw [Fintype.linearIndependent_iff]
  intro g hg i
  have hz := congrArg (inner ℝ north) hg
  have hi := congrArg (inner ℝ (direction i)) hg
  simp only [Fin.sum_univ_three, sources, inner_add_right, inner_smul_right, inner_zero_right,
    north_sq, orthogonal, direction_inner, real_inner_comm (direction 0) north,
    real_inner_comm (direction 1) north, real_inner_comm (direction 2) north] at hz hi
  fin_cases i <;> norm_num [Fin.ext_iff] at hi ⊢ <;> linarith!

theorem value_continuous : ContinuousOn value (Metric.sphere 0 1) := by
  unfold value profile
  refine continuousOn_finsetSum _ fun i _ => ContinuousOn.div continuousOn_const
    (((continuousOn_const.sub (continuousOn_const.inner continuousOn_id)).sqrt).pow _) ?_
  intro p hp
  rw [Metric.mem_sphere, dist_zero_right] at hp
  have h := norm_inner_le_norm (𝕜 := ℝ) (sources i) p
  rw [Real.norm_eq_abs, hp, mul_one] at h
  have pos := sub_pos.mpr ((le_abs_self _).trans_lt (h.trans_lt (sources_inside i)))
  exact pow_ne_zero _ (Real.sqrt_pos.mpr pos).ne'

private theorem cycle (f : Fin 3 → ℝ) (i : Fin 3) :
    ∑ j, f j = f i + f (i + 1) + f (i + 2) := by
  rw [← Equiv.sum_comp (Equiv.addLeft i) f, Fin.sum_univ_three]
  simp

theorem value_eq (p : Point) (i : Fin 3) :
    value p =
      kernel (1 - 3 / 4 * height p - 3 / 8 * projection p i) +
      kernel (1 - 3 / 4 * height p - 3 / 8 * projection p (i + 1)) +
      kernel (1 - 3 / 4 * height p - 3 / 8 * projection p (i + 2)) := by
  have e (j) : 1 - inner ℝ (sources j) p =
      1 - 3 / 4 * height p - 3 / 8 * projection p j := by
    rw [sources, inner_add_left, real_inner_smul_left, real_inner_smul_left, projection, height]
    ring
  unfold value profile
  rw [cycle _ i]
  simp only [e, kernel]

private theorem moments {p : Point} (hp : p ∈ Metric.sphere 0 1) (i : Fin 3) :
    projection p i + projection p (i + 1) + projection p (i + 2) = 0 ∧
    projection p i ^ 2 + projection p (i + 1) ^ 2 + projection p (i + 2) ^ 2 =
      3 / 2 * (1 - height p ^ 2) := by
  rw [← cycle (projection p) i, ← cycle (fun j => projection p j ^ 2) i]
  rw [Metric.mem_sphere, dist_zero_right] at hp
  have hs := congrArg (fun t : ℝ => t ^ 2) hp
  simp [EuclideanSpace.norm_sq_eq, Fin.sum_univ_three, Real.norm_eq_abs] at hs
  norm_num [Fin.sum_univ_three, projection, direction, height, north, PiLp.inner_apply,
    RCLike.inner_apply]
  constructor
  · ring
  · linear_combination (3/2) * hs + (p 1 ^ 2 / 2) *
      Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 3)

theorem low_latitude {p : Point} (hp : p ∈ Metric.sphere 0 1) (hz : height p = latitude) :
    value p < level := by
  obtain ⟨sum, sq⟩ := moments hp 0
  rw [value_eq p 0, hz]
  apply latitude_bound sum
  rw [sq, hz, latitude]
  norm_num

private theorem tie {a b c z : ℝ} (sum : a + b + c = 0)
    (sq : a ^ 2 + b ^ 2 + c ^ 2 = 3 / 2 * (1 - z ^ 2))
    (hz : z ≤ latitude) (e : a = b) (le : c ≤ a) :
    kernel (1 - 3 / 4 * z - 3 / 8 * a) + kernel (1 - 3 / 4 * z - 3 / 8 * b) +
    kernel (1 - 3 / 4 * z - 3 / 8 * c) < level := by
  subst b
  have hc : c = -(2 * a) := by linarith
  rw [hc] at sq ⊢
  rw [← two_mul, show 3 / 8 * a = 3 / 16 * (2 * a) by ring, mul_neg, sub_neg_eq_add]
  exact bisector_bound (by linarith) hz (by linarith)

/-- Each region is described by a positive margin. The northern region is
indexed by `none`, each exterior sector by its winning projection. -/
def margin : Option (Fin 3) → Point → ℝ
  | none, p => height p - latitude
  | some i, p => min (latitude - height p)
      (projection p i - max (projection p (i + 1)) (projection p (i + 2)))

theorem margin_continuous (i : Option (Fin 3)) : Continuous (margin i) := by
  cases i <;> unfold margin <;> simp only [height, projection] <;> fun_prop

theorem low_boundary {p : Point} (hp : p ∈ Metric.sphere 0 1)
    (i : Option (Fin 3)) (h : margin i p = 0) : value p < level := by
  cases i with
  | none => exact low_latitude hp (sub_eq_zero.mp h)
  | some i =>
    simp only [margin] at h
    have hz : height p ≤ latitude := sub_nonneg.mp (h.ge.trans (min_le_left _ _))
    rcases hz.eq_or_lt with hz | hz
    · exact low_latitude hp hz
    have e : projection p i = max (projection p (i + 1)) (projection p (i + 2)) := by
      rcases min_choice (latitude - height p)
        (projection p i - max (projection p (i + 1)) (projection p (i + 2))) with h' | h'
      · linarith
      exact sub_eq_zero.mp (h'.symm.trans h)
    obtain ⟨sum, sq⟩ := moments hp i
    rw [value_eq p i]
    rcases le_total (projection p (i + 2)) (projection p (i + 1)) with le | le
    · rw [max_eq_left le] at e
      exact tie sum sq hz.le e (le.trans_eq e.symm)
    · rw [max_eq_right le] at e
      rw [add_right_comm]
      exact tie (by linarith) (by linarith) hz.le e (le.trans_eq e.symm)

theorem sector_iff {p : Point} {i : Fin 3} :
    0 < margin (some i) p ↔
      height p < latitude ∧ ∀ j, j ≠ i → projection p j < projection p i := by
  simp only [margin, lt_min_iff, sub_pos, max_lt_iff]
  refine and_congr_right fun _ => ⟨fun h j ne => ?_, fun h => ⟨h _ ?_, h _ ?_⟩⟩
  · have : j = i + 1 ∨ j = i + 2 := by revert ne; fin_cases i <;> fin_cases j <;> decide
    rcases this with rfl | rfl
    · exact h.1
    · exact h.2
  · fin_cases i <;> decide
  · fin_cases i <;> decide

theorem disjoint {p : Point} {i j : Option (Fin 3)} (hi : 0 < margin i p)
    (hj : 0 < margin j p) : i = j := by
  cases i <;> cases j
  · rfl
  · exact ((sector_iff.mp hj).1.not_ge (sub_pos.mp hi).le).elim
  · exact ((sector_iff.mp hi).1.not_ge (sub_pos.mp hj).le).elim
  · congr 1
    by_contra ne
    exact ((sector_iff.mp hi).2 _ (Ne.symm ne)).not_ge ((sector_iff.mp hj).2 _ ne).le

end
end Max.Hypotheses.Electrostatics.FourCaps
