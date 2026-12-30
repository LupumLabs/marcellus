import Max.Hypotheses.PolyMax.Scratch.Resolution.Component

/-! # Uniform local bounds around a point with derivative control

Here the centre need not be a zero. At a distance less than twice
the chosen radius from the centre the local scale varies by a factor
at most six. Taylor errors throughout the same ball, measured using
the slope at the centre, cost at most one sixteenth of the stipulated
lower derivative bound there.
-/

namespace Max.Hypotheses.PolyMax.Scratch.Resolution.SplitScale

open Electrostatics Conditioned Component

set_option autoImplicit false
noncomputable section

variable {n L : ℕ} [NeZero n] {p : Fin n → Space} {q : Fin n → ℝ} {x y z : Space}

/-- Distance to the nearest pole. -/
def gap (p : Fin n → Space) (x : Space) : ℝ :=
  Finset.univ.inf' Finset.univ_nonempty fun i => dist x (p i)

/-- A ball in which the linear term will control differences. -/
def reach (p : Fin n → Space) (x : Space) (L : ℕ) :=
  gap p x / (262144*(2:ℝ)^L)

/-- Derivative gain relative to the unsigned inverse-cube slope. -/
def Gain (p : Fin n → Space) (q : Fin n → ℝ) (x : Space) (L : ℕ) : Prop :=
  ∀ v, slope p q x * ‖v‖ ≤ (2:ℝ)^L * ‖fderiv ℝ (field p q) x v‖

theorem nearest (p : Fin n → Space) (x : Space) (i : Fin n) : gap p x ≤ dist x (p i) :=
  Finset.inf'_le _ (Finset.mem_univ i)

theorem gap_pos (off : ∀ i, x ≠ p i) : 0 < gap p x := by
  obtain ⟨i,_,hi⟩ := Finset.exists_mem_eq_inf' Finset.univ_nonempty fun i => dist x (p i)
  rw [gap,hi]
  exact dist_pos.mpr (off i)

theorem reach_pos (off : ∀ i, x ≠ p i) (L : ℕ) : 0 < reach p x L := by
  exact div_pos (gap_pos off) (by positivity)

theorem tight (off : ∀ i, x ≠ p i) (L : ℕ) : 16 * reach p x L ≤ gap p x := by
  unfold reach
  rw [← mul_div_assoc,div_le_iff₀ (by positivity)]
  have h : (16:ℝ) ≤ 262144*2^L := by linarith [one_le_pow₀ (by norm_num : (1:ℝ) ≤ 2) (n := L)]
  rw [mul_comm]
  exact mul_le_mul_of_nonneg_left h (gap_pos off).le

theorem off_near (off : ∀ i, x ≠ p i) (hy : dist x y ≤ 2 * reach p x L) :
    ∀ i, y ≠ p i := by
  intro i eq
  rw [eq] at hy
  linarith [tight off L,nearest p x i,gap_pos off]

theorem ratio (off : ∀ i, x ≠ p i) (hy : dist x y ≤ 2 * reach p x L)
    (hz : dist x z ≤ 2 * reach p x L) (i : Fin n) : dist y (p i) ≤ 4/3 * dist z (p i) := by
  have := dist_triangle y x (p i)
  rw [dist_comm y x] at this
  linarith [dist_triangle x z (p i),tight off L,nearest p x i,reach_pos off L]

theorem gap_ratio (off : ∀ i, x ≠ p i) (hy : dist x y ≤ 2 * reach p x L)
    (hz : dist x z ≤ 2 * reach p x L) : gap p y ≤ 2 * gap p z := by
  obtain ⟨i,_,hi⟩ := Finset.exists_mem_eq_inf' Finset.univ_nonempty fun i => dist z (p i)
  rw [show gap p z = _ from hi]
  linarith [ratio off hy hz i,nearest p y i,dist_nonneg (x := z) (y := p i)]

theorem slope_ratio (off : ∀ i, x ≠ p i) (hy : dist x y ≤ 2 * reach p x L)
    (hz : dist x z ≤ 2 * reach p x L) : slope p q y ≤ 3 * slope p q z := by
  rw [Conditioned.slope,Conditioned.slope,Finset.mul_sum]
  apply Finset.sum_le_sum
  intro i _
  have dy := dist_pos.mpr (off_near off hy i)
  have dz := dist_pos.mpr (off_near off hz i)
  have le : dist z (p i)^3 ≤ 3 * dist y (p i)^3 := by
    apply le_trans (pow_le_pow_left₀ dz.le (ratio off hz hy i) 3)
    rw [mul_pow]
    exact mul_le_mul_of_nonneg_right (by norm_num) (by positivity)
  rw [← mul_div_assoc,div_le_div_iff₀ (by positivity) (by positivity)]
  exact (mul_le_mul_of_nonneg_left le (abs_nonneg (q i))).trans_eq (by ring)

theorem scale_ratio (active : ∃ i, q i ≠ 0) (off : ∀ i, x ≠ p i)
    (hy : dist x y ≤ 2 * reach p x L) (hz : dist x z ≤ 2 * reach p x L) :
    scale p q y ≤ 6 * scale p q z := by
  rw [scale_eq,scale_eq]
  have hg := gap_pos (off_near off hz)
  exact (mul_le_mul (gap_ratio off hy hz) (slope_ratio (q := q) off hy hz)
    (slope_pos active (off_near off hy)).le (by positivity)).trans_eq (by unfold gap; ring)

theorem centre (off : ∀ i, x ≠ p i) (L : ℕ) : dist x x ≤ 2 * reach p x L := by
  rw [dist_self]
  exact mul_nonneg (by norm_num) (reach_pos off L).le

/-- A uniform Taylor estimate, with no critical point assumption. -/
theorem error (active : ∃ i, q i ≠ 0) (off : ∀ i, x ≠ p i)
    (hy : dist x y ≤ 2 * reach p x L) (hz : dist x z ≤ 2 * reach p x L) :
    (2:ℝ)^L * ‖field p q z - field p q y - fderiv ℝ (field p q) y (z-y)‖ ≤
      slope p q x * dist y z / 16 := by
  have close : dist y z ≤ 4 * reach p x L := by
    have tri := dist_triangle y x z
    rw [dist_comm y x] at tri
    linarith
  have disty := gap_ratio off (centre off L) hy
  have gy := gap_pos (off_near off hy)
  have sx := slope_pos active off
  have adj := field_remainder (q := q) gy (nearest p y)
    (by linarith [tight off L] : dist y z ≤ gap p y / 2)
  have fac : (2:ℝ)^L * (512 * (dist y z / gap p y)) ≤ 1/48 := by
    have far := close
    rw [reach,← mul_div_assoc, le_div_iff₀ (by positivity)] at far
    field_simp
    linarith
  refine (mul_le_mul_of_nonneg_left adj (by positivity : (0:ℝ) ≤ 2^L)).trans ?_
  rw [mul_left_comm]
  have sy := slope_pos active (off_near off hy)
  have le := slope_ratio (q := q) off hy (centre off L)
  exact (mul_le_mul (mul_le_mul_of_nonneg_right le dist_nonneg) fac (by positivity)
    (by positivity)).trans_eq (by ring)

end
end Max.Hypotheses.PolyMax.Scratch.Resolution.SplitScale
