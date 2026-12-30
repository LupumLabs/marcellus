import Max.Hypotheses.PolyMax.Scratch.Diagonal.RayShiftFrame

/-! # The shifted coordinates capture the relative separation of each pair

Use the larger of the two observation distances, rather than a
diameter of the whole array. The radial average loses at most a
factor of n in the inverse estimate. The forward inequality has
absolute constants, independently of n.
-/

namespace Max.Hypotheses.PolyMax.Scratch.Diagonal.RayShiftMetric

open RayRationalFrame RayShiftFrame
set_option autoImplicit false
noncomputable section

variable {n : ℕ} {p : Fin n → Space} {x : Space} {f : Chart n}

def large (p : Fin n → Space) (x : Space) (i j : Fin n) :=
  max (dist x (p i)) (dist x (p j))

theorem positive (h : Fits p f x) (i j : Fin n) : 0 < large p x i j :=
  h.pos.trans_le ((h.lower.trans (h.near i)).trans (le_max_left ..))

theorem d_move (i j : Fin n) : |D p f i-D p f j| ≤ dist (p i) (p j) :=
  RaySeriesDistance.compare ..

theorem h_move (i j : Fin n) : |H p f i x-H p f j x| ≤ dist (p i) (p j) := by
  rw [H,H,add_sub_add_right_eq_sub]
  exact d_move ..

theorem scales (h : Fits p f x) (i j : Fin n) :
    large p x i j ≤ 2 * (max (D p f i) (D p f j) + height p f x) ∧
      max (D p f i) (D p f j) + height p f x ≤ 3 * large p x i j := by
  have lo (k : Fin n) : dist x (p k) ≤ D p f k + 2 * height p f x := by
    rw [D]
    linarith only [dist_triangle x (p f.1) (p k),h.upper]
  have hi (k : Fin n) : D p f k + height p f x ≤ 3 * dist x (p k) := by
    rw [D]
    linarith only [dist_triangle_left (p f.1) (p k) x,h.lower,h.near k]
  rw [large]
  constructor
  · exact max_le
      (by linarith only [lo i,d0 p f i,le_max_left (D p f i) (D p f j)])
      (by linarith only [lo j,d0 p f j,le_max_right (D p f i) (D p f j)])
  rw [← max_add_add_right]
  exact max_le
    ((hi i).trans (mul_le_mul_of_nonneg_left (le_max_left ..) (by norm_num)))
    ((hi j).trans (mul_le_mul_of_nonneg_left (le_max_right ..) (by norm_num)))

theorem axis_move (h : Fits p f x) (i j : Fin n) (k : Fin 3) :
    |axis p f i k x - axis p f j k x| * large p x i j ≤ 2 * dist (p i) (p j) := by
  wlog order : dist x (p j) ≤ dist x (p i) generalizing i j
  · rw [abs_sub_comm,large,max_comm,dist_comm (p i)]
    exact this _ _ (le_of_not_ge order)
  rw [large,max_eq_left order]
  apply (RaySeriesDistance.divide (RayShiftFrame.positive h.pos i)
    (RayShiftFrame.positive h.pos j) (bounds h i).1.le).trans
  have coord : |(p i-p f.1) k - (p j-p f.1) k| ≤ dist (p i) (p j) := by
    simpa only [PiLp.sub_apply,sub_sub_sub_cancel_right] using RaySeriesScale.axis (p i) (p j) k
  exact (add_le_add coord (mul_le_mul (axis_le h.pos j k)
    (h_move i j) (abs_nonneg _) zero_le_one)).trans_eq (by ring)

variable [NeZero n]

theorem radial_pair (h : Fits p f x) (i j : Fin n) :
    |radial p f i x - radial p f j x| * large p x i j ≤ 2 * dist (p i) (p j) ∧
    |D p f i - D p f j| ≤ 12 * large p x i j * n * |radial p f i x - radial p f j x| := by
  obtain ⟨a,b⟩ := RayShiftRadial.both (d0 p f) h.pos i j
  obtain ⟨c,d⟩ := scales h i j
  unfold radial
  constructor
  · exact (mul_le_mul_of_nonneg_left c (abs_nonneg _)).trans (by
      rw [mul_left_comm]
      exact mul_le_mul_of_nonneg_left (a.trans (d_move i j)) (by norm_num))
  exact b.trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
    ((mul_le_mul_of_nonneg_left d (by norm_num : (0:ℝ) ≤ 4)).trans_eq
      (by ring)) (Nat.cast_nonneg n)) (abs_nonneg _))

theorem recover (h : Fits p f x) (i j : Fin n) :
    ∃ k, dist (p i) (p j) ≤ 9 * large p x i j * |axis p f i k x - axis p f j k x| +
      24 * large p x i j * n * |radial p f i x - radial p f j x| := by
  obtain ⟨k,hk⟩ := RaySeriesLower.big (p i) (p j)
  refine ⟨k,hk.trans ?_⟩
  have eq : (p i-p j) k =
      H p f i x * (axis p f i k x-axis p f j k x) +
        (D p f i-D p f j) * axis p f j k x := by
    have a := RayShiftFrame.positive h.pos i
    have b := RayShiftFrame.positive h.pos j
    have c : D p f i-D p f j = H p f i x-H p f j x := by simp [H]
    rw [c,axis,axis]
    simp only [PiLp.sub_apply]
    field_simp
    ring
  have cap := (bounds h i).2.trans (mul_le_mul_of_nonneg_left
    (le_max_left (dist x (p i)) (dist x (p j))) (by norm_num))
  rw [eq]
  apply (mul_le_mul_of_nonneg_left (abs_add_le ..) (by norm_num : (0:ℝ) ≤ 2)).trans
  rw [abs_mul,abs_mul,abs_of_pos (RayShiftFrame.positive h.pos i)]
  have b := mul_le_of_le_one_right (abs_nonneg (D p f i-D p f j)) (axis_le h.pos j k)
  change H p f i x ≤ 9/2 * large p x i j at cap
  linarith only [b,(radial_pair h i j).2,mul_le_mul_of_nonneg_right cap
    (abs_nonneg (axis p f i k x-axis p f j k x))]

end
end Max.Hypotheses.PolyMax.Scratch.Diagonal.RayShiftMetric
