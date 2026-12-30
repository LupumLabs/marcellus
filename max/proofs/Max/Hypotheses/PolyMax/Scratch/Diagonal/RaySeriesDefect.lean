import Max.Hypotheses.PolyMax.Scratch.Diagonal.RaySeriesDistance

/-! # Uniform motion of every positive defect power

The defect cost at remote endpoints retains the common height.
The estimates hold at coincident labels and are uniform over all
moments, including orders beyond the size of the selected array.
-/

namespace Max.Hypotheses.PolyMax.Scratch.Diagonal.RaySeriesDefect

open RayRationalFrame RaySeriesDistance
set_option autoImplicit false
noncomputable section

variable {n : ℕ} {p : Fin n → Space} {x : Space} {f : Chart n} {i j : Fin n}
  {r : ℝ}

theorem lengths (i j : Fin n) :
    |lengthAt p f i x - lengthAt p f j x| ≤ dist (p i) (p j) := by
  rw [lengthAt,lengthAt,add_sub_add_right_eq_sub]
  exact compare ..

theorem ratio (h : Fits p f x) (rp : 0 < r) (l : r ≤ dist x (p i))
    (m : r ≤ dist x (p j)) :
    |dist x (p i) / lengthAt p f i x - dist x (p j) / lengthAt p f j x| * r^2 ≤
      9 * dist x (p f.1) * dist (p i) (p j) := by
  have a := length_pos h.pos i
  have b := length_pos h.pos j
  have s := (bound h j).1
  let u := lengthAt p f i x - dist x (p i)
  let v := lengthAt p f j x - dist x (p j)
  have shift : |u-v| * r ≤ 4 * dist x (p f.1) * dist (p i) (p j) := by
    have eq : u-v = (dist (p f.1) (p i) - dist x (p i)) -
        (dist (p f.1) (p j) - dist x (p j)) := by
      unfold u v lengthAt
      ring
    rw [eq]
    exact (mul_le_mul_of_nonneg_left l (abs_nonneg _)).trans (offset ..)
  have short : |v / lengthAt p f j x| * r ≤ 5 * dist x (p f.1) := by
    have vv : 0 < v := sub_pos.mpr s
    rw [abs_of_pos (div_pos vv b)]
    refine (mul_le_mul_of_nonneg_left (m.trans s.le) (div_pos vv b).le).trans ?_
    rw [div_mul_cancel₀ _ b.ne']
    exact (RaySeriesScale.slack h j).trans (mul_le_mul_of_nonneg_left h.lower (by norm_num))
  have swap : dist x (p i) / lengthAt p f i x - dist x (p j) / lengthAt p f j x =
      -(u/lengthAt p f i x - v/lengthAt p f j x) := by
    unfold u v
    field_simp
    ring
  rw [swap,abs_neg,sq,← mul_assoc]
  apply (mul_le_mul_of_nonneg_right
    (divide a b (l.trans (bound h i).1.le)) rp.le).trans
  rw [add_mul,mul_right_comm _ _ r]
  linarith only [shift,mul_le_mul short (lengths (p := p) (f := f) (x := x) i j)
    (abs_nonneg _) (by positivity)]

theorem defect (h : Fits p f x) (rp : 0 < r) (l : r ≤ dist x (p i))
    (m : r ≤ dist x (p j)) :
    |RayRationalFrame.defect p f i x - RayRationalFrame.defect p f j x| * r^2 ≤
      18 * dist x (p f.1) * dist (p i) (p j) := by
  let a := dist x (p i) / lengthAt p f i x
  let b := dist x (p j) / lengthAt p f j x
  have small (k) : |dist x (p k) / lengthAt p f k x| ≤ 1 := by
    rw [abs_div,abs_of_nonneg dist_nonneg,abs_of_pos (length_pos h.pos k)]
    exact (div_le_one (length_pos h.pos k)).mpr (bound h k).1.le
  have eq : RayRationalFrame.defect p f i x - RayRationalFrame.defect p f j x =
      -((a-b) * (a+b)) := by
    unfold RayRationalFrame.defect a b
    rw [← div_pow,← div_pow]
    ring
  rw [eq,abs_neg,abs_mul,mul_right_comm]
  have lim : |a+b| ≤ 2 :=
    (abs_add_le ..).trans ((add_le_add (small i) (small j)).trans_eq (by norm_num))
  exact (mul_le_mul (ratio h rp l m) lim (abs_nonneg _) (by positivity)).trans_eq (by ring)

theorem uniform {a b : ℝ} (ha : |a| ≤ 24/25) (hb : |b| ≤ 24/25) (k : ℕ) :
    |a^k - b^k| ≤ 25 * |a-b| := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [show a^(k+1)-b^(k+1) = (a^k-b^k)*a + b^k*(a-b) by ring]
    apply (abs_add_le ..).trans
    rw [abs_mul,abs_mul,abs_pow]
    refine (add_le_add (mul_le_mul ih ha (abs_nonneg _) (by positivity))
      (mul_le_mul_of_nonneg_right (pow_le_one₀ (abs_nonneg b)
        (hb.trans (by norm_num))) (abs_nonneg _))).trans_eq ?_
    ring

end
end Max.Hypotheses.PolyMax.Scratch.Diagonal.RaySeriesDefect
