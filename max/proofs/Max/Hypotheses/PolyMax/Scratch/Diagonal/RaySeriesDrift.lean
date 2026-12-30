import Max.Hypotheses.PolyMax.Scratch.Diagonal.RaySeriesDefect

/-! # Signed transport cost uniform over all moment orders

Each pair is charged at the smaller observation distance. The
nearest-site radius is retained in front of the fourth-order cost,
even when both endpoints are far from the observation.
-/

namespace Max.Hypotheses.PolyMax.Scratch.Diagonal.RaySeriesDrift

open RayRationalFrame RaySeriesDistance RaySeriesScale
set_option autoImplicit false
noncomputable section

variable {n : ℕ} {p : Fin n → Space} {x : Space} {f : Chart n} {i j : Fin n} {r : ℝ}

def row (p : Fin n → Space) (f : Chart n) (x : Space) (k : Fin 3) (i : Fin n) (m : ℕ) :=
  (x-p i) k / lengthAt p f i x ^ m

theorem size (h : Fits p f x) (rp : 0 < r) (l : r ≤ dist x (p i)) (k : Fin 3) (m : ℕ) :
    |row p f x k i (m+1)| * r^m ≤ 1 := by
  have hi := (RayRationalFrame.bound h i).1.le
  have hp := length_pos h.pos i
  rw [row,abs_div,abs_of_pos (pow_pos hp _),div_mul_eq_mul_div,
    div_le_one (by positivity),pow_succ,mul_comm _ (lengthAt ..)]
  exact mul_le_mul ((axis ..).trans hi) (pow_le_pow_left₀ rp.le (l.trans hi) _)
    (by positivity) hp.le

theorem drift (h : Fits p f x) (rp : 0 < r) (l : r ≤ dist x (p i)) (m : r ≤ dist x (p j))
    (k : Fin 3) (d : ℕ) :
    |row p f x k i d - row p f x k j d| * r^d ≤ (d+1:ℝ) * dist (p i) (p j) := by
  have step (w : Fin n) (e : ℕ) :
      row p f x k w (e+1) = row p f x k w e / lengthAt p f w x := by
    rw [row,row,pow_succ,div_mul_eq_div_div]
  induction d with
  | zero =>
    have small := axis (p j) (p i) k
    rw [dist_comm] at small
    simpa [row] using small
  | succ d ih =>
    rw [step i,step j,pow_succ',← mul_assoc]
    apply (mul_le_mul_of_nonneg_right
      (divide (length_pos h.pos i) (length_pos h.pos j)
        (l.trans (RayRationalFrame.bound h i).1.le)) (pow_nonneg rp.le _)).trans
    rw [add_mul,← step j,mul_right_comm _ _ (r^d)]
    exact (add_le_add ih (mul_le_mul (size h rp m k d)
      (RaySeriesDefect.lengths i j) (abs_nonneg _) zero_le_one)).trans_eq (by push_cast; ring)

def kernel (p : Fin n → Space) (f : Chart n) (x : Space) (k : Fin 3) (m : ℕ) (i : Fin n) :=
  row p f x k i 3 * defect p f i x ^ (m+1)

theorem shift (h : Fits p f x) (rp : 0 < r) (l : r ≤ dist x (p i)) (m : r ≤ dist x (p j))
    (k : Fin 3) (d : ℕ) :
    |kernel p f x k d i - kernel p f x k d j| * r^4 ≤
      490 * dist x (p f.1) * dist (p i) (p j) := by
  let a := row p f x k i 3
  let b := row p f x k j 3
  let u := defect p f i x ^ (d+1)
  let v := defect p f j x ^ (d+1)
  have low : |u| * r ≤ 10 * dist x (p f.1) := by
    rw [mul_comm]
    exact (mul_le_mul (l.trans (RayRationalFrame.bound h i).1.le)
      (power h i _) (abs_nonneg _) (length_pos h.pos i).le).trans
      ((shrink h i).trans (mul_le_mul_of_nonneg_left h.lower (by norm_num)))
  have high : |u-v| * r^2 ≤ 450 * dist x (p f.1) * dist (p i) (p j) := by
    have cap (z) : |defect p f z x| ≤ 24/25 := by
      rw [abs_of_pos (inside h z).1]
      exact (inside h z).2
    apply (mul_le_mul_of_nonneg_right (RaySeriesDefect.uniform (cap i) (cap j) (d+1))
      (sq_nonneg r)).trans
    rw [mul_assoc]
    exact (mul_le_mul_of_nonneg_left (RaySeriesDefect.defect h rp l m)
      (by norm_num : (0:ℝ) ≤ 25)).trans_eq (by ring)
  change |a*u-b*v| * r^4 ≤ _
  rw [show a*u-b*v = (a-b)*u+b*(u-v) by ring]
  apply (mul_le_mul_of_nonneg_right (abs_add_le ..) (by positivity : 0 ≤ r^4)).trans
  rw [add_mul,abs_mul,abs_mul,
    show |a-b| * |u| * r^4 = |a-b| * r^3*(|u| * r) by ring,
    show |b| * |u-v| * r^4 = |b| * r^2*(|u-v| * r^2) by ring]
  exact (add_le_add (mul_le_mul (drift h rp l m k 3) low (by positivity) (by positivity))
    (mul_le_mul (size h rp m k 2) high (by positivity) zero_le_one)).trans_eq (by norm_num; ring)

end
end Max.Hypotheses.PolyMax.Scratch.Diagonal.RaySeriesDrift
