import Max.Hypotheses.PolyMax.Scratch.Diagonal.RayShift

/-! # The anchor error pays the signed transport price

Factor the correction as the physical force times one minus
the cube of the unshifted rate. The cubic contributes the nearest
distance factor for both the amplitude and the variation.
-/

namespace Max.Hypotheses.PolyMax.Scratch.Diagonal.RayShiftCorrection

open RayRationalFrame RayShiftFrame RayShiftNodes RaySeriesDistance
set_option autoImplicit false
noncomputable section

variable {n : ℕ} {p : Fin n → Space} {x : Space} {f : Chart n}
  {i j : Fin n} {r : ℝ}

def row (p : Fin n → Space) (x : Space) (k : Fin 3) (i : Fin n) (m : ℕ) :=
  (x-p i) k / dist x (p i)^m

def cut (p : Fin n → Space) (f : Chart n) (x : Space) (i : Fin n) :=
  1 - rate p f (i,true) x ^ 3

def kernel (p : Fin n → Space) (f : Chart n) (x : Space) (k : Fin 3) (i : Fin n) :=
  row p x k i 3 * cut p f x i

theorem size (rp : 0 < r) (l : r ≤ dist x (p i)) (k : Fin 3) (m : ℕ) :
    |row p x k i (m+1)| * r^m ≤ 1 := by
  have hp := rp.trans_le l
  rw [row,abs_div,abs_of_pos (pow_pos hp _),div_mul_eq_mul_div,
    div_le_one (by positivity),pow_succ,mul_comm _ (dist ..)]
  exact mul_le_mul (RaySeriesScale.axis ..) (pow_le_pow_left₀ rp.le l _)
    (by positivity) hp.le

theorem drift (rp : 0 < r) (l : r ≤ dist x (p i)) (m : r ≤ dist x (p j))
    (k : Fin 3) (d : ℕ) :
    |row p x k i d - row p x k j d| * r^d ≤ (d+1:ℝ) * dist (p i) (p j) := by
  have step (w : Fin n) (e : ℕ) :
      row p x k w (e+1) = row p x k w e / dist x (p w) := by
    rw [row,row,pow_succ,div_mul_eq_div_div]
  induction d with
  | zero =>
    have small := RaySeriesScale.axis (p j) (p i) k
    rw [dist_comm] at small
    simpa [row] using small
  | succ d ih =>
    rw [step i,step j,pow_succ',← mul_assoc]
    apply (mul_le_mul_of_nonneg_right
      (divide (rp.trans_le l) (rp.trans_le m) l) (pow_nonneg rp.le _)).trans
    rw [add_mul,← step j,mul_right_comm _ _ (r^d)]
    exact (add_le_add ih (mul_le_mul (size rp m k d) (compare x (p i) (p j))
      (abs_nonneg _) zero_le_one)).trans_eq (by push_cast; ring)

theorem cube {a b : ℝ} (a0 : 0 ≤ a) (a1 : a ≤ 1) (b0 : 0 ≤ b) (b1 : b ≤ 1) :
    |a^3-b^3| ≤ 3 * |a-b| := by
  rw [show a^3-b^3 = (a^2+a*b+b^2)*(a-b) by ring,abs_mul,
    abs_of_nonneg (by positivity : 0 ≤ a^2+a*b+b^2)]
  exact mul_le_mul_of_nonneg_right (by
    nlinarith only [show a^2 ≤ 1 from pow_le_one₀ a0 a1,
      show b^2 ≤ 1 from pow_le_one₀ b0 b1,mul_le_mul a1 b1 b0 zero_le_one])
    (abs_nonneg _)

theorem short (h : Fits p f x) (l : r ≤ dist x (p i)) :
    |cut p f x i| * r ≤ 14 * dist x (p f.1) := by
  obtain ⟨a,b⟩ := rate_le h (i,true)
  have c := cube zero_le_one le_rfl ((by norm_num : (0:ℝ) ≤ 2/9).trans a) b
  rw [one_pow] at c
  have hp := positive h.pos i
  have eq : |1-rate p f (i,true) x| * H p f i x = H p f i x - dist x (p i) := by
    rw [abs_of_nonneg (sub_nonneg.mpr b),sub_mul,one_mul,rate,if_pos rfl,
      div_mul_cancel₀ _ hp.ne']
  apply (mul_le_mul_of_nonneg_left (l.trans (bounds h i).1.le) (abs_nonneg _)).trans
  apply (mul_le_mul_of_nonneg_right c hp.le).trans
  rw [mul_assoc,eq]
  linarith only [(lengths h i).2,h.lower,h.pos]

theorem change (h : Fits p f x) (rp : 0 < r) (l : r ≤ dist x (p i))
    (m : r ≤ dist x (p j)) :
    |cut p f x i - cut p f x j| * r^2 ≤ 27 * dist x (p f.1) * dist (p i) (p j) := by
  have lo (z) := (by norm_num : (0:ℝ) ≤ 2/9).trans (rate_le h (z,true)).1
  have hi (z) := (rate_le h (z,true)).2
  rw [cut,cut,sub_sub_sub_cancel_left,abs_sub_comm]
  refine (mul_le_mul_of_nonneg_right (cube (lo i) (hi i) (lo j) (hi j))
    (sq_nonneg r)).trans ?_
  rw [mul_assoc]
  exact (mul_le_mul_of_nonneg_left (RayShiftRate.slope h rp l m)
    (by norm_num : (0:ℝ) ≤ 3)).trans_eq (by ring)

theorem small (h : Fits p f x) (i : Fin n) (k : Fin 3) :
    |kernel p f x k i| * dist x (p i)^3 ≤ 14 * dist x (p f.1) := by
  rw [kernel,abs_mul,pow_succ,mul_mul_mul_comm]
  exact (mul_le_mul (size (rpos h i) le_rfl k 2) (short h le_rfl)
    (by positivity) zero_le_one).trans_eq (one_mul _)

theorem signed (h : Fits p f x) (rp : 0 < r) (l : r ≤ dist x (p i))
    (m : r ≤ dist x (p j)) (k : Fin 3) :
    |kernel p f x k i - kernel p f x k j| * r^4 ≤
      83 * dist x (p f.1) * dist (p i) (p j) := by
  let a := row p x k i 3
  let b := row p x k j 3
  let u := cut p f x i
  let v := cut p f x j
  change |a*u-b*v| * r^4 ≤ _
  rw [show a*u-b*v = (a-b)*u+b*(u-v) by ring]
  apply (mul_le_mul_of_nonneg_right (abs_add_le ..) (by positivity : 0 ≤ r^4)).trans
  rw [add_mul,abs_mul,abs_mul,
    show |a-b| * |u| * r^4 = |a-b| * r^3*(|u| * r) by ring,
    show |b| * |u-v| * r^4 = |b| * r^2*(|u-v| * r^2) by ring]
  exact (add_le_add (mul_le_mul (drift rp l m k 3) (short h l)
    (by positivity) (by positivity))
    (mul_le_mul (size rp m k 2) (change h rp l m) (by positivity) zero_le_one)).trans_eq
    (by norm_num; ring)

end
end Max.Hypotheses.PolyMax.Scratch.Diagonal.RayShiftCorrection
