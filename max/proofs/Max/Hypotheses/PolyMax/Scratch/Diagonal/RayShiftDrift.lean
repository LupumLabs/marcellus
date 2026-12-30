import Max.Hypotheses.PolyMax.Scratch.Diagonal.RayShiftDecay

/-! # Sourcewise transfer in the common shifted frame

The amplitude costs at most 115 units of variation at inverse
cubic scale. Its product with the difference of node powers pays
907875 units at inverse fourth scale after factoring out the gap.
-/

namespace Max.Hypotheses.PolyMax.Scratch.Diagonal.RayShiftDrift

open RayRationalFrame RayShiftFrame RayShiftNodes RayShiftMove RayShiftDecay
set_option autoImplicit false
noncomputable section

variable {n : ℕ} {p : Fin n → Space} {x : Space} {f : Chart n} {β r : ℝ}
  {i j : Fin n}

def row (p : Fin n → Space) (f : Chart n) (β : ℝ) (x : Space)
    (k : Fin 3) (i : Fin n) (m : ℕ) :=
  (x-p i) k / span p f β i x ^ m

def kernel (p : Fin n → Space) (f : Chart n) (β : ℝ) (x : Space)
    (k : Fin 3) (m : ℕ) (i : Fin n) :=
  row p f β x k i 3 * delta p f β x i (m+1)

variable [NeZero n]

theorem size (h : Fits p f x) (sm : Small β) (rp : 0 < r) (l : r ≤ dist x (p i))
    (k : Fin 3) (m : ℕ) :
    |row p f β x k i (m+1)| * r^m ≤ 1 := by
  have hi := (stretch h sm i).1
  have hp := spos h.pos sm i
  rw [row,abs_div,abs_of_pos (pow_pos hp _),div_mul_eq_mul_div,
    div_le_one (by positivity),pow_succ,mul_comm _ (span ..)]
  exact mul_le_mul ((RaySeriesScale.axis ..).trans hi) (pow_le_pow_left₀ rp.le (l.trans hi) _)
    (by positivity) hp.le

theorem drift (h : Fits p f x) (sm : Small β) (rp : 0 < r) (l : r ≤ dist x (p i))
    (m : r ≤ dist x (p j)) (k : Fin 3) (d : ℕ) :
    |row p f β x k i d - row p f β x k j d| * r^d ≤
      (38*d+1:ℝ) * dist (p i) (p j) := by
  have step (w : Fin n) (e : ℕ) :
      row p f β x k w (e+1) = row p f β x k w e / span p f β w x := by
    rw [row,row,pow_succ,div_mul_eq_div_div]
  induction d with
  | zero =>
    have small := RaySeriesScale.axis (p j) (p i) k
    rw [dist_comm] at small
    simpa [row] using small
  | succ d ih =>
    rw [step i,step j,pow_succ',← mul_assoc]
    apply (mul_le_mul_of_nonneg_right
      (RaySeriesDistance.divide (spos h.pos sm i) (spos h.pos sm j)
        (l.trans (stretch h sm i).1)) (pow_nonneg rp.le _)).trans
    rw [add_mul,← step j,mul_right_comm _ _ (r^d)]
    exact (add_le_add ih (mul_le_mul (size h sm rp m k d)
      (span_move h sm i j) (abs_nonneg _) zero_le_one)).trans_eq (by push_cast; ring)

theorem small (h : Fits p f x) (sm : Small β) (i : Fin n) (k : Fin 3) (d : ℕ) :
    |kernel p f β x k d i| * dist x (p i)^3 ≤ 225 * dist x (p f.1) := by
  let r := dist x (p i)
  have rp := rpos h i
  rw [kernel,abs_mul,show dist x (p i)^3 = r^2*r by rfl,mul_mul_mul_comm]
  exact (mul_le_mul (size h sm rp le_rfl k 2) (amount h sm rp le_rfl (d+1))
    (by positivity) zero_le_one).trans_eq (one_mul _)

theorem signed (h : Fits p f x) (sm : Small β) (rp : 0 < r) (l : r ≤ dist x (p i))
    (m : r ≤ dist x (p j)) (k : Fin 3) (d : ℕ) :
    |kernel p f β x k d i - kernel p f β x k d j| * r^4 ≤
      907875 * dist x (p f.1) * dist (p i) (p j) := by
  let a := row p f β x k i 3
  let b := row p f β x k j 3
  let u := delta p f β x i (d+1)
  let v := delta p f β x j (d+1)
  change |a*u-b*v| * r^4 ≤ _
  rw [show a*u-b*v = (a-b)*u+b*(u-v) by ring]
  apply (mul_le_mul_of_nonneg_right (abs_add_le ..) (by positivity : 0 ≤ r^4)).trans
  rw [add_mul,abs_mul,abs_mul,
    show |a-b| * |u| * r^4 = |a-b| * r^3*(|u| * r) by ring,
    show |b| * |u-v| * r^4 = |b| * r^2*(|u-v| * r^2) by ring]
  exact (add_le_add (mul_le_mul (drift h sm rp l m k 3) (amount h sm rp l (d+1))
    (by positivity) (by positivity))
    (mul_le_mul (size h sm rp m k 2) (RayShiftDecay.change h sm rp l m (d+1))
      (by positivity) zero_le_one)).trans_eq (by norm_num; ring)

end
end Max.Hypotheses.PolyMax.Scratch.Diagonal.RayShiftDrift
