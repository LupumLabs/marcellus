import Max.Hypotheses.PolyMax.Scratch.Diagonal.RayShiftRate

/-! # Shifted differences of powers retain one factor of the gap

The multiplier in the recurrence is at most 24/25. Bounding the
three error terms separately yields a gain independent of the
moment order. Only comparisons within each node type are used.
-/

namespace Max.Hypotheses.PolyMax.Scratch.Diagonal.RayShiftDecay

open RayRationalFrame RayShiftFrame RayShiftNodes RayShiftMove
set_option autoImplicit false
noncomputable section

theorem scale {a b r g : ℝ} (rp : 0 ≤ r) (ha : |a| ≤ 24/25) (hb : |b| ≤ 24/25)
    (short : |a-b| * r ≤ 9 * g) (k : ℕ) :
    |a^k-b^k| * r ≤ 225 * g := by
  apply (mul_le_mul_of_nonneg_right (RaySeriesDefect.uniform ha hb k) rp).trans
  rw [mul_assoc]
  exact (mul_le_mul_of_nonneg_left short (by norm_num : (0:ℝ) ≤ 25)).trans_eq (by ring)

theorem powers {a b c d r g δ : ℝ} (rp : 0 ≤ r) (gp : 0 ≤ g) (dp : 0 ≤ δ)
    (ha : |a| ≤ 24/25) (hb : |b| ≤ 24/25) (hc : |c| ≤ 24/25) (hd : |d| ≤ 24/25)
    (near : |c-d| * r ≤ 9 * g)
    (first : |a-c| * r ≤ 78 * δ) (second : |b-d| * r ≤ 78 * δ)
    (third : |(a-b)-(c-d)| * r^2 ≤ 180 * g * δ) (k : ℕ) :
    |(a^k-b^k)-(c^k-d^k)| * r^2 ≤ 882000 * g * δ := by
  induction k with
  | zero => simp; positivity
  | succ k ih =>
    let v := (a^k-b^k)-(c^k-d^k)
    have eq : (a^(k+1)-b^(k+1))-(c^(k+1)-d^(k+1)) =
        v*a + (c^k-d^k)*(a-c) + ((a-b)-(c-d))*b^k + (c-d)*(b^k-d^k) := by
      unfold v
      ring
    have t₀ : |v*a| * r^2 ≤ 882000 * g * δ * (24/25) := by
      rw [abs_mul,mul_right_comm]
      exact mul_le_mul ih ha (abs_nonneg _) (by positivity)
    have t₁ : |(c^k-d^k)*(a-c)| * r^2 ≤ (225 * g) * (78 * δ) := by
      rw [abs_mul,sq,mul_mul_mul_comm]
      exact mul_le_mul (scale rp hc hd near k) first (by positivity) (by positivity)
    have t₂ : |((a-b)-(c-d))*b^k| * r^2 ≤ 180 * g * δ := by
      rw [abs_mul,abs_pow,mul_right_comm]
      exact (mul_le_of_le_one_right (by positivity)
        (pow_le_one₀ (abs_nonneg b) (hb.trans (by norm_num)))).trans third
    have t₃ : |(c-d)*(b^k-d^k)| * r^2 ≤ (9 * g) * (25 * (78 * δ)) := by
      have last := (mul_le_mul_of_nonneg_right (RaySeriesDefect.uniform hb hd k) rp)
      rw [mul_assoc] at last
      rw [abs_mul,sq,mul_mul_mul_comm]
      exact mul_le_mul near (last.trans (mul_le_mul_of_nonneg_left second
        (by norm_num))) (by positivity) (by positivity)
    rw [eq]
    have step {u v y z : ℝ} : |u+v+y+z| ≤ |u|+|v|+|y|+|z| :=
      (abs_add_le ..).trans (add_le_add_left
        ((abs_add_le ..).trans (add_le_add_left (abs_add_le ..) _)) _)
    apply (mul_le_mul_of_nonneg_right step (sq_nonneg r)).trans
    simp only [add_mul]
    exact (add_le_add (add_le_add (add_le_add t₀ t₁) t₂) t₃).trans_eq (by ring)

variable {n : ℕ} [NeZero n] {p : Fin n → Space} {x : Space} {f : Chart n}
  {β r : ℝ} {i j : Fin n}

def delta (p : Fin n → Space) (f : Chart n) (β : ℝ) (x : Space) (i : Fin n) (k : ℕ) :=
  node p f β (i,true) x^k - node p f β (i,false) x^k

theorem absolute (h : Fits p f x) (sm : Small β) (l : Token n) :
    |node p f β l x| ≤ 24/25 := by
  obtain ⟨lo,hi⟩ := interval h sm l
  exact (abs_of_nonneg (by linarith only [lo])).trans_le hi

theorem amount (h : Fits p f x) (sm : Small β) (rp : 0 < r)
    (l : r ≤ dist x (p i)) (k : ℕ) :
    |delta p f β x i k| * r ≤ 225 * dist x (p f.1) :=
  scale rp.le (absolute h sm _) (absolute h sm _) (RayShiftRate.gap_le h sm l) k

theorem change (h : Fits p f x) (sm : Small β) (rp : 0 < r)
    (l : r ≤ dist x (p i)) (m : r ≤ dist x (p j)) (k : ℕ) :
    |delta p f β x i k - delta p f β x j k| * r^2 ≤
      882000 * dist x (p f.1) * dist (p i) (p j) :=
  powers rp.le dist_nonneg dist_nonneg (absolute h sm _) (absolute h sm _)
    (absolute h sm _) (absolute h sm _) (RayShiftRate.gap_le h sm m)
    (move h sm l j true) (move h sm l j false) (RayShiftRate.change h sm rp l m) k

end
end Max.Hypotheses.PolyMax.Scratch.Diagonal.RayShiftDecay
