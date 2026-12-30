import Max.Hypotheses.PolyMax.Scratch.Diagonal.RayShiftMove

/-! # A fourth-order transfer needs the variation of a difference

Moving both nodes of a source changes their gap on the smaller
scale gδ/r². Here g is the nearest distance, r is any common lower
bound on the two source radii, and δ is their separation. This gain
comes from the change of the radial offset and persists through the
quartic shift.
-/

namespace Max.Hypotheses.PolyMax.Scratch.Diagonal.RayShiftRate

open RayRationalFrame RayShiftFrame RayShiftNodes RayShiftMetric RayShiftMove
set_option autoImplicit false
noncomputable section

variable {n : ℕ} {p : Fin n → Space} {f : Chart n} {x : Space} {β r : ℝ}
  {i j : Fin n}

theorem slope (h : Fits p f x) (rp : 0 < r) (l : r ≤ dist x (p i))
    (m : r ≤ dist x (p j)) :
    |rate p f (i,true) x - rate p f (j,true) x| * r^2 ≤
      9 * dist x (p f.1) * dist (p i) (p j) := by
  have a := RayShiftFrame.positive h.pos i
  have b := RayShiftFrame.positive h.pos j
  have s := (bounds h j).1
  let u := H p f i x - dist x (p i)
  let v := H p f j x - dist x (p j)
  have shift : |u-v| * r ≤ 4 * dist x (p f.1) * dist (p i) (p j) := by
    have eq : u-v = (dist (p f.1) (p i) - dist x (p i)) -
        (dist (p f.1) (p j) - dist x (p j)) := by
      unfold u v H D
      ring
    rw [eq]
    exact (mul_le_mul_of_nonneg_left l (abs_nonneg _)).trans (RaySeriesDistance.offset ..)
  have short : |v / H p f j x| * r ≤ 5 * dist x (p f.1) := by
    have vv : 0 < v := sub_pos.mpr s
    rw [abs_of_pos (div_pos vv b)]
    refine (mul_le_mul_of_nonneg_left (m.trans s.le) (div_pos vv b).le).trans ?_
    rw [div_mul_cancel₀ _ b.ne']
    unfold v
    linarith only [(lengths h j).2,h.lower,h.pos]
  have swap : rate p f (i,true) x - rate p f (j,true) x =
      -(u/H p f i x - v/H p f j x) := by
    simp only [rate,if_true,u,v]
    field_simp
    ring
  rw [swap,abs_neg,sq,← mul_assoc]
  apply (mul_le_mul_of_nonneg_right
    (RaySeriesDistance.divide a b (l.trans (bounds h i).1.le)) rp.le).trans
  rw [add_mul,mul_right_comm _ _ r]
  linarith only [shift,mul_le_mul short (h_move (p := p) (f := f) (x := x) i j)
    (abs_nonneg _) (by positivity)]

variable [NeZero n]

theorem gap_le (h : Fits p f x) (sm : Small β) (l : r ≤ dist x (p i)) :
    |diff p f β i x| * r ≤ 9 * dist x (p f.1) := by
  have le := l.trans (stretch h sm i).1
  have d : 0 ≤ diff p f β i x :=
    nonneg_of_mul_nonneg_right (dist_nonneg.trans (offset h sm i).1)
      (mul_pos (by norm_num) (spos h.pos sm i))
  rw [abs_of_nonneg d,mul_comm]
  exact (mul_le_mul_of_nonneg_right le d).trans (offset h sm i).2

theorem gap_eq (h : Fits p f x) (sm : Small β) (i : Fin n) :
    (1-rate p f (i,true) x^2)/factor p f β i x^2 = diff p f β i x := by
  simp only [diff,node,rate,if_true,Bool.false_eq_true,if_false]
  have hp := fpos h.pos sm i
  field_simp
  ring

theorem change (h : Fits p f x) (sm : Small β) (rp : 0 < r)
    (l : r ≤ dist x (p i)) (m : r ≤ dist x (p j)) :
    |diff p f β i x - diff p f β j x| * r^2 ≤
      180 * dist x (p f.1) * dist (p i) (p j) := by
  let a := rate p f (i,true) x
  let b := rate p f (j,true) x
  let u := factor p f β i x
  let v := factor p f β j x
  have ub : 1 < u := (factor_le h.pos sm i).1
  have vb : 1 < v := (factor_le h.pos sm j).1
  have up : 0 < u := zero_lt_one.trans ub
  have vp : 0 < v := zero_lt_one.trans vb
  have low : |(1-a^2)-(1-b^2)| * r^2 ≤ 18 * dist x (p f.1) * dist (p i) (p j) := by
    have hi : |a+b| ≤ 2 := by
      have ha := rate_le h (i,true)
      have hb := rate_le h (j,true)
      unfold a b
      exact abs_le.mpr ⟨by linarith only [ha.1,hb.1],by linarith only [ha.2,hb.2]⟩
    rw [show (1-a^2)-(1-b^2) = -(a-b)*(a+b) by ring,abs_mul,abs_neg,mul_right_comm]
    exact (mul_le_mul (slope h rp l m) hi (abs_nonneg _) (by positivity)).trans_eq (by ring)
  have high : |u^2-v^2| * r ≤ 18 * dist (p i) (p j) := by
    have hi : |u+v| ≤ 9/4 := by
      rw [abs_of_pos (add_pos up vp)]
      unfold u v
      linarith only [(factor_le h.pos sm i).2,(factor_le h.pos sm j).2]
    have low : |u-v| * r ≤ 8 * dist (p i) (p j) :=
      (mul_le_mul_of_nonneg_left (l.trans (le_max_left ..)) (abs_nonneg _)).trans
        (RayShiftMove.change h sm i j)
    rw [show u^2-v^2 = (u+v)*(u-v) by ring,abs_mul,mul_assoc]
    exact (mul_le_mul hi low (by positivity) (by norm_num)).trans_eq (by ring)
  have cut := RaySeriesDistance.divide (u := 1-a^2) (v := 1-b^2)
    (pow_pos up 2) (pow_pos vp 2) (one_le_pow₀ ub.le)
  rw [mul_one] at cut
  change |(1-a^2)/u^2 - (1-b^2)/v^2| ≤ _ at cut
  have ai : (1-a^2)/u^2 = diff p f β i x := gap_eq h sm i
  have bj : (1-b^2)/v^2 = diff p f β j x := gap_eq h sm j
  rw [ai,bj] at cut
  apply (mul_le_mul_of_nonneg_right cut (sq_nonneg r)).trans
  rw [add_mul,show |diff p f β j x| * |u^2-v^2| * r^2 =
    (|diff p f β j x| * r) * (|u^2-v^2| * r) by ring]
  exact (add_le_add low (mul_le_mul (gap_le h sm m) high (by positivity)
    (by positivity))).trans_eq (by ring)

end
end Max.Hypotheses.PolyMax.Scratch.Diagonal.RayShiftRate
