import Max.Hypotheses.PolyMax.Scratch.Diagonal.RayShiftNodes

/-! # Recovering chart coordinates from one node difference

The common quartic is compared after clearing one denominator on
each side. Its constant term controls the difference of the two
rates, including when one or both nodes are anchors.
-/

namespace Max.Hypotheses.PolyMax.Scratch.Diagonal.RayShiftSeparate

open RayRationalFrame RayShiftFrame RayShiftNodes RayShiftHorner
set_option autoImplicit false
noncomputable section

variable {n : ℕ} {p : Fin n → Space} {f : Chart n} {x : Space} {β : ℝ}

def poly (p : Fin n → Space) (f : Chart n) (x : Space) (l m : Token n) :=
  let u := rate p f l x
  let v := rate p f m x
  let a := fun k => v * axis p f l.1 k x - u * axis p f m.1 k x
  [33/32 * (v-u), v * radial p f l.1 x - u * radial p f m.1 x, a 0, a 1, a 2]

theorem evaluate (l m : Token n) :
    eval (poly p f x l m) β =
      rate p f m x * factor p f β l.1 x - rate p f l x * factor p f β m.1 x := by
  simp only [poly,eval,factor]
  ring

theorem difference {u v a b M : ℝ} (vp : 2/9 ≤ v) (small : |b| ≤ 1)
    (c : |33/32 * (v-u)| ≤ M) (row : |v*a-u*b| ≤ M) :
    |a-b| ≤ 10 * M := by
  rw [abs_mul,abs_of_pos (by norm_num : (0:ℝ) < 33/32)] at c
  have z : |v-u| ≤ M := by linarith only [c,abs_nonneg (v-u)]
  have bound : |v*(a-b)| ≤ M+M := by
    rw [show v*(a-b) = v*a-u*b-(v-u)*b by ring]
    apply (abs_sub ..).trans
    rw [abs_mul]
    exact add_le_add row ((mul_le_of_le_one_right (abs_nonneg _) small).trans z)
  rw [abs_mul,abs_of_pos (by linarith only [vp] : 0 < v)] at bound
  linarith only [bound,mul_le_mul_of_nonneg_right vp (abs_nonneg (a-b)),abs_nonneg (a-b)]

variable [NeZero n]

theorem error (h : Fits p f x) (sm : Small β) (l m : Token n) :
    |eval (poly p f x l m) β| ≤ 5 * |node p f β l x - node p f β m x| := by
  let a := factor p f β l.1 x
  let b := factor p f β m.1 x
  let u := rate p f l x / a
  let v := rate p f m x / b
  have ap : 0 < a := fpos h.pos sm _
  have bp : 0 < b := fpos h.pos sm _
  have hi : a * b ≤ 2 :=
    (mul_le_mul (factor_le h.pos sm l.1).2 (factor_le h.pos sm m.1).2
      bp.le (by norm_num)).trans (by norm_num)
  have low : 2/5 ≤ v + u := by
    have h₁ : 1/5 ≤ u := (fraction h sm l).1
    have h₂ : 1/5 ≤ v := (fraction h sm m).1
    linarith
  have ev : eval (poly p f x l m) β = a * b * (v-u) := by
    rw [evaluate]
    unfold u v
    field_simp
    simp only [a,b]
  have diff : node p f β l x - node p f β m x = (v+u)*(v-u) := by
    change 1-u^2-(1-v^2) = _
    ring
  rw [ev,diff,abs_mul,abs_of_pos (mul_pos ap bp),abs_mul,abs_of_pos
    (by linarith only [low] : 0 < v+u),← mul_assoc]
  exact mul_le_mul_of_nonneg_right (by linarith only [low,hi]) (abs_nonneg _)

theorem recover (h : Fits p f x) {j : Fin (RayShiftGrid.width n)} {l m : Token n}
    (good : RayShiftGrid.Good j (poly p f x l m)) :
    let β := RayShiftGrid.point j
    let r := |node p f β l x - node p f β m x|
    |radial p f l.1 x - radial p f m.1 x| ≤ 50 * RayShiftGrid.price n * r ∧
    ∀ k, |axis p f l.1 k x - axis p f m.1 k x| ≤ 50 * RayShiftGrid.price n * r := by
  intro β r
  have pp : 0 ≤ RayShiftGrid.price n := by unfold RayShiftGrid.price; positivity
  have hi := mul_le_mul_of_nonneg_left (error h (RayShiftGrid.small j) l m) pp
  have high : 10 * (RayShiftGrid.price n * |eval (poly p f x l m) β|) ≤
      50 * RayShiftGrid.price n * r := by
    unfold r β
    linarith only [hi]
  have c := good _ (List.mem_cons_self)
  constructor
  · refine le_trans (difference (rate_le h m).1 (radial_le h.pos m.1) c ?_) high
    apply good
    simp [poly]
  intro k
  refine le_trans (difference (rate_le h m).1 (axis_le h.pos m.1 k) c ?_) high
  apply good
  fin_cases k <;> simp [poly]

end
end Max.Hypotheses.PolyMax.Scratch.Diagonal.RayShiftSeparate
