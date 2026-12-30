import Max.Hypotheses.PolyMax.Scratch.Maxima.Duality.SmallTriple

/-! # The five-site upper triple has no opposite peak

For this particular example the signed vertical force equation below
the wall forces distance 3 to exceed 41/200 times distance 2. A comparison
with the two marked distances then makes the signed inverse-cube sum
positive. This excludes even a negative-mass equilibrium there.
No upper bound on the number of peaks above the wall is claimed.
-/

namespace Max.Hypotheses.PolyMax.Scratch.Maxima.Duality.SmallTripleFar

open Electrostatics Challenge Offplane Split Chart Derivatives Triple SmallTriple
open scoped RealInnerProductSpace
set_option autoImplicit false
set_option maxHeartbeats 2000000
noncomputable section

variable {X : Space} {x y u v r t : ℝ}

private theorem bounds (low : y ≤ 0) (hu : 0 < u) (hv : 0 < v)
    (hr : 0 < r) (ht : 0 < t) (ratio : 41/200 * r < t)
    (a : u^2 = (x + 1328509062806806/10^15)^2 + y^2)
    (b : v^2 = (x + 415402374065372/10^15)^2 + y^2)
    (c : r^2 = (x + 3897020301335048/10^15)^2 + (y - 9558145277377371/10^15)^2)
    (d : t^2 = (x + 1268037090141846/10^15)^2 + (y + 312917861626347/10^15)^2) :
    (47/50*t < u ∧ 37/50*t < v) ∨ (t < u ∧ 57/100*t < v) := by
  have ax : |x + 1268037090141846/10^15| ≤ t :=
    abs_le_of_sq_le_sq (by linarith only [d,sq_nonneg (y + 312917861626347/10^15)]) ht.le
  obtain ⟨xl,xr⟩ := abs_le.mp ax
  rcases le_total x 0 with left | right
  · have r0 : 955/100 < r := by
      apply lt_of_pow_lt_pow_left₀ 2 hr.le
      linarith only [low,c,sq_nonneg y,sq_nonneg (x + 3897020301335048/10^15)]
    have t0 : 195/100 < t := by linarith only [ratio,r0]
    have ts := sq_nonneg (t-195/100)
    left
    constructor
    · apply lt_of_pow_lt_pow_left₀ 2 hu.le
      linarith only [low,a,d,xl,t0,ts]
    apply lt_of_pow_lt_pow_left₀ 2 hv.le
    linarith only [low,b,d,left,t0,ts]
  have r0 : 103/10 < r := by
    apply lt_of_pow_lt_pow_left₀ 2 hr.le
    linarith only [low,right,c,sq_nonneg y,sq_nonneg x]
  have t0 : 21/10 < t := by linarith only [ratio,r0]
  right
  constructor
  · apply lt_of_pow_lt_pow_left₀ 2 hu.le
    linarith only [low,a,d,right]
  apply lt_of_pow_lt_pow_left₀ 2 hv.le
  linarith only [low,b,d,xr,t0,sq_nonneg (t-21/10)]

private theorem fee {s Q A : ℝ} (hs : 0 < s) (hq : -A < Q) (ha : 0 < A)
    (ht : 0 < t) (cmp : s*t < u) : -(A/s^3) / t^3 < Q / u^3 := by
  have pos := mul_pos hs ht
  calc
    _ = -A / (s*t)^3 := by field_simp
    _ ≤ -A / u^3 := by
      rw [neg_div,neg_div,neg_le_neg_iff]
      exact div_le_div_of_nonneg_left ha.le (by positivity) (pow_le_pow_left₀ pos.le cmp.le 3)
    _ < _ := div_lt_div_of_pos_right hq (pow_pos (pos.trans cmp) _)

private theorem compare (ht : 0 < t)
    (h : (47/50*t < u ∧ 37/50*t < v) ∨ (t < u ∧ 57/100*t < v)) :
    0 < q 0 / u^3 + q 1 / v^3 + q 3 / t^3 := by
  have a : -69 < q 0 := by
    change -69 < (strength 0 : ℝ)
    exact_mod_cast (show -69 < strength 0 by decide +kernel)
  have b : -9 < q 1 := by
    change -9 < (strength 1 : ℝ)
    exact_mod_cast (show -9 < strength 1 by decide +kernel)
  have c : 120 < q 3 := by
    change 120 < (strength 3 : ℝ)
    exact_mod_cast (show 120 < strength 3 by decide +kernel)
  have enough {s w : ℝ} (hs : 0 < s) (hw : 0 < w) (cmp : s*t < u)
      (cmq : w*t < v) (sm : 69/s^3 + 9/w^3 < 120) :
      0 < q 0 / u^3 + q 1 / v^3 + q 3 / t^3 := by
    have ha := fee hs a (by norm_num) ht cmp
    have hb := fee hw b (by norm_num) ht cmq
    have hc := div_lt_div_of_pos_right (sm.trans c) (pow_pos ht 3)
    rw [add_div] at hc
    rw [neg_div] at ha hb
    linarith only [ha,hb,hc]
  rcases h with ⟨p₁,p₂⟩ | ⟨p₁,p₂⟩
  · exact enough (by norm_num) (by norm_num) p₁ p₂ (by norm_num)
  exact enough (s := 1) zero_lt_one (by norm_num) (by simpa using p₁) p₂ (by norm_num)

private theorem ratio (low : X 1 ≤ 0) (crit : Equilibrium p q X)
    (mass : ∑ i, weight p q X i < 0) :
    41/200 * dist X (p 2) < dist X (p 3) := by
  have h := crit.2
  rw [field_eq,sub_eq_zero,Fin.sum_univ_five (fun i => weight p q X i • p i)] at h
  have eq := congrArg (fun z : Space => z 1) h
  simp only [PiLp.add_apply,PiLp.smul_apply,smul_eq_mul,
    show p 0 1 = 0 by simp [p,sites,embed,site],
    show p 1 1 = 0 by simp [p,sites,embed,site],mul_zero,zero_add] at eq
  have pos (i) := dist_pos.mpr (crit.1 i)
  have neg : weight p q X 4 * p 4 1 < 0 := by
    have up : 0 < weight p q X 4 :=
      div_pos (witness.pos 4 (by decide) (by decide)) (pow_pos (pos 4) _)
    have hn : p 4 1 < 0 := by
      change ((site 4).2 : ℝ) < 0
      exact_mod_cast (show (site 4).2 < 0 by decide +kernel)
    exact mul_neg_of_pos_of_neg up hn
  have cmp : 0 < weight p q X 2 * p 2 1 + weight p q X 3 * p 3 1 := by
    linarith only [eq,neg,mul_nonneg_of_nonpos_of_nonpos mass.le low]
  have qa : q 2 * p 2 1 < 4335 := by
    change (strength 2 : ℝ) * ((site 2).2 : ℝ) < 4335
    exact_mod_cast (show strength 2 * (site 2).2 < 4335 by decide +kernel)
  have qb : q 3 * p 3 1 < -377/10 := by
    change (strength 3 : ℝ) * ((site 3).2 : ℝ) < -377/10
    exact_mod_cast (show strength 3 * (site 3).2 < -377/10 by decide +kernel)
  unfold weight at cmp
  rw [div_mul_eq_mul_div,div_mul_eq_mul_div] at cmp
  have a := div_lt_div_of_pos_right qa (pow_pos (pos 2) 3)
  have b := div_lt_div_of_pos_right qb (pow_pos (pos 3) 3)
  have ab : (377/10) / dist X (p 3)^3 < 4335 / dist X (p 2)^3 := by
    rw [neg_div,neg_div] at b
    linarith only [a,b,cmp]
  rw [div_lt_div_iff₀ (pow_pos (pos 3) _) (pow_pos (pos 2) _)] at ab
  apply lt_of_pow_lt_pow_left₀ 3 (pos 3).le
  linarith only [ab,pow_pos (pos 2) 3]

private theorem square (on : X 2 = 0) (i : Fin 5) :
    dist X (p i)^2 =
      (X 0 - ((site i).1 : ℝ))^2 + (X 1 - ((site i).2 : ℝ))^2 := by
  rw [dist_eq_norm,Chart.norm_sq]
  simp [p,sites,embed,on]

/-- Even negative-mass equilibria on or below the wall are impossible. -/
theorem positive (on : X 2 = 0) (crit : Equilibrium p q X)
    (mass : ∑ i, weight p q X i < 0) : 0 < X 1 := by
  by_contra! low
  have pos (i) := dist_pos.mpr (crit.1 i)
  have h := bounds (x := X 0) low (pos 0) (pos 1) (pos 2) (pos 3)
    (ratio low crit mass)
  have a := square on 0
  have b := square on 1
  have c := square on 2
  have d := square on 3
  rw [show site 0 = (-1328509062806806/10^15,0) from rfl] at a
  rw [show site 1 = (-415402374065372/10^15,0) from rfl] at b
  rw [show site 2 = (-3897020301335048/10^15,9558145277377371/10^15) from rfl] at c
  rw [show site 3 = (-1268037090141846/10^15,-312917861626347/10^15) from rfl] at d
  norm_num only [Rat.cast_neg,Rat.cast_div,Rat.cast_pow,Rat.cast_ofNat,Rat.cast_zero,
    sub_neg_eq_add,sub_zero] at a b c d h
  have major := compare (pos 3) (h a b c d)
  have plus (i : Fin 5) (hi : i ≠ 0) (hj : i ≠ 1) :
      0 < q i / dist X (p i)^3 := div_pos (witness.pos i hi hj) (pow_pos (pos i) _)
  rw [Fin.sum_univ_five] at mass
  unfold weight at mass
  linarith only [major,plus 2 (by decide) (by decide),plus 4 (by decide) (by decide),mass]

/-- Every ordinary planar maximum in this example lies strictly above the marked line. -/
theorem upper (mx : Peak.Maximum p q normal 0 X) : 0 < ⟪e,X - p 0⟫ := by
  have root := mem_iff.mp mx.crit
  have neg := ((crest_iff witness.unit witness.level mx.plane root.1).mp mx.down).1
  rw [show ⟪e,X - p 0⟫ = X 1 from height (show (site 0).2 = 0 from rfl) X]
  exact positive ((vertical X).symm.trans mx.plane) root neg

end
end Max.Hypotheses.PolyMax.Scratch.Maxima.Duality.SmallTripleFar
