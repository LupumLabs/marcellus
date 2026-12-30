import Max.Hypotheses.PolyMax.Annulus.Duo.Flat

/-! # Opposite strong charges with a slim excess

The first strong charge exceeds the second by a factor between 1 + 1/M^9
and 4 in absolute value, and the signs differ. The zero of the pair lies
beyond the weaker site, up to four times the tenth power of the bound away
from the stronger one. The excess of the distance ratio over one replaces
the fixed margin of `Peer`. It is at least 1/(3 M^9), far above the relative
size of the weak field outside the weak balls. Recovery from the weaker
strong site, averaged with the identity, contracts on the ball around the
zero at a rate set by the excess.
-/

namespace Max.Hypotheses.PolyMax.Annulus

open Electrostatics Finset Metric Conditioned.WeakSite Sheet
open Dominant (step)

set_option autoImplicit false
noncomputable section

variable {n : ℕ} {p : Fin n → Space} {q : Fin n → ℝ} {a b i : Fin n} {M : ℝ} {x : Space}

namespace Duo

/-- The zero for opposite signs, from the first strong site. -/
theorem zero_sub_unlike : zero p q a b false - p a =
    (ratio (q a) (q b) / (ratio (q a) (q b) - 1)) • (p b - p a) := by
  rw [zero_sub_left, show polarity false = -1 by norm_num [polarity], ← sub_eq_add_neg]

/-- In a weak ball, if the field of the two strong sources is at least twice
the first strength over the eighth power of the bound, the target is at
least once that. -/
theorem Wide.target_of_field (h : Wide p q a b M) (hi : i ≠ a) (hib : i ≠ b)
    (hx : x ∈ closedBall (p i) (1/(2*M)))
    (pair : 2 * (|q a| / (M^2)^4) ≤ ‖source (q a) (x - p a) + source (q b) (x - p b)‖) :
    |q a| / (M^2)^4 ≤ ‖target p q i x‖ := by
  have hm := h.pos
  let T := ((univ.erase i).erase a).erase b
  have ma : a ∈ univ.erase i := mem_erase.mpr ⟨hi.symm, mem_univ a⟩
  have mb : b ∈ (univ.erase i).erase a :=
    mem_erase.mpr ⟨h.distinct.symm, mem_erase.mpr ⟨hib.symm, mem_univ b⟩⟩
  have eq : target p q i x = -((source (q a) (x - p a) + source (q b) (x - p b)) +
      ∑ j ∈ T, source (q j) (x - p j)) := by
    rw [target, ← add_sum_erase _ _ ma, ← add_sum_erase _ _ mb, add_assoc]
  have sub : ∀ j ∈ T, j ≠ a ∧ j ≠ b := fun j hj =>
    ⟨(mem_erase.mp (mem_erase.mp hj).2).1, (mem_erase.mp hj).1⟩
  have far : ∀ j ∈ T, (1:ℝ) ≤ M * dist x (p j) := fun j hj => by
    have ne : j ≠ i := (mem_erase.mp (mem_erase.mp (mem_erase.mp hj).2).2).1
    have f := h.ball_off hx j ne
    rw [div_le_iff₀ hm] at f
    linarith only [f]
  have w := h.weak_field sub one_pos hm far
  have tri := norm_sub_norm_le (source (q a) (x - p a) + source (q b) (x - p b))
    (-(∑ j ∈ T, source (q j) (x - p j)))
  rw [sub_neg_eq_add, norm_neg] at tri
  have s : |q a| / M^47 * (M / 1)^2 ≤ |q a| / (M^2)^4 := by
    have g := h.pow_gain (j := 8) (k := 37) (m := 45) rfl (c := 1) (by norm_num)
    rw [show |q a| / M^47 * (M / 1)^2 = |q a| * (1 / M^45) by field_simp,
      show |q a| / (M^2)^4 = |q a| * (1 / M^8) by ring]
    exact mul_le_mul_of_nonneg_left g (abs_nonneg _)
  rw [eq, norm_neg]
  linarith only [tri, w, pair, s]

namespace Wide

variable (h : Wide p q a b M)

include h

/-- With the factor 1 + 1/M^9 between the strengths, the excess of the
distance ratio over one is bounded below. -/
theorem excess (apart : (1 + 1/M^9) * |q b| ≤ |q a|) :
    1/(3*M^9) ≤ ratio (q a) (q b) - 1 := by
  have hm := h.pos
  have pb := abs_pos.mpr h.active
  have m9 : 1 ≤ M^9 := one_le_pow₀ (by linarith only [h.large])
  have t₀ : 0 < 1/(3*M^9) := by positivity
  have t₁ : 1/(3*M^9) ≤ 1 := by
    rw [div_le_one (by positivity)]
    linarith only [m9]
  have sq : (1 + 1/(3*M^9))^2 =
      1 + 3 * (1/(3*M^9)) - 1/(3*M^9) * (1 - 1/(3*M^9)) := by ring
  have drop : 0 ≤ 1/(3*M^9) * (1 - 1/(3*M^9)) := mul_nonneg t₀.le (sub_nonneg.mpr t₁)
  have root : 1 + 1/(3*M^9) ≤ ratio (q a) (q b) := by
    rw [ratio, Real.le_sqrt' (by positivity), le_div_iff₀ pb]
    refine le_trans (mul_le_mul_of_nonneg_right ?_ pb.le) apart
    rw [show 1/M^9 = 3 * (1/(3*M^9)) by field_simp]
    linarith only [sq, drop]
  linarith only [root]

/-- With a first charge of at most four times the second, the excess is at
most one. -/
theorem slight (close : |q a| ≤ 4 * |q b|) : ratio (q a) (q b) - 1 ≤ 1 := by
  have pb := abs_pos.mpr h.active
  have two : ratio (q a) (q b) ≤ 2 := by
    rw [ratio, Real.sqrt_le_iff]
    refine ⟨by norm_num, ?_⟩
    rw [div_le_iff₀ pb]
    exact close.trans_eq (by ring)
  linarith only [two]

/-- With a positive excess the zero for opposite signs stays at the scale of
the separation from the stronger site. -/
theorem unlike_left (ex : 0 < ratio (q a) (q b) - 1) :
    4/M ≤ dist (zero p q a b false) (p a) := by
  have hm := h.pos
  have gap : 4/M ≤ ‖p b - p a‖ := by
    rw [← dist_eq_norm, div_le_iff₀' hm]
    exact h.sep b a h.distinct.symm
  have one : 1 ≤ ratio (q a) (q b) / (ratio (q a) (q b) - 1) := by
    rw [le_div_iff₀ ex]
    linarith only [ex]
  rw [dist_eq_norm, zero_sub_unlike, norm_smul, Real.norm_eq_abs,
    abs_of_pos (by linarith only [one])]
  exact gap.trans (le_mul_of_one_le_left (norm_nonneg _) one)

/-- With an excess of at most one it stays as far from the weaker site. -/
theorem unlike_right (ex : 0 < ratio (q a) (q b) - 1) (le : ratio (q a) (q b) - 1 ≤ 1) :
    4/M ≤ dist (zero p q a b false) (p b) := by
  have hm := h.pos
  have gap : 4/M ≤ ‖p b - p a‖ := by
    rw [← dist_eq_norm, div_le_iff₀' hm]
    exact h.sep b a h.distinct.symm
  have ne : ratio (q a) (q b) - 1 ≠ 0 := ex.ne'
  have c : ratio (q a) (q b) / (ratio (q a) (q b) - 1) - 1 =
      1 / (ratio (q a) (q b) - 1) := by
    field_simp
    ring
  have e : zero p q a b false - p b = (1 / (ratio (q a) (q b) - 1)) • (p b - p a) := by
    calc
      _ = (zero p q a b false - p a) - (p b - p a) := by abel
      _ = (ratio (q a) (q b) / (ratio (q a) (q b) - 1) - 1) • (p b - p a) := by
        rw [zero_sub_unlike]
        module
      _ = _ := by rw [c]
  have one : 1 ≤ 1 / (ratio (q a) (q b) - 1) := by
    rw [le_div_iff₀ ex]
    linarith only [le]
  rw [dist_eq_norm, e, norm_smul, Real.norm_eq_abs, abs_of_pos (by linarith only [one])]
  exact gap.trans (le_mul_of_one_le_left (norm_nonneg _) one)

/-- With a first charge larger by a factor between 1 + 1/M^9 and 4 and weak
sites away from the zero for opposite signs, no site is within 1/M of it. -/
theorem unlike_off (apart : (1 + 1/M^9) * |q b| ≤ |q a|) (close : |q a| ≤ 4 * |q b|)
    (clear : ∀ i, i ≠ a → i ≠ b → 1/M ≤ dist (p i) (zero p q a b false)) (j : Fin n) :
    1/M ≤ dist (zero p q a b false) (p j) := by
  have hm := h.pos
  have ex : 0 < ratio (q a) (q b) - 1 := lt_of_lt_of_le (by positivity) (h.excess apart)
  have step : 1/M ≤ 4/M := by
    gcongr
    norm_num
  by_cases ja : j = a
  · rw [ja]
    exact step.trans (h.unlike_left ex)
  by_cases jb : j = b
  · rw [jb]
    exact step.trans (h.unlike_right ex (h.slight close))
  rw [dist_comm]
  exact clear j ja jb

end Wide

/-- The wide class with opposite strong signs, where the first strong charge
exceeds the second by a factor between 1 + 1/M^9 and 4 in absolute value.
The weak sites keep away from the zero of the pair. -/
structure Slim (p : Fin n → Space) (q : Fin n → ℝ) (a b : Fin n) (M : ℝ) : Prop
    extends Wide p q a b M where
  differ : q a * q b < 0
  apart : (1 + 1/M^9) * |q b| ≤ |q a|
  close : |q a| ≤ 4 * |q b|
  clear : ∀ i, i ≠ a → i ≠ b → 1/M ≤ dist (p i) (zero p q a b false)

namespace Slim

variable (h : Slim p q a b M)

include h

theorem kind : like (q a) (q b) = false := decide_eq_false (not_lt.mpr h.differ.le)

/-- The excess of the distance ratio over one is bounded below. -/
theorem excess : 1/(3*M^9) ≤ ratio (q a) (q b) - 1 := h.toWide.excess h.apart

theorem pos_excess : 0 < ratio (q a) (q b) - 1 := by
  have hm := h.pos
  exact lt_of_lt_of_le (by positivity) h.excess

/-- The excess is at most one. -/
theorem slight : ratio (q a) (q b) - 1 ≤ 1 := h.toWide.slight h.close

theorem opp : polarity (like (q a) (q b)) = -1 := by
  rw [h.kind]
  simp [polarity]

theorem margin : ratio (q a) (q b) - 1 ≤
    ratio (q a) (q b) + polarity (like (q a) (q b)) := by
  rw [h.opp]
  exact le_of_eq (sub_eq_add_neg _ _)

/-- The relative size of the weak field is far below the excess. -/
theorem below : 40 * (1/M^41) ≤ ratio (q a) (q b) - 1 := by
  have hm := h.pos
  have g := h.pow_gain (j := 9) (k := 32) (m := 41) rfl (c := 120) (by norm_num)
  rw [show (120:ℝ) / M^41 = 3 * (40 * (1/M^41)) by ring] at g
  have e : 1/(3*M^9) = 1/3 * (1/M^9) := by field_simp
  linarith only [g, h.excess, e]

/-- The relative error of the localization. -/
theorem eta : 7/2 * (1/M^41 / (ratio (q a) (q b) - 1)) ≤ 21/2 * (1/M^32) := by
  have hm := h.pos
  have g := mul_le_mul_of_nonneg_left h.excess (by positivity : (0:ℝ) ≤ 21/2 * (1/M^32))
  rw [show 21/2 * (1/M^32) * (1/(3*M^9)) = 7/2 * (1/M^41) by ring] at g
  rw [show 7/2 * (1/M^41 / (ratio (q a) (q b) - 1)) =
    7/2 * (1/M^41) / (ratio (q a) (q b) - 1) by ring, div_le_iff₀ h.pos_excess]
  exact g

/-- The zero stays at the scale of the separation from the stronger site. -/
theorem zero_left : 4/M ≤ dist (zero p q a b false) (p a) :=
  h.unlike_left h.pos_excess

/-- The zero is at most four times the tenth power of the bound away. -/
theorem zero_reach : dist (zero p q a b false) (p a) ≤ 4 * M^10 := by
  have hm := h.pos
  have ex := h.pos_excess
  have gap : ‖p b - p a‖ ≤ M := by
    rw [← dist_eq_norm]
    exact h.diam b a
  have m9 : 1 ≤ M^9 := one_le_pow₀ (by linarith only [h.large])
  have e := h.excess
  rw [div_le_iff₀ (by positivity)] at e
  have stretch : ratio (q a) (q b) / (ratio (q a) (q b) - 1) ≤ 4 * M^9 := by
    rw [div_le_iff₀ ex]
    have grow := mul_le_mul_of_nonneg_left m9 ex.le
    linarith only [e, grow]
  rw [dist_eq_norm, zero_sub_unlike, norm_smul, Real.norm_eq_abs,
    abs_of_pos (div_pos (by linarith only [ex]) ex)]
  calc
    _ ≤ 4 * M^9 * M := mul_le_mul stretch gap (norm_nonneg _) (by positivity)
    _ = _ := by ring

/-- An equilibrium outside the weak balls is close to the zero of the pair. -/
theorem outer_near (root : Equilibrium p q x) (out : Outer p a b M x) :
    dist x (zero p q a b false) ≤ 1/M^18 := by
  have hm := h.pos
  have bal := h.outer_poised root out
  have near := bal.near_zero h.upper h.pos_excess h.below h.margin
  rw [h.kind] at near
  have near' := near.trans (mul_le_mul_of_nonneg_right h.eta dist_nonneg)
  have small : 21/2 * (1/M^32) ≤ 1/100 := by
    have g := h.inv_pow_le (k := 32) (c := 1050) (by norm_num) (by norm_num)
    linarith only [g]
  have reach := h.zero_reach
  have tri := dist_triangle x (zero p q a b false) (p a)
  have self := mul_le_mul_of_nonneg_right small
    (dist_nonneg (x := x) (y := zero p q a b false))
  have step : 21/2 * (1/M^32) * dist x (p a) ≤
      21/2 * (1/M^32) * dist x (zero p q a b false) + 42 * (1/M^22) := by
    rw [show 42 * (1/M^22) = 21/2 * (1/M^32) * (4 * M^10) by field_simp; ring, ← mul_add]
    exact mul_le_mul_of_nonneg_left (by linarith only [tri, reach]) (by positivity)
  have g := h.pow_gain (j := 18) (k := 4) (m := 22) rfl (c := 64) (by norm_num)
  rw [show (64:ℝ) / M^22 = 64 * (1/M^22) by ring] at g
  have pos : 0 < 1/M^22 := by positivity
  linarith only [near', step, self, g, pos]

/-- The close neighborhood of the zero is inside its ball. -/
theorem core_mem (near : dist x (zero p q a b false) ≤ 1/M^18) :
    x ∈ closedBall (zero p q a b false) (1/(2*M)) := by
  have hm := h.pos
  have g := h.pow_gain (j := 1) (k := 17) (m := 18) rfl (c := 2) (by norm_num)
  rw [pow_one, show (2:ℝ) / M^18 = 2 * (1/M^18) by ring] at g
  refine mem_closedBall.mpr ?_
  rw [show 1/(2*M) = 1/2 * (1/M) by field_simp]
  linarith only [near, g]

/-- Every point of the ball of half the separation scale around the zero is
at least that far from each weak site. -/
theorem ball_outer (hx : x ∈ closedBall (zero p q a b false) (1/(2*M))) :
    Outer p a b M x := by
  intro j ja jb
  have hm := h.pos
  have c : 1/M ≤ dist (p j) (zero p q a b false) := h.clear j ja jb
  have t := dist_triangle (p j) x (zero p q a b false)
  rw [dist_comm (p j) x] at t
  have e : 1/M = 1/(2*M) + 1/(2*M) := by
    field_simp
    ring
  linarith only [c, t, mem_closedBall.mp hx, e]

theorem ball_left (hx : x ∈ closedBall (zero p q a b false) (1/(2*M))) : x ≠ p a := by
  have hm := h.pos
  have z := h.zero_left
  have t := dist_triangle (zero p q a b false) x (p a)
  have r := mem_closedBall.mp hx
  rw [dist_comm] at r
  have e : 4/M = 1/(2*M) + 7/(2*M) := by
    field_simp
    ring
  have far : 7/(2*M) ≤ dist x (p a) := by linarith only [z, t, r, e]
  exact dist_pos.mp (lt_of_lt_of_le (by positivity) far)

/-- Outside the weak balls and off the first strong site, recovery from the
weaker strong site averaged with the identity has a rate below one by an
eighth of the excess. -/
theorem step_deriv (out : Outer p a b M x) (xa : x ≠ p a) :
    ∃ D : Space →L[ℝ] Space, HasFDerivAt (step p q b) D x ∧
      ∀ w, ‖w + D w‖ ≤ 2 * (1 - (ratio (q a) (q b) - 1)/8) * ‖w‖ := by
  have hm := h.pos
  obtain ⟨-, bal⟩ := h.poised_step out xa
  obtain ⟨D, d, twist⟩ := h.step_twist out xa
  refine ⟨D, d, fun w => ?_⟩
  have e41 : 1/M^41 ≤ 1/1024 * (1/M^9) := by
    have g := h.pow_gain (j := 9) (k := 32) (m := 41) rfl (c := 1024) (by norm_num)
    rw [show (1024:ℝ) / M^41 = 1024 * (1/M^41) by ring] at g
    linarith only [g]
  have e38 : 1/M^38 ≤ 1/1024 * (1/M^9) := by
    have g := h.pow_gain (j := 9) (k := 29) (m := 38) rfl (c := 1024) (by norm_num)
    rw [show (1024:ℝ) / M^38 = 1024 * (1/M^38) by ring] at g
    linarith only [g]
  have m9 : 1/M^9 ≤ 1 :=
    (div_le_one (pow_pos hm 9)).mpr (one_le_pow₀ (by linarith only [h.large]))
  have ex : 1/(3*M^9) = 1/3 * (1/M^9) := by field_simp
  have p9 : 0 < 1/M^9 := by positivity
  have a12 : 12/M^41 = 12 * (1/M^41) := by ring
  have a4 : 4/M^38 = 4 * (1/M^38) := by ring
  have grow : (12/M^41 + 4/M^38) * (1 + 2 * (1/M^41)) ≤ (12/M^41 + 4/M^38) * 2 :=
    mul_le_mul_of_nonneg_left (by linarith only [e41, m9]) (by positivity)
  exact bal.damp h.upper h.pos_excess.le h.slight h.margin (by positivity) (twist w)
    (by linarith only [grow, a12, a4, e41, e38, h.excess, ex, p9])

/-- Recovery from the weaker strong site, averaged with the identity,
contracts on the whole ball around the zero. -/
theorem damped : Damped p q b (closedBall (zero p q a b false) (1/(2*M)))
    (1 - (ratio (q a) (q b) - 1)/8) where
  active := h.active
  nonneg := by linarith only [h.slight]
  rate := by linarith only [h.pos_excess]
  convex := convex_closedBall _ _
  closed := isClosed_closedBall
  off := fun x hx j jb => by
    have hm := h.pos
    by_cases ja : j = a
    · exact ja ▸ h.ball_left hx
    exact dist_pos.mp (lt_of_lt_of_le (by positivity) (h.ball_outer hx j ja jb))
  target_ne := fun x hx => (h.poised_step (h.ball_outer hx) (h.ball_left hx)).1
  deriv := fun x hx => h.step_deriv (h.ball_outer hx) (h.ball_left hx)

/-- At the zero the recovered displacement is almost the true one. -/
theorem center_step :
    ‖step p q b (zero p q a b false) - (zero p q a b false - p b)‖ ≤ 1/M^29 := by
  have hm := h.pos
  have ex := h.pos_excess
  obtain ⟨c, hc⟩ : ∃ c, c = zero p q a b false := ⟨_, rfl⟩
  have mem : c ∈ closedBall (zero p q a b false) (1/(2*M)) := by
    rw [hc]
    exact mem_closedBall_self (by positivity)
  obtain ⟨-, bal⟩ := h.poised_step (h.ball_outer mem) (h.ball_left mem)
  have pτ : 0 < ratio (q a) (q b) / (ratio (q a) (q b) - 1) :=
    div_pos (by linarith only [ex]) ex
  have ua : c - p a =
      (ratio (q a) (q b) / (ratio (q a) (q b) - 1)) • (p b - p a) := by
    rw [hc, zero_sub_unlike]
  have near := bal.near h.upper ex h.below h.margin
  have e₁ : (c - p a) - (ratio (q a) (q b) / (ratio (q a) (q b) - 1)) •
      ((c - p a) - step p q b c) =
      (ratio (q a) (q b) / (ratio (q a) (q b) - 1)) •
        (step p q b c - (c - p b)) := by
    calc
      _ = (ratio (q a) (q b) / (ratio (q a) (q b) - 1)) •
          (step p q b c - (c - p b)) + ((c - p a) -
            (ratio (q a) (q b) / (ratio (q a) (q b) - 1)) • (p b - p a)) := by
        module
      _ = _ := by rw [sub_eq_zero.mpr ua, add_zero]
  rw [h.opp, ← sub_eq_add_neg, e₁, ua, norm_smul, norm_smul, Real.norm_eq_abs,
    abs_of_pos pτ] at near
  have d : ‖p b - p a‖ ≤ M := by
    rw [← dist_eq_norm]
    exact h.diam b a
  have cancel : ‖step p q b c - (c - p b)‖ ≤
      7/2 * (1/M^41 / (ratio (q a) (q b) - 1)) * ‖p b - p a‖ :=
    le_of_mul_le_mul_left (near.trans_eq (by ring)) pτ
  rw [← hc]
  apply cancel.trans
  calc
    _ ≤ 21/2 * (1/M^32) * M := mul_le_mul h.eta d (norm_nonneg _) (by positivity)
    _ = 21/2 / M^31 := by field_simp
    _ ≤ _ := h.pow_gain (k := 2) rfl (by norm_num)

theorem inside : Set.MapsTo (damp p q b) (closedBall (zero p q a b false) (1/(2*M)))
    (closedBall (zero p q a b false) (1/(2*M))) := by
  intro x hx
  have hm := h.pos
  have mem : zero p q a b false ∈ closedBall (zero p q a b false) (1/(2*M)) :=
    mem_closedBall_self (by positivity)
  have l := h.damped.lipschitz hx mem
  have t := dist_triangle (damp p q b x) (damp p q b (zero p q a b false))
    (zero p q a b false)
  have c : dist (damp p q b (zero p q a b false)) (zero p q a b false) ≤
      1/2 * (1/M^29) := by
    rw [dist_eq_norm, show damp p q b (zero p q a b false) - zero p q a b false =
      (1/2 : ℝ) • (step p q b (zero p q a b false) - (zero p q a b false - p b)) by
        rw [damp]; module,
      norm_smul, Real.norm_eq_abs, abs_of_pos (by norm_num : (0:ℝ) < 1/2)]
    exact mul_le_mul_of_nonneg_left h.center_step (by norm_num)
  have g : 1/2 * (1/M^29) ≤ (ratio (q a) (q b) - 1)/8 * (1/(2*M)) := by
    have g₁ := h.pow_gain (j := 10) (k := 19) (m := 29) rfl (c := 24) (by norm_num)
    rw [show (24:ℝ) / M^29 = 24 * (1/M^29) by ring] at g₁
    have g₂ := mul_le_mul_of_nonneg_right h.excess
      (by positivity : (0:ℝ) ≤ 1/8 * (1/(2*M)))
    rw [show 1/(3*M^9) * (1/8 * (1/(2*M))) = 1/48 * (1/M^10) by ring] at g₂
    linarith only [g₁, g₂]
  have r := mul_le_mul_of_nonneg_left (mem_closedBall.mp hx) h.damped.nonneg
  refine mem_closedBall.mpr ?_
  linarith only [l, r, t, c, g]

/-- Exactly one equilibrium outside the weak balls. It is regular. -/
theorem unique : ∃ z, Equilibrium p q z ∧ Nondegenerate p q z ∧ Outer p a b M z ∧
    ∀ y, Equilibrium p q y → Outer p a b M y → y = z := by
  have hm := h.pos
  obtain ⟨z, hz, root, only⟩ := h.damped.unique h.inside
    ⟨zero p q a b false, mem_closedBall_self (by positivity)⟩
  exact ⟨z, root, h.damped.regular hz root, h.ball_outer hz,
    fun y ry out => only y (h.core_mem (h.outer_near ry out)) ry⟩

/-- In a weak ball the target is at least the first strength over the eighth
power of the bound. -/
theorem target_lower (hi : i ≠ a) (hib : i ≠ b) (hx : x ∈ closedBall (p i) (1/(2*M))) :
    |q a| / (M^2)^4 ≤ ‖target p q i x‖ := by
  have hm := h.pos
  have qa := abs_pos.mpr h.leading
  have off (j) (hj : j ≠ i) : x ≠ p j :=
    dist_pos.mp (lt_of_lt_of_le (by positivity) (h.ball_off hx j hj))
  have pu : 0 < ‖x - p a‖ := norm_pos_iff.mpr (sub_ne_zero.mpr (off a hi.symm))
  have ua : ‖x - p a‖ ≤ 5/4 * M := by
    rw [← dist_eq_norm]
    exact h.ball_reach hx a
  refine h.target_of_field hi hib hx (le_of_lt ?_)
  by_contra neg
  have m6 : (4096:ℝ) ≤ M^6 :=
    (by norm_num : (4096:ℝ) ≤ 4^6).trans (pow_le_pow_left₀ (by norm_num) h.large 6)
  have small : 4/M^6 ≤ (1/100 : ℝ) := by
    rw [div_le_div_iff₀ (pow_pos hm 6) (by norm_num)]
    linarith only [m6]
  have scale : 2 * (|q a| / (M^2)^4) ≤ 4/M^6 * (|q a| / ‖x - p a‖^2) := by
    rw [show 2 * (|q a| / (M^2)^4) = |q a| * (2 / M^8) by ring,
      show 4/M^6 * (|q a| / ‖x - p a‖^2) = |q a| * (4 / (M^6 * ‖x - p a‖^2)) by ring]
    refine mul_le_mul_of_nonneg_left ?_ qa.le
    rw [div_le_div_iff₀ (pow_pos hm 8) (by positivity)]
    have sq : ‖x - p a‖^2 ≤ (5/4 * M)^2 := pow_le_pow_left₀ pu.le ua 2
    linarith only [mul_le_mul_of_nonneg_left sq (pow_pos hm 6).le, pow_pos hm 8]
  have bal : Poised (q a) (q b) (x - p a) (x - p b) (4/M^6) :=
    ⟨h.leading, h.active, sub_ne_zero.mpr (off a hi.symm), sub_ne_zero.mpr (off b hib.symm),
      by positivity, small, (not_lt.mp neg).trans scale⟩
  rcases le_or_gt (ratio (q a) (q b) - 1) (3 / M^2) with thin | wide
  · have esc := bal.escape h.upper h.differ
    rw [show x - p a - (x - p b) = p b - p a by abel, ← dist_eq_norm, ← dist_eq_norm] at esc
    have k : ratio (q a) (q b) - 1 + 3 * (4/M^6) ≤ 25/8 * (1/M^2) := by
      have g := h.pow_gain (j := 2) (k := 4) (m := 6) rfl (c := 96) (by norm_num)
      rw [show (96:ℝ) / M^6 = 8 * (3 * (4/M^6)) by ring] at g
      rw [show 3 / M^2 = 3 * (1/M^2) by ring] at thin
      linarith only [thin, g]
    have e := (h.sep b a h.distinct.symm).trans (mul_le_mul_of_nonneg_left
      (esc.trans (mul_le_mul k (h.ball_reach hx a) dist_nonneg (by positivity))) hm.le)
    rw [show M * (25/8 * (1/M^2) * (5/4 * M)) = 125/32 by field_simp; norm_num] at e
    norm_num at e
  · have fine : 40 * (4/M^6) ≤ ratio (q a) (q b) - 1 := by
      have g := h.pow_gain (j := 2) (k := 4) (m := 6) rfl (c := 160) (by norm_num)
      rw [show (160:ℝ) / M^6 = 40 * (4/M^6) by ring] at g
      rw [show 3 / M^2 = 3 * (1/M^2) by ring] at wide
      have pos : 0 < 1/M^2 := by positivity
      linarith only [g, wide, pos]
    have near := bal.near_zero h.upper h.pos_excess fine h.margin
    rw [h.kind] at near
    have a₁ : 4/M^6 / (ratio (q a) (q b) - 1) ≤ 4/3 * (1/M^4) := by
      rw [div_le_iff₀ h.pos_excess]
      have g := mul_le_mul_of_nonneg_left wide.le (by positivity : (0:ℝ) ≤ 4/3 * (1/M^4))
      rw [show 4/3 * (1/M^4) * (3 / M^2) = 4/M^6 by ring] at g
      exact g
    have up : 7/2 * (4/M^6 / (ratio (q a) (q b) - 1)) * dist x (p a) ≤ 35/96 * (1/M) := by
      calc
        _ ≤ 7/2 * (4/3 * (1/M^4)) * (5/4 * M) :=
          mul_le_mul (mul_le_mul_of_nonneg_left a₁ (by norm_num)) (h.ball_reach hx a)
            dist_nonneg (by positivity)
        _ = 35/6 * (1/M^3) := by field_simp; norm_num
        _ ≤ _ := by
          have g := h.pow_gain (j := 1) (k := 2) (m := 3) rfl (c := 16) (by norm_num)
          rw [pow_one, show (16:ℝ) / M^3 = 16 * (1/M^3) by ring] at g
          linarith only [g]
    have t := dist_triangle (p i) x (zero p q a b false)
    have r := mem_closedBall.mp hx
    rw [dist_comm, show 1/(2*M) = 1/2 * (1/M) by field_simp] at r
    have pm : 0 < 1/M := by positivity
    linarith only [near, up, t, r, pm, h.clear i hi hib]

/-- Each weak ball of half the separation scale is a background ball. -/
theorem background (hi : i ≠ a) (hib : i ≠ b) :
    Dominant.Background p q a i (M^2) (1/(2*M)) :=
  h.background_of hi hib fun _ hx => h.target_lower hi hib hx

end Slim

end Duo

/-- Opposite signs of the two strong charges, the first larger by a factor
between 1 + 1/M^9 and 4 in absolute value. The weak sites keep away from the
zero beyond the weaker strong site. The number of equilibria is the number
of active weak labels plus one. -/
theorem slim_count (h : Duo.Slim p q a b M) :
    {x | Equilibrium p q x}.encard =
      ((((univ.erase a).erase b).filter fun i => q i ≠ 0).card : ℕ∞) + 1 := by
  obtain ⟨z, rz, -, oz, only⟩ := h.unique
  exact h.count_outer (fun i ia ib => h.background ia ib) rz oz only

/-- Under the same hypotheses every equilibrium is regular. -/
theorem slim_regular (h : Duo.Slim p q a b M) (hx : Equilibrium p q x) :
    Nondegenerate p q x := by
  by_cases out : Duo.Outer p a b M x
  · obtain ⟨z, -, reg, -, only⟩ := h.unique
    rw [only x hx out]
    exact reg
  · exact Duo.Wide.regular_inner (fun i ia ib => h.background ia ib) hx out

end
end Max.Hypotheses.PolyMax.Annulus
