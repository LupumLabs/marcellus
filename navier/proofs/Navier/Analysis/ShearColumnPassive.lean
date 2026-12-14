import Navier.Analysis.ShearColumnSupport
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.SpecialFunctions.ExpDeriv

/-!
#. Transfer into the first eigenspace costs adjoint energy

In reverse time t write q = exp(t) P(T,T-t)* g, E = ‖q‖², L = ‖Π₁ q‖,
R = ‖(1-Π₁) q‖. The entire first eigenspace is needed. Drift and roll
transport within it are skew. A unit vector in it has gradient bounded
pointwise by 2. The column roll at forward time T-t has norm at most
exp(-T) exp(t) b. Thus L can grow only at the expense of R, while the
gap to the next eigenvalue dissipates at least 2 R² per unit time.

For the total scalar u + U the inserted source U lies in this same
eigenspace. W is the accumulated pairing of this source with the
unscaled adjoint. The initial copy of U adds one more terminal pairing.
The differential inequalities and the two endpoint identifications
are inputs here. No evolution theorem for the PDE is assumed in Lean.
-/

namespace Navier.Shear.Nonlinear.Column

open Set Real

set_option autoImplicit false
noncomputable section

variable {H : Type*} [NormedAddCommGroup H]

/-- Scalar data of a single reverse adjoint. Right derivatives allow L to
vanish, including at t = 0, where the detector has eigenvalue two. -/
structure PassivePath (c : Response H) (T : ℝ) where
  E : ℝ → ℝ
  L : ℝ → ℝ
  W : ℝ → ℝ
  energy : ContinuousOn E (Icc 0 T)
  low : ContinuousOn L (Icc 0 T)
  source : ContinuousOn W (Icc 0 T)
  initial : E 0 = 1 ∧ L 0 = 0 ∧ W 0 = 0
  projection : ∀ t ∈ Icc 0 T, L t ^ 2 ≤ E t
  rates : ∀ t ∈ Ico 0 T, ∃ e l w r : ℝ,
    HasDerivWithinAt E e (Ici t) t ∧ HasDerivWithinAt L l (Ici t) t ∧
    HasDerivWithinAt W w (Ici t) t ∧ e ≤ -2 * r^2 ∧
    l ≤ 2 * exp (-T) * c.roll * exp t * r ∧ w ≤ 6 * exp (-t) * L t
  passive : ‖c.passive‖^2 = exp (-T)^2 * E T
  forced : c.forced ≤ W T + 6 * exp (-T) * L T

namespace PassivePath

variable {c : Response H} {T t u x m d : ℝ}

theorem decreases {f : ℝ → ℝ} (hu : u ≤ t) (hc : ContinuousOn f (Icc u t))
    (hd : ∀ s ∈ Ico u t, ∃ v, HasDerivWithinAt f v (Ici s) s ∧ v ≤ 0) :
    f t ≤ f u := by
  refine image_le_of_liminf_slope_right_le_deriv_boundary hc (B := fun _ => f u)
    (B' := fun _ => 0) le_rfl continuousOn_const
    (fun s _ => (hasDerivAt_const s _).hasDerivWithinAt) ?_ (right_mem_Icc.mpr hu)
  intro s hs y hy
  obtain ⟨v, hv, hv'⟩ := hd s hs
  exact hv.liminf_right_slope_le (hv'.trans_lt hy)

theorem energy_le (p : PassivePath c T) (hu : 0 ≤ u) (hut : u ≤ t) (ht : t ≤ T) :
    p.E t ≤ p.E u := by
  apply decreases hut (p.energy.mono (Icc_subset_Icc hu ht))
  intro s hs
  obtain ⟨e, _, _, r, he, _, _, hr, _⟩ := p.rates s ⟨hu.trans hs.1, hs.2.trans_le ht⟩
  exact ⟨e, he, hr.trans (by linarith only [sq_nonneg r])⟩

private theorem decay (s : ℝ) :
    HasDerivAt (fun y => exp (-y)) (-exp (-s)) s := by
  simpa using (hasDerivAt_id' s).neg.exp

/-- At a cut u the remaining source copies and the initial copy together
weigh exp(-u). Their common energy is at most the energy at the cut. -/
private theorem remaining (p : PassivePath c T) (hu : u ∈ Icc 0 T) :
    c.forced ≤ p.W u + 6 * exp (-u) * √(p.E u) := by
  have low (s : ℝ) (hs : s ∈ Icc u T) : p.L s ≤ √(p.E u) :=
    le_sqrt_of_sq_le ((p.projection s ⟨hu.1.trans hs.1, hs.2⟩).trans
      (p.energy_le hu.1 hs.1 hs.2))
  refine p.forced.trans ((add_le_add le_rfl (mul_le_mul_of_nonneg_left
    (low T (right_mem_Icc.mpr hu.2)) (by positivity))).trans ?_)
  apply decreases (f := fun s => p.W s + 6 * exp (-s) * √(p.E u)) hu.2
    ((p.source.mono (Icc_subset_Icc_left hu.1)).add (by fun_prop))
  intro s hs
  obtain ⟨_, _, w, _, _, _, hw, _, _, hw'⟩ := p.rates s ⟨hu.1.trans hs.1, hs.2⟩
  refine ⟨_, hw.add (((decay s).const_mul 6).mul_const _).hasDerivWithinAt, ?_⟩
  linarith only [hw', mul_le_mul_of_nonneg_left (low s (Ico_subset_Icc_self hs))
    (show 0 ≤ 6 * exp (-s) by positivity)]

/-- Integral of (1 - x exp(t-u))² up to the cut u. -/
def cost (x u : ℝ) :=
  u - 2 * x * (1 - exp (-u)) + x^2 / 2 * (1 - exp (-u)^2)

private def primitive (x u t : ℝ) :=
  t - 2 * x * (exp (t-u) - exp (-u)) + x^2 / 2 * (exp (t-u)^2 - exp (-u)^2)

private theorem slope (x u t : ℝ) :
    HasDerivAt (primitive x u) ((1 - x * exp (t-u))^2) t := by
  have h := ((hasDerivAt_id' t).sub_const u).exp
  refine (((hasDerivAt_id' t).sub ((h.sub_const (exp (-u))).const_mul (2 * x))).add
    (((h.pow 2).sub_const (exp (-u)^2)).const_mul (x^2 / 2))).congr_deriv ?_
  simp only [Nat.cast_ofNat, Nat.reduceSub, pow_one]
  ring

private theorem charge {b r : ℝ} (hm : 0 < m) :
    6 * (exp (-t) - x * exp (-u)) * (2 * b * exp t * r) + m * (-2 * r^2) ≤
      18 * b^2 / m * (1 - x * exp (t-u))^2 := by
  have prod : (exp (-t) - x * exp (-u)) * exp t = 1 - x * exp (t-u) := by
    rw [sub_mul, mul_assoc, ← exp_add, ← exp_add, neg_add_cancel, exp_zero,
      show -u + t = t - u by ring]
  rw [show 6 * (exp (-t) - x * exp (-u)) * (2 * b * exp t * r) =
      12 * b * r * ((exp (-t) - x * exp (-u)) * exp t) by ring, prod]
  apply le_of_mul_le_mul_left _ hm
  rw [← mul_assoc m (_ / _), mul_div_cancel₀ _ hm.ne']
  linarith only [sq_nonneg (m * r - 3 * b * (1 - x * exp (t-u)))]

/-- A smaller transfer coefficient can leave part of the energy loss
unused. Keep that cumulative loss until the cut. -/
structure Transfer (p : PassivePath c T) (B : ℝ) (loss : ℝ → ℝ) : Prop where
  zero : loss 0 = 0
  continuous : ContinuousOn loss (Icc 0 T)
  rates : ∀ t ∈ Ico 0 T, ∃ e l w r : ℝ,
    HasDerivWithinAt (fun s => p.E s + loss s) e (Ici t) t ∧
    HasDerivWithinAt p.L l (Ici t) t ∧ HasDerivWithinAt p.W w (Ici t) t ∧
    e ≤ -2 * r^2 ∧ l ≤ 2 * exp (-T) * B * exp t * r ∧ w ≤ 6 * exp (-t) * p.L t

/-- The storage retains all three coupled quantities while the transfer
to the slow modes is still being charged. -/
private theorem before_cut (p : PassivePath c T) {B : ℝ} {loss : ℝ → ℝ}
    (paid : p.Transfer B loss) (hu : u ∈ Icc 0 T) (hx : x ≤ 1) (hm : 0 < m) :
    p.W u + 6 * (exp (-u) - x * exp (-u)) * p.L u + m * (p.E u + loss u) ≤
      m + 18 * (exp (-T) * B)^2 / m * cost x u := by
  let k := 18 * (exp (-T) * B)^2 / m
  let F (s : ℝ) := p.W s + 6 * (exp (-s) - x * exp (-u)) * p.L s +
    m * (p.E s + loss s) - k * primitive x u s
  have ct : ContinuousOn F (Icc 0 u) := by
    have a := p.source.mono (Icc_subset_Icc_right hu.2)
    have b := p.low.mono (Icc_subset_Icc_right hu.2)
    have e := p.energy.mono (Icc_subset_Icc_right hu.2)
    have g := paid.continuous.mono (Icc_subset_Icc_right hu.2)
    unfold F primitive
    fun_prop
  have cap : F u ≤ F 0 := by
    apply decreases hu.1 ct
    intro s hs
    obtain ⟨e, l, w, r, he, hl, hw, he', hl', hw'⟩ := paid.rates s ⟨hs.1, hs.2.trans_le hu.2⟩
    have nonneg : 0 ≤ 6 * (exp (-s) - x * exp (-u)) := by
      apply mul_nonneg (by norm_num)
      exact sub_nonneg.mpr ((mul_le_of_le_one_left (exp_pos _).le hx).trans
        (exp_le_exp.mpr (neg_le_neg hs.2.le)))
    have weight := (((decay s).sub_const (x * exp (-u))).const_mul 6).hasDerivWithinAt
      (s := Ici s)
    refine ⟨_, (((hw.add (weight.mul hl)).add (he.const_mul m)).sub
      ((slope x u s).const_mul k).hasDerivWithinAt), ?_⟩
    unfold k
    linarith only [hw', mul_le_mul_of_nonneg_left hl' nonneg,
      mul_le_mul_of_nonneg_left he' hm.le,
      charge (t := s) (u := u) (x := x) (b := exp (-T) * B) (r := r) hm]
  have start : F 0 = m := by simp [F, p.initial.1, p.initial.2.1, p.initial.2.2, paid.zero, primitive]
  have stop : primitive x u u = cost x u := by simp [primitive, cost]
  rw [start] at cap
  unfold F at cap
  rw [stop, sub_le_iff_le_add] at cap
  exact cap

/-- A joint bound for the forced reading and a price d on the final
normalized passive energy. With an early cut use x = 1. At the full
horizon any fraction x of the initial copy may be charged to energy. -/
theorem joint_with_loss (p : PassivePath c T) {B : ℝ} {loss : ℝ → ℝ}
    (paid : p.Transfer B loss) (hu : u ∈ Icc 0 T) (hx : x ∈ Icc 0 1)
    (cut : x = 1 ∨ u = T) (hd : 0 ≤ d) (hm : d < m) :
    c.forced + d * p.E T + m * loss u ≤
      m + 9 * (x * exp (-u))^2 / (m - d) + 18 * (exp (-T) * B)^2 / m * cost x u := by
  have start := p.before_cut paid hu hx.2 (hd.trans_lt hm)
  have endpt : c.forced ≤ p.W u + 6 * (exp (-u) - x * exp (-u)) * p.L u +
      6 * (x * exp (-u)) * √(p.E u) := by
    rcases cut with rfl | rfl
    · simpa using p.remaining hu
    have h := mul_le_mul_of_nonneg_left (le_sqrt_of_sq_le (p.projection u hu))
      (show 0 ≤ 6 * (x * exp (-u)) by have := hx.1; positivity)
    linarith only [p.forced, h]
  have penalty : 6 * (x * exp (-u)) * √(p.E u) ≤
      (m - d) * p.E u + 9 * (x * exp (-u))^2 / (m - d) := by
    have pos := sub_pos.mpr hm
    have sq := sq_sqrt ((sq_nonneg _).trans (p.projection u hu))
    apply le_of_mul_le_mul_right _ pos
    rw [add_mul, div_mul_cancel₀ _ pos.ne']
    linarith only [sq_nonneg ((m - d) * √(p.E u) - 3 * (x * exp (-u))),
      congrArg (fun z => (m - d)^2 * z) sq]
  linarith only [start, endpt, penalty,
    mul_le_mul_of_nonneg_left (p.energy_le hu.1 hu.2 le_rfl) hd]

/-- A joint bound for the forced reading and a price d on the final
normalized passive energy. With an early cut use x = 1. At the full
horizon any fraction x of the initial copy may be charged to energy. -/
theorem joint (p : PassivePath c T) (hu : u ∈ Icc 0 T) (hx : x ∈ Icc 0 1)
    (cut : x = 1 ∨ u = T) (hd : 0 ≤ d) (hm : d < m) :
    c.forced + d * p.E T ≤
      m + 9 * (x * exp (-u))^2 / (m - d) + 18 * (exp (-T) * c.roll)^2 / m * cost x u := by
  have paid : p.Transfer c.roll (fun _ => 0) := by
    refine ⟨rfl, continuousOn_const, ?_⟩
    simpa only [add_zero] using p.rates
  simpa using p.joint_with_loss paid hu hx cut hd hm

/-- A constant price on the low amplitude gives the transfer deficit
without any source term. -/
private theorem low_charge (p : PassivePath c T) (ht : t ∈ Icc 0 T) {z : ℝ} (hz : 0 ≤ z) :
    2 * z * p.L t + p.E t ≤
      1 + z^2 * (exp (-T) * c.roll)^2 * (exp t ^ 2 - 1) := by
  let F (s : ℝ) := 2 * z * p.L s + p.E s -
    z^2 * (exp (-T) * c.roll)^2 * (exp s ^ 2 - 1)
  have cap : F t ≤ F 0 := by
    apply decreases ht.1
    · have b := p.low.mono (Icc_subset_Icc_right ht.2)
      have e := p.energy.mono (Icc_subset_Icc_right ht.2)
      unfold F
      fun_prop
    intro s hs
    obtain ⟨e, l, _, r, he, hl, _, he', hl', _⟩ := p.rates s ⟨hs.1, hs.2.trans_le ht.2⟩
    refine ⟨_, ((hl.const_mul (2 * z)).add he).sub
      ((((hasDerivAt_exp s).fun_pow 2).sub_const 1).const_mul
        (z^2 * (exp (-T) * c.roll)^2)).hasDerivWithinAt, ?_⟩
    norm_num
    linarith only [mul_le_mul_of_nonneg_left hl' (show 0 ≤ 2 * z by positivity),
      he', sq_nonneg (r - z * exp (-T) * c.roll * exp s)]
  have start : F 0 = 1 := by simp [F, p.initial.1, p.initial.2.1]
  rw [start] at cap
  exact sub_le_iff_le_add.mp cap

/-- Every low component has to be paid for from the same accumulated
dissipation. This holds at every cut, even for zero roll. -/
theorem low_deficit (p : PassivePath c T) (ht : t ∈ Icc 0 T) (hl : 0 ≤ p.L t) :
    p.L t ^ 2 ≤ (exp (-T) * c.roll)^2 * (exp t ^ 2 - 1) * (1 - p.E t) := by
  let C := (exp (-T) * c.roll)^2 * (exp t ^ 2 - 1)
  have nonneg : 0 ≤ C := mul_nonneg (sq_nonneg _)
    (sub_nonneg.mpr (one_le_pow₀ (one_le_exp_iff.mpr ht.1)))
  have cap (z : ℝ) (hz : 0 ≤ z) : 2 * z * p.L t + p.E t ≤ 1 + z^2 * C := by
    unfold C
    rw [← mul_assoc _ ((exp (-T) * c.roll)^2)]
    exact p.low_charge ht hz
  change p.L t ^ 2 ≤ C * _
  rcases nonneg.eq_or_lt with zero | pos
  · rw [← zero, zero_mul]
    rcases hl.eq_or_lt with h | h
    · simp [← h]
    have small := p.energy_le le_rfl ht.1 ht.2
    rw [p.initial.1] at small
    have hcap := cap ((2 - p.E t) / p.L t) (div_nonneg (by linarith only [small]) h.le)
    rw [← zero, mul_zero, mul_assoc, div_mul_cancel₀ _ h.ne'] at hcap
    linarith only [hcap, small]
  have hcap := cap (p.L t / C) (div_nonneg hl pos.le)
  field_simp at hcap
  linarith only [hcap]

/-- With the full spectral gap, the initial mismatch with the first
eigenspace gives a quantitative cost even when the forced reading is
ignored. This estimate is exact at zero roll. -/
theorem observable (p : PassivePath c T) (ht : 0 ≤ T)
    (gap : ∀ t ∈ Ico 0 T, 0 ≤ p.L t ∧ ∃ e,
      HasDerivWithinAt p.E e (Ici t) t ∧ e ≤ -2 * (p.E t - p.L t ^ 2)) :
    p.E T ≤ exp (-T)^2 + c.roll^2 / 2 * (1 - exp (-T)^2)^2 * (1 - p.E T) := by
  let k := (exp (-T) * c.roll)^2 * (1 - p.E T)
  let F (s : ℝ) := exp s ^ 2 * p.E s - k / 2 * (exp s ^ 2 - 1)^2
  have cap : F T ≤ F 0 := by
    apply decreases ht
    · have h := p.energy
      unfold F
      fun_prop
    intro s hs
    obtain ⟨hl, e, he, he'⟩ := gap s hs
    have low : p.L s ^ 2 ≤ k * (exp s ^ 2 - 1) := by
      unfold k
      rw [mul_right_comm]
      refine (p.low_deficit (Ico_subset_Icc_self hs) hl).trans ?_
      exact mul_le_mul_of_nonneg_left
        (sub_le_sub_left (p.energy_le hs.1 hs.2.le le_rfl) _)
        (mul_nonneg (sq_nonneg _) (sub_nonneg.mpr (one_le_pow₀ (one_le_exp_iff.mpr hs.1))))
    have ds := (hasDerivAt_exp s).fun_pow 2
    refine ⟨_, (ds.hasDerivWithinAt.mul he).sub
      ((((ds.sub_const 1).fun_pow 2).const_mul (k / 2)).hasDerivWithinAt), ?_⟩
    norm_num
    linarith only [mul_le_mul_of_nonneg_left he' (sq_nonneg (exp s)),
      mul_le_mul_of_nonneg_left low (sq_nonneg (exp s))]
  have start : F 0 = 1 := by simp [F, p.initial.1]
  rw [start] at cap
  have finish := mul_le_mul_of_nonneg_left cap (sq_nonneg (exp (-T)))
  unfold F k at finish
  rw [exp_neg] at finish ⊢
  have pos := exp_pos T
  field_simp at finish ⊢
  linarith only [finish]

end PassivePath
end
end Navier.Shear.Nonlinear.Column

/-- info: 'Navier.Shear.Nonlinear.Column.PassivePath.joint' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Shear.Nonlinear.Column.PassivePath.joint

/-- info: 'Navier.Shear.Nonlinear.Column.PassivePath.low_deficit' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Shear.Nonlinear.Column.PassivePath.low_deficit

/-- info: 'Navier.Shear.Nonlinear.Column.PassivePath.observable' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Shear.Nonlinear.Column.PassivePath.observable
