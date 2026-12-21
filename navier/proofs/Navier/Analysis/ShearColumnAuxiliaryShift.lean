import Navier.Analysis.ShearColumnLaunchTail
import Mathlib.Analysis.Calculus.Deriv.Slope

/-!
# Reducing a price violation by shifting the launch

Keep the observation horizon fixed. Move both fields forward by h, then
translate in y by (mean_y + mean_z) h. In the terminal sensor derivative
this cancels constant transport. The maintained source is unchanged.
The comparison uses a frozen, transported scalar, even though the
competing price allows the new scalar to be chosen freely.

The launch test retains heat on every nonconstant mode at rate one,
and any finite selection of the excess squared frequencies. Only that
finite test needs a derivative at launch. All tests below are inputs from
the continuum balances. No finite initial enstrophy is assumed.
-/

namespace Navier.Shear.Nonlinear.Column.AuxiliaryShift

open Set Filter Real LaunchTail
open scoped Topology InnerProductSpace

set_option autoImplicit false
noncomputable section

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
  {c : Response H} {T b E L : ℝ} {r : ℝ → Response H}

/-- Best scalar disturbance for the chosen velocity. -/
def best (c : Response H) := (0.384 : ℝ)⁻¹ • c.passive

theorem best_price (c : Response H) :
    c.amplitude (best c) - 0.192 * c.energy (best c) = price c := by
  rw [Response.amplitude, Response.energy, best, real_inner_smul_right,
    real_inner_self_eq_norm_sq, norm_smul, Real.norm_eq_abs, mul_pow, sq_abs,
    price, value]
  ring

theorem priced (c : Response H) (u : H) :
    c.amplitude u - 0.192 * c.energy u ≤ price c := by
  have hs := sq_nonneg ‖c.passive - (0.384 : ℝ) • u‖
  rw [norm_sub_sq_real, real_inner_smul_right, norm_smul, Real.norm_eq_abs,
    mul_pow, sq_abs] at hs
  unfold Response.amplitude Response.energy price value
  norm_num only [div_eq_mul_inv]
  linarith only [hs]

/-- At launch b is the norm of the nonconstant velocity and E a finite
sum of (squared frequency minus one) times nonconstant modal energy for
velocity and scalar disturbance together. The primitive D includes their
ordinary nonconstant masses. F is the integral of the disturbance work
against −12 B_z cos z. The terminal scalar component perpendicular to
the detector has norm w. The coefficient 2√2 is the detector gradient cap. -/
structure Step (c : Response H) (r : ℝ → Response H) (T b E L : ℝ) where
  velocity : 0 ≤ b
  budget : b ^ 2 ≤ c.spend
  u : ℝ → H
  start : u 0 = best c
  same : r 0 = c
  D : ℝ → ℝ
  F : ℝ → ℝ
  zero : D 0 = 0 ∧ F 0 = 0
  energy : ∀ h ∈ Ioo 0 L, (r h).energy (u h) + 2 * D h ≤
    c.energy (best c) + 2 * F h
  heat : HasDerivWithinAt D (b ^ 2 + ‖best c‖ ^ 2 + E) (Ici 0) 0
  f : ℝ
  work : HasDerivWithinAt F f (Ici 0) 0
  source : f ≤ 12 * √c.spend * ‖best c‖
  w : ℝ
  perp : 0 ≤ w
  total : (c.amplitude (best c)) ^ 2 + w ^ 2 ≤ (6 + exp (-T) * ‖best c‖) ^ 2
  y : ℝ
  terminal : HasDerivWithinAt (fun h => (r h).amplitude (u h)) y (Ici 0) 0
  sensor : -y ≤ 2 * c.amplitude (best c) + 2 * √2 * exp (-T) * b * w

/-- The shifted price dominates a differentiable lower bound.
No derivative of the optimized price or the entire energy is used. -/
theorem balance (a : Step c r T b E L) (time : 0 < L)
    (maximal : ∀ h ∈ Ioo 0 L, price (r h) ≤ price c) :
    0.384 * (b ^ 2 + ‖best c‖ ^ 2 + E) ≤ 0.384 * a.f - a.y := by
  let J := fun h => (r h).amplitude (a.u h) + 0.384 * (a.D h - a.F h)
  have hd : HasDerivWithinAt J (a.y + 0.384 * (b ^ 2 + ‖best c‖ ^ 2 + E - a.f))
      (Ioi 0) 0 :=
    hasDerivWithinAt_Ioi_iff_Ici.mpr (a.terminal.add ((a.heat.sub a.work).const_mul _))
  have hn := (hasDerivWithinAt_iff_tendsto_slope' (show (0 : ℝ) ∉ Ioi 0 by simp)).mp hd
  have bound : a.y + 0.384 * (b ^ 2 + ‖best c‖ ^ 2 + E - a.f) ≤ 0 := by
    apply le_of_tendsto hn
    filter_upwards [Ioo_mem_nhdsGT time] with h hh
    rw [slope_def_field, sub_zero, div_le_iff₀ hh.1, zero_mul]
    dsimp only [J]
    rw [a.same, a.start, a.zero.1, a.zero.2]
    linarith only [a.energy h hh, priced (r h) (a.u h), maximal h hh, best_price c]
  linarith only [bound]

/-- All three bounds hold simultaneously. The sloping lines retain
the launch spend in the estimates of source work and transport. -/
def limit (spend : ℝ) := min 142 (min (117 + 1.57*spend) (51.2 + 9.81*spend))

/-- Young's inequality for the launch work, and a second square for the
terminal transport. Keep the projection cost Y² in the latter and use
the price violation to pay for the launch energy. -/
private theorem envelope {A B R Y W X : ℝ}
    (comparison : 0.384 * (B ^ 2 + A ^ 2 + X) ≤
      4.608 * R * A + 2 * Y + 1.48 * B * W)
    (roll : B ^ 2 ≤ R ^ 2) (passive : A ^ 2 ≤ 1.362 ^ 2)
    (size : Y ^ 2 + W ^ 2 ≤ 6.713 ^ 2)
    (score : 1.68 + 0.192 * (R ^ 2 + A ^ 2) ≤ Y) : X ≤ limit (R^2) := by
  refine le_min ?_ (le_min ?_ ?_)
  · have launch : 4.608 * R * A ≤ 0.76 * R ^ 2 + 4.608 ^ 2 / 3.04 * A ^ 2 := by
      linarith only [sq_nonneg (1.52 * R - 4.608 * A)]
    have terminal : 1.48 * B * W ≤ 0.74 * (B ^ 2 + W ^ 2) := by
      linarith only [sq_nonneg (B - W)]
    linarith only [comparison, roll, passive, size, score, launch, terminal,
      sq_nonneg (Y - 625 / 118.4)]
  · have launch : 4.608*R*A ≤ 0.826*R^2 + 6.43*A^2 := by
      linarith only [sq_nonneg (1.652*R-4.608*A),sq_nonneg A]
    have terminal : 1.48*B*W ≤ 0.9*B^2 + 0.609*W^2 := by
      linarith only [sq_nonneg (1.8*B-1.48*W),sq_nonneg W]
    linarith only [comparison,roll,passive,size,score,launch,terminal,
      sq_nonneg (Y-4.81),sq_nonneg R]
  · have launch : 4.608*R*A ≤ 1.71*R^2 + 3.105*A^2 := by
      linarith only [sq_nonneg (3.42*R-4.608*A),sq_nonneg A]
    have terminal : 1.48*B*W ≤ 2.44*B^2 + 0.225*W^2 := by
      linarith only [sq_nonneg (4.88*B-1.48*W),sq_nonneg W]
    linarith only [comparison,roll,passive,size,launch,terminal,
      sq_nonneg (0.225*Y-1),sq_nonneg R]

/-- First-order relaxation after the shift. R is the whole velocity norm,
B the nonconstant part, A the optimal scalar norm, Y the reading, W its
orthogonal complement norm, f the launch work, and y the terminal rate.
This keeps the unrounded sensor and passive constants. -/
structure Rates (q R B A Y W f y E : ℝ) : Prop where
  speed : 0 ≤ B
  norm : 0 ≤ A
  residual : 0 ≤ W
  spend : B ^ 2 ≤ R ^ 2
  passive : 0.384 * A ≤ q
  total : Y ^ 2 + W ^ 2 ≤ (6 + q * A) ^ 2
  score : 1.68 < Y - 0.192 * (R ^ 2 + A ^ 2)
  source : f ≤ 12 * R * A
  sensor : -y ≤ 2 * Y + 2 * √2 * q * B * W
  balance : 0.384 * (B ^ 2 + A ^ 2 + E) ≤ 0.384 * f - y

theorem rates (a : Step c r T b E L) (time : 0 < L)
    (pass : ‖c.passive‖ ≤ exp (-T)) (violation : 1.68 < price c)
    (maximal : ∀ h ∈ Ioo 0 L, price (r h) ≤ price c) :
    Rates (exp (-T)) (√c.spend) b ‖best c‖ (c.amplitude (best c)) a.w a.f a.y E := by
  have cost := sq_sqrt ((sq_nonneg b).trans a.budget)
  refine ⟨a.velocity, norm_nonneg _, a.perp, a.budget.trans_eq cost.symm, ?_,
    a.total, ?_, a.source, a.sensor, balance a time maximal⟩
  · rw [best, norm_smul, Real.norm_eq_abs, abs_of_pos (by norm_num)]
    linarith only [pass]
  · rwa [cost, ← Response.energy, best_price]

/-- Uniform bound on every finite excess moment at a one-sided maximum. -/
theorem Rates.excess {q R B A Y W f y : ℝ} (h : Rates q R B A Y W f y E)
    (hi : q ≤ 0.522937) : E ≤ limit (R^2) := by
  have cap : A ≤ 1.362 := by linarith only [h.passive, hi]
  have ht : 6 + q * A ≤ 6.713 := by
    linarith only [mul_le_mul hi cap h.norm (by norm_num)]
  have pos : 0 ≤ q := by linarith only [h.passive, h.norm]
  have grad : 2 * √2 * q ≤ 1.48 := by
    have root : √2 ≤ 1.415 := by
      rw [sqrt_le_iff]
      norm_num
    linarith only [mul_le_mul root hi pos (by norm_num)]
  have g := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right grad h.speed) h.residual
  apply envelope (A := A) (B := B) (R := R) (Y := Y) (W := W)
  · linarith only [h.balance, h.source, h.sensor, g]
  · exact h.spend
  · exact pow_le_pow_left₀ h.norm cap 2
  · exact h.total.trans (pow_le_pow_left₀ (by have := h.norm; positivity) ht 2)
  · linarith only [h.score]

/-- No refinement of the algebra in Rates alone can get the excess
below 141.5. The tuple is feasible for that relaxation only. It does
not assert that the extremal work and transport can occur together on
a trajectory, or that the extra diagonal transfer tests hold. -/
theorem floor (time : T ∈ Icc 0.64829497290 0.64829497291) :
    Rates (exp (-T)) 4.12 4.12 1.3618 5.29525 4.1246 67.327392 (-35.72) 141.5 := by
  have q : 0.522936 ≤ exp (-T) := by
    have h := (abs_le.mp (exp_bound (x := -0.64829497291) (n := 10)
      (by norm_num) (by decide))).1
    norm_num [Finset.sum_range_succ, Nat.factorial] at h
    exact le_trans (by linarith only [h]) (exp_le_exp.mpr (neg_le_neg time.2))
  have root : 1.4142 ≤ √2 := le_sqrt_of_sq_le (by norm_num)
  constructor <;> norm_num
  · linarith only [q]
  · have m : 6 + 0.522936 * 1.3618 ≤ 6 + exp (-T) * 1.3618 := by linarith only [q]
    linarith only [pow_le_pow_left₀ (by norm_num) m 2]
  · linarith only [mul_le_mul root q (by norm_num) (sqrt_nonneg _)]

/-- Modal energies of the velocity and its optimal scalar launch.
Both signs may be listed, with the corresponding half weights.
Natural subtraction assigns zero excess to the velocity mean. -/
structure Spectrum (ι : Type*) where
  freqSq : ι → ℕ
  mass : ι → ℝ
  nonneg : ∀ i, 0 ≤ mass i
  finite : Summable mass

variable {ι : Type*}

namespace Spectrum

variable (x : Spectrum ι)

def moment (i : ι) := ((x.freqSq i - 1 : ℕ) : ℝ) * x.mass i

def Restricted (spend : ℝ) : Prop := Summable x.moment ∧ ∑' i, x.moment i ≤ limit spend

def tail (N : ℕ) := ∑' i, if N ^ 2 < x.freqSq i then x.mass i else 0

def inside (N : ℕ) := ∑' i, if N ^ 2 < x.freqSq i then 0 else x.moment i

theorem moment_nonneg (i : ι) : 0 ≤ x.moment i :=
  mul_nonneg (Nat.cast_nonneg _) (x.nonneg i)

/-- The resolved excess is deducted before spending on the unresolved
part. This bound uses the actual infinite sums at launch. -/
theorem cut {spend : ℝ} (h : x.Restricted spend) (N : ℕ) :
    (N : ℝ) ^ 2 * x.tail N + x.inside N ≤ limit spend := by
  let u := fun i => if N ^ 2 < x.freqSq i then x.mass i else 0
  let v := fun i => if N ^ 2 < x.freqSq i then 0 else x.moment i
  have hu : Summable u := x.finite.of_nonneg_of_le
    (fun i => by dsimp [u]; split <;> simp [x.nonneg])
    (fun i => by dsimp [u]; split <;> simp [x.nonneg])
  have hv : Summable v := h.1.of_nonneg_of_le
    (fun i => by dsimp [v]; split <;> simp [x.moment_nonneg])
    (fun i => by dsimp [v]; split <;> simp [x.moment_nonneg])
  change (N : ℝ) ^ 2 * (∑' i, u i) + (∑' i, v i) ≤ limit spend
  rw [← tsum_mul_left, ← (hu.mul_left _).tsum_add hv]
  refine (Summable.tsum_le_tsum ?_ ((hu.mul_left _).add hv) h.1).trans h.2
  intro i
  by_cases hi : N ^ 2 < x.freqSq i
  · simp only [u, v, if_pos hi, add_zero, moment]
    apply mul_le_mul_of_nonneg_right _ (x.nonneg i)
    exact_mod_cast (show N ^ 2 ≤ x.freqSq i - 1 by omega)
  · simp [u, v, hi]

theorem cutoff {spend : ℝ} (h : x.Restricted spend) : √(x.tail 120) ≤ 0.0994 := by
  have pos : 0 ≤ x.inside 120 := tsum_nonneg fun i => by
    split <;> simp [x.moment_nonneg]
  rw [sqrt_le_iff]
  have limit := (x.cut h 120).trans (min_le_left _ _)
  norm_num at limit
  exact ⟨by norm_num, by linarith only [limit, pos]⟩

end Spectrum

/-- Responses along one trajectory, recentered by horizontal translation.
The scalar is optimized afresh at each s. Its transport for the short
comparison need not stay optimal. Four is a search interval for the
launch shift only. The physical horizon for each response remains T. -/
structure Orbit (r : ℝ → Response H) (x : ℝ → Spectrum ι) (T : ℝ) : Prop where
  continuous : ContinuousOn (fun s => price (r s)) (Icc 0 4)
  bounds : ∀ s ∈ Icc 0 4, (r s).Bounds T
  decay : (r 4).roll ≤ exp (-4) * √(r 0).spend
  shifts : ∀ s ∈ Ico 0 4, ∀ S : Finset ι, ∃ b, Nonempty
    (Step (r s) (fun h => r (s+h)) T b (∑ i ∈ S, (x s).moment i) (4-s))

private theorem decay_cap (time : T ∈ Icc 0.64829497290 0.64829497291) :
    exp (-T) ≤ 0.522937 := by
  have h := (abs_le.mp (exp_bound (x := -0.64829497290) (n := 10)
    (by norm_num) (by decide))).2
  norm_num [Finset.sum_range_succ, Nat.factorial] at h
  exact (exp_le_exp.mpr (neg_le_neg time.1)).trans (by linarith only [h])

omit [InnerProductSpace ℝ H] in
private theorem window (time : T ∈ Icc 0.64829497290 0.64829497291) (bounds : c.Bounds T)
    (h : 1.68 < price c) : 0.330 < c.roll ∧ c.spend < 24.355 := by
  have q := decay_cap time
  have p := pow_le_pow_left₀ (norm_nonneg _) (bounds.passive.trans q) 2
  have gain : 12 * T * exp (-T) ≤ 4.07 := by
    linarith only [mul_le_mul time.2 q (exp_pos _).le (by norm_num)]
  have f := bounds.transport.trans (mul_le_mul_of_nonneg_right gain c.nonneg)
  unfold price value at h
  norm_num only [div_eq_mul_inv] at h
  refine ⟨?_, by linarith only [h, p, bounds.forced]⟩
  by_contra! small
  have step := mul_nonneg (sub_nonneg.mpr small) (show 0 ≤ 4.07 - 0.192 * (0.330 + c.roll)
    by linarith only [small])
  linarith only [step, f, c.budget, p, h]

variable {x : ℝ → Spectrum ι}

/-- A violation can be replaced, without decreasing price, by a violation
with bounded excess enstrophy. The one-dimensional compact maximum
requires no weak continuity on a ball of velocity launches. -/
theorem select (p : Orbit r x T) (time : T ∈ Icc 0.64829497290 0.64829497291)
    (bad : ¬ (r 0).Supports 1.68 0.192) :
    ∃ s ∈ Ico (0 : ℝ) 4, price (r 0) ≤ price (r s) ∧
      0.330 < (r s).roll ∧ (r s).spend < 24.355 ∧
      (x s).Restricted (r s).spend ∧ ¬ (r s).Supports 1.68 0.192 := by
  have fail := lt_of_not_ge (mt price_iff_supports.mp bad)
  have start : (0 : ℝ) ∈ Icc 0 4 := by constructor <;> norm_num
  obtain ⟨s, hs, hmax⟩ := isCompact_Icc.exists_isMaxOn ⟨0, start⟩ p.continuous
  have best0 : price (r 0) ≤ price (r s) := hmax start
  have bads := fail.trans_le best0
  obtain ⟨roll, budget⟩ := window time (p.bounds s hs) bads
  have early : s < 4 := by
    refine hs.2.lt_of_ne ?_
    rintro rfl
    have small : √(r 0).spend ≤ 5 := by
      rw [sqrt_le_iff]
      exact ⟨by norm_num, by linarith only [(window time (p.bounds 0 start) fail).2]⟩
    have heat : 16 ≤ exp 4 := by
      have e := pow_le_pow_left₀ (show (0 : ℝ) ≤ 1+1 by norm_num) (add_one_le_exp 1) 4
      rw [← exp_nat_mul] at e
      norm_num at e
      exact e
    have decay : exp (-4) ≤ 1/16 := by
      rw [exp_neg, ← one_div]
      exact one_div_le_one_div_of_le (by norm_num) heat
    linarith only [roll, p.decay, mul_le_mul decay small (sqrt_nonneg _) (by norm_num)]
  have finite (S : Finset ι) : ∑ i ∈ S, (x s).moment i ≤ limit (r s).spend := by
    obtain ⟨b, ⟨a⟩⟩ := p.shifts s ⟨hs.1, early⟩ S
    have e := Real.sq_sqrt ((sq_nonneg b).trans a.budget)
    rw [← e]
    refine (rates a (sub_pos.mpr early) (p.bounds s hs).passive bads ?_).excess (decay_cap time)
    intro h hh
    exact hmax (show s+h ∈ Icc 0 4 from ⟨by linarith only [hs.1, hh.1],
      by linarith only [hh.2]⟩)
  have Hsum := summable_of_sum_le (f := (x s).moment) (x s).moment_nonneg finite
  exact ⟨s, ⟨hs.1, early⟩, best0, roll, budget, ⟨Hsum, Hsum.tsum_le_of_sum_le finite⟩,
    mt price_iff_supports.mpr (not_le.mpr bads)⟩

/-- A launch cover need only handle a restricted representative, including
the tail in the bound. No dynamical Galerkin projection is made. -/
theorem supports (p : Orbit r x T) (time : T ∈ Icc 0.64829497290 0.64829497291)
    (cover : ∀ s ∈ Ico (0 : ℝ) 4, 0.330 < (r s).roll → (r s).spend < 24.355 →
      (x s).Restricted (r s).spend → √((x s).tail 120) ≤ 0.0994 → (r s).Supports 1.68 0.192) :
    (r 0).Supports 1.68 0.192 := by
  by_contra bad
  obtain ⟨s, hs, _, roll, budget, restricted, fail⟩ := select p time bad
  exact fail (cover s hs roll budget restricted ((x s).cutoff restricted))

end
end Navier.Shear.Nonlinear.Column.AuxiliaryShift

/-- info: 'Navier.Shear.Nonlinear.Column.AuxiliaryShift.best_price' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Shear.Nonlinear.Column.AuxiliaryShift.best_price

/-- info: 'Navier.Shear.Nonlinear.Column.AuxiliaryShift.priced' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Shear.Nonlinear.Column.AuxiliaryShift.priced

/-- info: 'Navier.Shear.Nonlinear.Column.AuxiliaryShift.balance' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Shear.Nonlinear.Column.AuxiliaryShift.balance

/-- info: 'Navier.Shear.Nonlinear.Column.AuxiliaryShift.rates' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Shear.Nonlinear.Column.AuxiliaryShift.rates

/-- info: 'Navier.Shear.Nonlinear.Column.AuxiliaryShift.Rates.excess' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Shear.Nonlinear.Column.AuxiliaryShift.Rates.excess

/-- info: 'Navier.Shear.Nonlinear.Column.AuxiliaryShift.floor' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Shear.Nonlinear.Column.AuxiliaryShift.floor

/-- info: 'Navier.Shear.Nonlinear.Column.AuxiliaryShift.Spectrum.moment_nonneg' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Shear.Nonlinear.Column.AuxiliaryShift.Spectrum.moment_nonneg

/-- info: 'Navier.Shear.Nonlinear.Column.AuxiliaryShift.Spectrum.cut' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Shear.Nonlinear.Column.AuxiliaryShift.Spectrum.cut

/-- info: 'Navier.Shear.Nonlinear.Column.AuxiliaryShift.Spectrum.cutoff' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Shear.Nonlinear.Column.AuxiliaryShift.Spectrum.cutoff

/-- info: 'Navier.Shear.Nonlinear.Column.AuxiliaryShift.select' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Shear.Nonlinear.Column.AuxiliaryShift.select

/-- info: 'Navier.Shear.Nonlinear.Column.AuxiliaryShift.supports' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Shear.Nonlinear.Column.AuxiliaryShift.supports
