import Navier.Analysis.ShearColumnLaunchTail
import Navier.Analysis.ShearColumnLaunchStrain

/-!
# What uniform negative-norm stability buys at the column price

Use the cumulative space-time energy D of the velocity difference.
E is its squared homogeneous negative Sobolev norm of order one.
G accumulates the instability rate, which need not be small.
For the midpoint comparison it is κ/θ times the integrated squared
gradient A. Only continuity is needed at the initial endpoint.
-/

namespace Navier.Shear.Nonlinear.Column.LaunchTail

open Set Real MeasureTheory Strain

set_option autoImplicit false
noncomputable section

variable {T : ℝ} {E D G : ℝ → ℝ}

theorem weighted_path_bound {q : ℝ} (hq : 0 ≤ q) (ht : 0 ≤ T)
    (ce : ContinuousOn E (Icc 0 T)) (cd : ContinuousOn D (Icc 0 T))
    (cg : ContinuousOn G (Icc 0 T)) (start : D 0 = 0 ∧ G 0 = 0)
    (pos : 0 ≤ E T) (inc : ∀ t ∈ Ioo 0 T, 0 ≤ D t)
    (row : ∀ t ∈ Ioo 0 T, ∃ e d g, HasDerivAt E e t ∧ HasDerivAt D d t ∧
      HasDerivAt G g t ∧ 0 ≤ g ∧ e + q*d ≤ g * E t) :
    q * D T ≤ exp (G T) * E 0 := by
  let f := fun t => (E t + q * D t) * exp (-G t)
  have slope (t : ℝ) (h : t ∈ interior (Icc 0 T)) :
      ∃ v, HasDerivAt f v t ∧ v ≤ 0 := by
    rw [interior_Icc] at h
    obtain ⟨e,d,g,he,hd,hg,p,rate⟩ := row t h
    refine ⟨_,(he.add (hd.const_mul q)).mul hg.neg.exp,?_⟩
    simp only [Pi.neg_apply,Pi.add_apply]
    linarith only [mul_le_mul_of_nonneg_right rate (exp_pos (-G t)).le,
      mul_nonneg (mul_nonneg p (mul_nonneg hq (inc t h))) (exp_pos (-G t)).le]
  have mono : AntitoneOn f (Icc 0 T) := by
    apply antitoneOn_of_deriv_nonpos (convex_Icc _ _) ((ce.add (cd.const_mul q)).mul (continuous_exp.comp_continuousOn cg.neg))
    · exact fun t h => (slope t h).choose_spec.1.differentiableAt.differentiableWithinAt
    intro t h
    change deriv f t ≤ 0
    rw [(slope t h).choose_spec.1.deriv]
    exact (slope t h).choose_spec.2
  have endpt := mono (left_mem_Icc.mpr ht) (right_mem_Icc.mpr ht) ht
  simp only [f,start.1,start.2,exp_zero,mul_zero,add_zero,
    exp_neg,← div_eq_mul_inv,div_le_iff₀ (exp_pos _)] at endpt
  linarith only [endpt,pos]

theorem path_bound (ht : 0 ≤ T)
    (ce : ContinuousOn E (Icc 0 T)) (cd : ContinuousOn D (Icc 0 T))
    (cg : ContinuousOn G (Icc 0 T)) (start : D 0 = 0 ∧ G 0 = 0)
    (pos : 0 ≤ E T) (inc : ∀ t ∈ Ioo 0 T, 0 ≤ D t)
    (row : ∀ t ∈ Ioo 0 T, ∃ e d g, HasDerivAt E e t ∧ HasDerivAt D d t ∧
      HasDerivAt G g t ∧ 0 ≤ g ∧ e + d/2 ≤ g * E t) :
    D T ≤ 2 * exp (G T) * E 0 := by
  have h := weighted_path_bound (q := 1/2) (by norm_num) ht ce cd cg start pos inc
    (fun t h => by
      obtain ⟨e,d,g,he,hd,hg,p,rate⟩ := row t h
      exact ⟨e,d,g,he,hd,hg,p,by linarith only [rate]⟩)
  linarith only [h]

variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} {A : ℝ → ℝ} {R θ : ℝ}

/-- The continuum input after the velocity test and two spatial
integrations by parts. A is the accumulated midpoint enstrophy.
No derivative of an initial trace is required. -/
structure TestedPath (μ : Measure Ω) (T : ℝ) (E D A : ℝ → ℝ) : Prop where
  time : 0 ≤ T
  energy : ContinuousOn E (Icc 0 T)
  diss : ContinuousOn D (Icc 0 T)
  rate : ContinuousOn A (Icc 0 T)
  start : D 0 = 0 ∧ A 0 = 0
  initial : 0 ≤ E 0
  final : 0 ≤ E T
  spent : ∀ t ∈ Ioo 0 T, 0 ≤ D t
  test : ∀ t ∈ Ioo 0 T, ∃ (s : Slice μ) (e : ℝ),
    E t = s.energy ∧ HasDerivAt E e t ∧ HasDerivAt D s.diss t ∧
    HasDerivAt A s.rate t ∧ e/2 + s.diss ≤ -s.work

def gainSq (R θ : ℝ) := exp (κ * R^2 / (2*θ)) / (2-θ)

/-- Equal-mean velocity comparison. The budget follows from the
energy laws of the two launches and convexity at their midpoint. -/
theorem negative_norm (path : TestedPath μ T E D A) (budget : A T ≤ R^2 / 2)
    (lo : 0 < θ) (hi : θ < 2) :
    D T ≤ gainSq R θ * E 0 := by
  have gap := sub_pos.mpr hi
  have h := weighted_path_bound gap.le path.time path.energy path.diss
    (path.rate.const_mul (κ/θ)) ⟨path.start.1, by simp [path.start.2]⟩
    path.final path.spent (fun t ht => by
      obtain ⟨s,e,eq,he,hd,ha,test⟩ := path.test t ht
      refine ⟨_,_,_,he,hd,ha.const_mul (κ/θ),
        mul_nonneg (div_nonneg κ_pos.le lo.le) s.rate_nonneg, ?_⟩
      rw [eq]
      exact s.differential lo test)
  have final : κ / θ * A T ≤ κ * R^2 / (2*θ) := by
    refine (mul_le_mul_of_nonneg_left budget (div_nonneg κ_pos.le lo.le)).trans_eq ?_
    ring
  rw [gainSq, div_mul_eq_mul_div, le_div_iff₀ gap, mul_comm (D T)]
  exact h.trans (mul_le_mul_of_nonneg_right (exp_le_exp.mpr final) path.initial)

variable {H : Type*} [NormedAddCommGroup H] {full core : Response H} {K r z : ℝ}

/-- z bounds the entire passive difference path. The source sees
the same path through the initial atom and maintained forcing. -/
theorem uniform (peak : LinearPeak T) (split : full.spend = core.spend + r^2)
    (left : ‖full.passive‖ ≤ exp (-T)) (right : ‖core.passive‖ ≤ exp (-T))
    (pass : ‖full.passive-core.passive‖ ≤ z)
    (force : full.forced - core.forced ≤ 6*(1+T)*z)
    (energy : z^2 ≤ 2*K*r^2) (gain : 0 ≤ K) :
    price full ≤ price core + 331*K := by
  have pos := (norm_nonneg _).trans pass
  have slope : ‖full.passive‖^2 - ‖core.passive‖^2 ≤ 1.046*z := by
    rw [sq_sub_sq]
    have e := (norm_sub_norm_le _ _).trans pass
    have sum : ‖full.passive‖ + ‖core.passive‖ ≤ 1.046 := by
      linarith only [left,right,peak.coordinate.2]
    nlinarith only [mul_le_mul_of_nonneg_left e (add_nonneg
      (norm_nonneg full.passive) (norm_nonneg core.passive)),mul_le_mul_of_nonneg_right sum pos]
  have shift : price full - price core ≤ 11.26*z - 0.192*r^2 := by
    unfold price value
    rw [split]
    norm_num only [div_eq_mul_inv]
    linarith only [slope,force,pos,mul_le_mul_of_nonneg_right peak.time.2.le pos]
  rcases gain.eq_or_lt with zero | plus
  · rw [← zero] at energy ⊢
    nlinarith only [shift,energy,sq_nonneg r]
  apply le_of_mul_le_mul_left _ plus
  linarith only [mul_le_mul_of_nonneg_left shift gain,energy,
    sq_nonneg (0.192*z-11.26*K),sq_nonneg K]

/-- The omitted frequencies have integer squared lengths m i strictly
above N². The mass w i uses the same measure as the negative norm. -/
theorem integer_gap {ι : Type*} {N : ℕ} {w : ι → ℝ} {m : ι → ℕ}
    (mass : Summable w) (pos : ∀ i, 0 ≤ w i) (outside : ∀ i, N^2 < m i) :
    (∑' i, w i / m i) * ((N : ℝ)^2 + 1) ≤ ∑' i, w i := by
  have bound (i : ι) : w i / (m i : ℝ) * ((N : ℝ)^2 + 1) ≤ w i := by
    have gap : (N : ℝ)^2 + 1 ≤ m i := by exact_mod_cast Nat.succ_le_of_lt (outside i)
    have hp : 0 < (m i : ℝ) := lt_of_lt_of_le (by positivity) gap
    rw [div_mul_eq_mul_div, div_le_iff₀ hp]
    exact mul_le_mul_of_nonneg_left gap (pos i)
  rw [← tsum_mul_right]
  have hs := mass.of_nonneg_of_le
    (fun i => mul_nonneg (div_nonneg (pos i) (Nat.cast_nonneg _)) (by positivity)) bound
  exact hs.tsum_le_tsum bound mass

/-- At a maximum of the reverse difference, e and x denote the
remaining L² path norms of velocity error and detector gradient error.
Complete the square before discarding dissipation. -/
theorem reverse_energy {e x d : ℝ} (spent : e^2 ≤ d)
    (test : z^2 + 2*x^2 ≤ 4*e*x) : z^2 ≤ 2*d := by
  linarith only [spent, test, sq_nonneg (x-e)]

/-- Only the launch is projected. Parseval supplies the two sums,
and the reverse test uses the detector maximum principle bound two. -/
theorem priced_projection {ι : Type*} {N : ℕ} {w : ι → ℝ} {m : ι → ℕ}
    (path : TestedPath μ T E D A) (budget : A T ≤ R^2 / 2)
    (lo : 0 < θ) (hi : θ < 2) (mass : Summable w) (pos : ∀ i, 0 ≤ w i)
    (outside : ∀ i, N^2 < m i) (initial : E 0 = ∑' i, w i / m i)
    (tail : r^2 = ∑' i, w i)
    (peak : LinearPeak T) (split : full.spend = core.spend + r^2)
    (left : ‖full.passive‖ ≤ exp (-T)) (right : ‖core.passive‖ ≤ exp (-T))
    (pass : ‖full.passive-core.passive‖ ≤ z)
    (force : full.forced - core.forced ≤ 6*(1+T)*z)
    (reverse : ∃ e x : ℝ, e^2 ≤ D T ∧ z^2 + 2*x^2 ≤ 4*e*x) :
    price full ≤ price core + 331 * gainSq R θ / ((N : ℝ)^2 + 1) := by
  obtain ⟨e,x,spent,test⟩ := reverse
  have gap : E 0 ≤ r^2 / ((N : ℝ)^2 + 1) := by
    rw [initial, tail, le_div_iff₀ (by positivity)]
    exact integer_gap mass pos outside
  have gain : 0 ≤ gainSq R θ := div_nonneg (exp_pos _).le (sub_nonneg.mpr hi.le)
  rw [mul_div_assoc]
  apply uniform peak split left right pass force _ (div_nonneg gain (by positivity))
  calc
    _ ≤ 2 * D T := reverse_energy spent test
    _ ≤ 2 * (gainSq R θ * (r^2 / ((N : ℝ)^2 + 1))) :=
      mul_le_mul_of_nonneg_left ((negative_norm path budget lo hi).trans
        (mul_le_mul_of_nonneg_left gap gain)) zero_le_two
    _ = _ := by ring

/-- Shrink a finite set of nonconstant modes by 1 − t|k|².
A and B are the two finite moments ∑ |k|² m and ∑ |k|⁴ m.
Only inward comparisons are needed, even at a ball maximizer. -/
theorem enstrophy {A B C ε : ℝ} (a : 0 ≤ A) (b : 0 ≤ B) (radius : 0 < ε)
    (step : ∀ t ∈ Ioo 0 ε, ∃ trial : Response H,
      trial.spend = full.spend - 2*t*A + t^2*B ∧
      price trial ≤ price full ∧ value full - value trial ≤ C*t*√A) :
    0.384*√A ≤ C ∨ A = 0 := by
  rcases a.eq_or_lt with zero|pos
  · exact .inr zero.symm
  left
  by_contra! bad
  have gap : 0 < 0.384*A - C*√A := by
    have m := mul_lt_mul_of_pos_right bad (sqrt_pos.mpr pos)
    rw [mul_assoc, ← sq, sq_sqrt a] at m
    exact sub_pos.mpr m
  obtain ⟨t,ht,u⟩ := exists_between (lt_min radius
    (div_pos gap (show 0 < B+1 by positivity)))
  obtain ⟨trial,spend,best,change⟩ := step t ⟨ht,u.trans_le (min_le_left _ _)⟩
  have small := (lt_div_iff₀ (show 0 < B+1 by positivity)).mp (u.trans_le (min_le_right _ _))
  rw [price,price,spend] at best
  linarith only [best,change,mul_lt_mul_of_pos_left small ht,
    mul_nonneg (sq_nonneg t) b,sq_nonneg t]

end
end Navier.Shear.Nonlinear.Column.LaunchTail

/-- info: 'Navier.Shear.Nonlinear.Column.LaunchTail.path_bound' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Shear.Nonlinear.Column.LaunchTail.path_bound

/-- info: 'Navier.Shear.Nonlinear.Column.LaunchTail.uniform' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Shear.Nonlinear.Column.LaunchTail.uniform

/-- info: 'Navier.Shear.Nonlinear.Column.LaunchTail.enstrophy' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Shear.Nonlinear.Column.LaunchTail.enstrophy

/-- info: 'Navier.Shear.Nonlinear.Column.LaunchTail.weighted_path_bound' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Shear.Nonlinear.Column.LaunchTail.weighted_path_bound

/-- info: 'Navier.Shear.Nonlinear.Column.LaunchTail.negative_norm' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Shear.Nonlinear.Column.LaunchTail.negative_norm

/-- info: 'Navier.Shear.Nonlinear.Column.LaunchTail.priced_projection' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Shear.Nonlinear.Column.LaunchTail.priced_projection

/-- info: 'Navier.Shear.Nonlinear.Column.LaunchTail.integer_gap' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Shear.Nonlinear.Column.LaunchTail.integer_gap

/-- info: 'Navier.Shear.Nonlinear.Column.LaunchTail.reverse_energy' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Shear.Nonlinear.Column.LaunchTail.reverse_energy
