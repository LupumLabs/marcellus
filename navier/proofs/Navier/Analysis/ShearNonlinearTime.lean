import Navier.Analysis.ShearResponse

/-!
# Optimizing the weakly nonlinear shear law in time

The linear envelope and its physical-time gap follow from the sharp response
at amplitude 12. For, Theorem 6, the remaining inputs here are scalar
bounds on a fixed-time value function `J` and its quartic coefficient `K`.
The bounds must hold on the whole interval at the same radius. The transfer
to the supremum uses neither continuity of `J` nor an attaining time.
-/

namespace Navier.Shear.Nonlinear

open Real Set

set_option autoImplicit false
noncomputable section

/-- Sharp linear energy in physical time for the amplitude-12 shear. -/
def G (t : ℝ) : ℝ := gainSq (exp (-t))

structure LinearPeak (T : ℝ) : Prop where
  time : T ∈ Ioo 0.64829497290 0.64829497291
  coordinate : exp (-T) ∈ Ioo 0.52293663821004 0.52293663821005
  height : G T ∈ Ioo 2.359260612923 2.359260612924
  gap : ∀ t ∈ Icc (0 : ℝ) 1, G t + 2 * exp (-2) * |t - T| ^ 2 ≤ G T

variable {T t ε L D η : ℝ} {J K : ℝ → ℝ}

theorem LinearPeak.mem (p : LinearPeak T) : T ∈ Icc (0 : ℝ) 1 :=
  ⟨by linarith [p.time.1], by linarith [p.time.2]⟩

theorem LinearPeak.max (p : LinearPeak T) (ht : t ∈ Icc (0 : ℝ) 1) : G t ≤ G T :=
  (le_add_of_nonneg_right (by positivity)).trans (p.gap t ht)

private theorem decay {s : ℝ} (hst : s ≤ t) (ht : t ≤ 1) :
    exp (-1) * (t - s) ≤ exp (-s) - exp (-t) := by
  have tangent := mul_le_mul_of_nonneg_left (add_one_le_exp (t - s)) (exp_pos (-t)).le
  rw [← exp_add, show -t + (t - s) = -s by ring] at tangent
  refine (mul_le_mul_of_nonneg_right (exp_le_exp.mpr (neg_le_neg ht))
    (sub_nonneg.mpr hst)).trans ?_
  linarith only [tangent]

private theorem decay_sq (ht : t ≤ 1) (hT : T ≤ 1) :
    exp (-2) * |t - T| ^ 2 ≤ (exp (-t) - exp (-T)) ^ 2 := by
  have h : exp (-1) * |t - T| ≤ |exp (-t) - exp (-T)| := by
    rcases le_total t T with le | le
    · rw [abs_sub_comm t, abs_of_nonneg (sub_nonneg.mpr le)]
      exact (decay le hT).trans (le_abs_self _)
    · rw [abs_of_nonneg (sub_nonneg.mpr le), abs_sub_comm (exp (-t))]
      exact (decay le ht).trans (le_abs_self _)
  rw [show exp (-2) = exp (-1) ^ 2 by rw [sq, ← exp_add]; norm_num, ← mul_pow,
    ← sq_abs (exp (-t) - exp (-T))]
  exact pow_le_pow_left₀ (by positivity) h 2

theorem quarter_lt_gap : (1 : ℝ) / 4 < 2 * exp (-2) := by
  have h := (abs_le.mp (exp_bound (x := -1) (n := 6) (by norm_num) (by decide))).1
  norm_num [Finset.sum_range_succ, Nat.factorial] at h
  rw [show exp (-2) = exp (-1) ^ 2 by rw [sq, ← exp_add]; norm_num]
  nlinarith only [h]

private theorem sharp_G (ht : 0 ≤ t) :
    IsGreatest {y | ∃ q, Admissible 12 q t ∧ observed q t = y} (G t) := by
  rw [show G t = Design.gain 12 (exp (-t)) by unfold G gainSq Design.gain; ring]
  exact sharp 12 ht

/-- Compare the benchmark trajectory with a sharp linear witness at each time. -/
theorem linear_peak : ∃ T, LinearPeak T := by
  obtain ⟨T, hT, hx, q, hq, height, loss⟩ := benchmark
  have gap (t : ℝ) (ht : 0 ≤ t) : G t + 2 * (exp (-t) - exp (-T)) ^ 2 ≤ observed q T := by
    obtain ⟨f, hf, eq⟩ := (sharp_G ht).1
    rw [← eq]
    exact loss t f hf
  have eq : observed q T = G T := by
    refine le_antisymm ((sharp_G hq.nonneg).2 ⟨q, hq, rfl⟩) ?_
    simpa using gap T hq.nonneg
  refine ⟨T, hT, hx, eq ▸ height, fun t ht => ?_⟩
  rw [← eq]
  linarith only [gap t ht.1, decay_sq ht.2 (show T ≤ 1 by linarith [hT.2])]

section Transfer

variable (p : LinearPeak T)
  (upper : ∀ t ∈ Icc (0 : ℝ) 1, K t - K T ≤ L * |t - T|)
  (err : ∀ t ∈ Icc (0 : ℝ) 1, |J t - ε^2 * G t - ε^4 * K t| ≤ D * ε^6)

include p upper err

private theorem LinearPeak.deficit (ht : t ∈ Icc (0 : ℝ) 1) :
    J t - ε^2 * G T - ε^4 * K T ≤
      D * ε^6 + ε^4 * L * |t - T| - ε^2 * (2 * exp (-2)) * |t - T|^2 := by
  linarith only [(abs_le.mp (err t ht)).2,
    mul_le_mul_of_nonneg_left (p.gap t ht) (sq_nonneg ε),
    mul_le_mul_of_nonneg_left (upper t ht) (show 0 ≤ ε^4 by positivity)]

/-- A one-sided bound on the quartic correction relative to the linear peak
suffices. Only the upper endpoint pays for changing the observation time. -/
theorem LinearPeak.sup_bounds_of_upper :
    sSup (J '' Icc (0 : ℝ) 1) - ε^2 * G T - ε^4 * K T ∈
      Icc (-(D * ε^6)) ((L^2 + D) * ε^6) := by
  have ub : ε^2 * G T + ε^4 * K T + (L^2 + D) * ε^6 ∈ upperBounds (J '' Icc (0 : ℝ) 1) := by
    rintro _ ⟨t, ht, rfl⟩
    have loss := mul_le_mul_of_nonneg_right quarter_lt_gap.le
      (show 0 ≤ ε^2 * |t - T|^2 by positivity)
    linarith only [p.deficit upper err ht, loss, sq_nonneg (ε * |t - T| / 2 - ε^3 * L)]
  have witness : J T ∈ J '' Icc (0 : ℝ) 1 := mem_image_of_mem _ p.mem
  constructor
  · linarith only [le_csSup ⟨_, ub⟩ witness, (abs_le.mp (err T p.mem)).1]
  · linarith only [csSup_le ⟨_, witness⟩ ub]

/-- The scalar quadratic constraint for a time within `η` of the supremum. -/
theorem LinearPeak.near_winner (hε : 0 < ε) (ht : t ∈ Icc (0 : ℝ) 1)
    (near : sSup (J '' Icc (0 : ℝ) 1) ≤ J t + η) :
    2 * exp (-2) * |t - T|^2 ≤ ε^2 * L * |t - T| + 2 * D * ε^4 + η / ε^2 := by
  apply le_of_mul_le_mul_left _ (show 0 < ε^2 by positivity)
  linarith only [(p.sup_bounds_of_upper upper err).1, near, p.deficit upper err ht,
    mul_div_cancel₀ η (show ε^2 ≠ 0 by positivity)]

/-- Solving the quadratic gives the displacement even without an exact winner. -/
theorem LinearPeak.near_winner_radius (hε : 0 < ε) (ht : t ∈ Icc (0 : ℝ) 1)
    (near : sSup (J '' Icc (0 : ℝ) 1) ≤ J t + η) :
    let κ := 2 * exp (-2)
    |t - T| ≤ (ε^2 * L + √(ε^4 * L^2 + 4 * κ * (2 * D * ε^4 + η / ε^2))) / (2 * κ) := by
  intro κ
  have pos : 0 < κ := by unfold κ; positivity
  have q : κ * |t - T|^2 ≤ ε^2 * L * |t - T| + 2 * D * ε^4 + η / ε^2 :=
    p.near_winner upper err hε ht near
  rw [le_div_iff₀ (by positivity : 0 < 2 * κ), add_comm, ← sub_le_iff_le_add]
  apply le_sqrt_of_sq_le
  linarith only [mul_le_mul_of_nonneg_left q pos.le]

end Transfer

/-- The uniform Lipschitz version of the sixth-order enclosure. -/
theorem LinearPeak.sup_bound (p : LinearPeak T)
    (lip : ∀ s ∈ Icc (0 : ℝ) 1, ∀ t ∈ Icc (0 : ℝ) 1, |K s - K t| ≤ L * |s - t|)
    (err : ∀ t ∈ Icc (0 : ℝ) 1, |J t - ε^2 * G t - ε^4 * K t| ≤ D * ε^6) :
    |sSup (J '' Icc (0 : ℝ) 1) - ε^2 * G T - ε^4 * K T| ≤ (L^2 + D) * ε^6 := by
  obtain ⟨lo, hi⟩ := p.sup_bounds_of_upper
    (fun t ht => (le_abs_self _).trans (lip t ht T p.mem)) err
  exact abs_le.mpr ⟨by linarith only [lo, sq_nonneg (L * ε^3)], hi⟩

open Filter Topology in
/-- Value control alone cannot imply a unique winner. Clipping the true
linear profile by at most `ε^6` leaves a continuous, nonnegative value
function with `K = 0` that attains its maximum at distinct times. -/
theorem LinearPeak.nonunique_winners (p : LinearPeak T) (hε : 0 < ε) :
    ∃ J : ℝ → ℝ, Continuous J ∧ (∀ t, 0 ≤ J t) ∧
      (∀ t ∈ Icc (0 : ℝ) 1, |J t - ε^2 * G t| ≤ ε^6) ∧
      ∃ t ∈ Ioo T 1, J t = J T ∧ IsGreatest (J '' Icc (0 : ℝ) 1) (J T) := by
  let c := Max.max 0 (ε^2 * G T - ε^6)
  have pos : 0 < G T := by linarith [p.height.1]
  have hc : c < ε^2 * G T := max_lt (by positivity) (sub_lt_self _ (by positivity))
  have cont : Continuous (fun t => ε^2 * G t) := by unfold G gainSq; fun_prop
  have above : ∀ᶠ t in 𝓝[>] T, c < ε^2 * G t :=
    cont.continuousWithinAt.tendsto.eventually (Ioi_mem_nhds hc)
  have below : ∀ᶠ t in 𝓝[>] T, t < 1 :=
    nhdsWithin_le_nhds (Iio_mem_nhds (show T < 1 by linarith [p.time.2]))
  obtain ⟨t, ht, h₁, h₂⟩ := (above.and (below.and self_mem_nhdsWithin)).exists
  refine ⟨fun s => min (ε^2 * G s) c, cont.min continuous_const, ?_, ?_,
    t, ⟨h₂, h₁⟩, (min_eq_right ht.le).trans (min_eq_right hc.le).symm, ?_⟩
  · intro s
    exact le_min (by unfold G gainSq; positivity) (le_max_left _ _)
  · intro s hs
    refine abs_le.mpr ⟨?_, sub_le_iff_le_add.mpr ?_⟩
    · rw [le_sub_iff_add_le, le_min_iff]
      exact ⟨by linarith only [show 0 ≤ ε^6 by positivity],
        (show -ε^6 + ε^2 * G s ≤ ε^2 * G T - ε^6 by
          linarith only [mul_le_mul_of_nonneg_left (p.max hs) (sq_nonneg ε)]).trans
          (le_max_right _ _)⟩
    · exact (min_le_left _ _).trans (le_add_of_nonneg_left (by positivity))
  · refine ⟨mem_image_of_mem _ p.mem, ?_⟩
    rintro _ ⟨s, _, rfl⟩
    exact (min_le_right _ _).trans (min_eq_right hc.le).symm.le

end
end Navier.Shear.Nonlinear

/-- info: 'Navier.Shear.Nonlinear.LinearPeak.mem' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Shear.Nonlinear.LinearPeak.mem

/-- info: 'Navier.Shear.Nonlinear.LinearPeak.max' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Shear.Nonlinear.LinearPeak.max

/-- info: 'Navier.Shear.Nonlinear.quarter_lt_gap' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Shear.Nonlinear.quarter_lt_gap

/-- info: 'Navier.Shear.Nonlinear.linear_peak' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Shear.Nonlinear.linear_peak

/-- info: 'Navier.Shear.Nonlinear.LinearPeak.sup_bounds_of_upper' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Shear.Nonlinear.LinearPeak.sup_bounds_of_upper

/-- info: 'Navier.Shear.Nonlinear.LinearPeak.near_winner' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Shear.Nonlinear.LinearPeak.near_winner

/-- info: 'Navier.Shear.Nonlinear.LinearPeak.near_winner_radius' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Shear.Nonlinear.LinearPeak.near_winner_radius

/-- info: 'Navier.Shear.Nonlinear.LinearPeak.sup_bound' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Shear.Nonlinear.LinearPeak.sup_bound

/-- info: 'Navier.Shear.Nonlinear.LinearPeak.nonunique_winners' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Shear.Nonlinear.LinearPeak.nonunique_winners
