import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

/-!
# The all-time scalar comparison shear chain

The input bounds concern the true gain, including spatial and temporal errors.
The default slope margin rounds down both endpoint magnitudes in the N20 receipt.
The sign tests alone correspond to margin zero.
-/

namespace Navier.Shear.Chain

open Set Filter

set_option autoImplicit false
noncomputable section

/-- Continuum predicates on the peak neighborhood, two probes, and the rest of time. -/
structure PeakEnclosures (G : ℝ → ℝ) (margin : ℝ := 3.3e-10) : Prop where
  smooth : ∀ t ∈ Icc (0.12 : ℝ) 0.14, DifferentiableAt ℝ G t
  smooth' : ∀ t ∈ Icc (0.12 : ℝ) 0.14, DifferentiableAt ℝ (deriv G) t
  curvature : ∀ t ∈ Icc (0.12 : ℝ) 0.14, deriv (deriv G) t ∈ Ioo (-110) (-60)
  left : margin < deriv G 0.130126079510
  right : deriv G 0.130126079520 < -margin
  midpoint : G 0.130126079515 ∈ Icc 1.15333859137187 1.15333859137355
  outside : ∀ t ∈ Icc (0 : ℝ) 4, t ∉ Icc (0.12 : ℝ) 0.14 → G t < 1.152
  late : ∀ t ≥ (4 : ℝ), G t < 0.941

/-- The local curvature bounds give both sides of the quadratic loss.
The uniform separation extends to the endpoints of the printed bracket. -/
structure PeakResult (G : ℝ → ℝ) (p : ℝ) : Prop where
  time : p ∈ Ioo (0.130126079510 : ℝ) 0.130126079520
  gain : G p ∈ Ioo 1.1533385913717 1.1533385913737
  stationary : deriv G p = 0
  onlyStationary : ∀ t ∈ Icc (0.12 : ℝ) 0.14, deriv G t = 0 → t = p
  maximum : IsMaxOn G (Ici 0) p
  strict : ∀ t ≥ (0 : ℝ), t ≠ p → G t < G p
  loss : ∀ t ∈ Icc (0.12 : ℝ) 0.14,
    G p - G t ∈ Icc (30 * (t - p) ^ 2) (55 * (t - p) ^ 2)
  outside : ∀ t ≥ (0 : ℝ), t ∉ Icc (0.12 : ℝ) 0.14 → 0.0013 < G p - G t
  separation : ∀ t ≥ (0 : ℝ), t ∉ Ioo (0.130126079510 : ℝ) 0.130126079520 →
    2.7e-22 < G p - G t

variable {G : ℝ → ℝ} {p t : ℝ}

/-- Taylor's second-order remainder at a stationary point via Rolle's theorem.
Scaling by the squared displacement avoids dividing by a small number. -/
private theorem stationary_remainder {l r : ℝ}
    (smooth : ∀ z ∈ Icc l r, DifferentiableAt ℝ G z)
    (smooth' : ∀ z ∈ Icc l r, DifferentiableAt ℝ (deriv G) z)
    (hp : p ∈ Icc l r) (ht : t ∈ Icc l r) (stat : deriv G p = 0) :
    ∃ z ∈ Icc l r, deriv (deriv G) z * (t - p) ^ 2 + 2 * (G p - G t) = 0 := by
  let F (z : ℝ) := (G z + deriv G z * (t - z)) * (t - p) ^ 2 - (G p - G t) * (t - z) ^ 2
  have eq : F p = F t := by simp only [F, stat]; ring
  have dF (z : ℝ) (hz : z ∈ Icc l r) : HasDerivAt F
      ((t - z) * (deriv (deriv G) z * (t - p) ^ 2 + 2 * (G p - G t))) z := by
    have d := (hasDerivAt_id' z).const_sub t
    convert! (((smooth z hz).hasDerivAt.add ((smooth' z hz).hasDerivAt.mul d)).mul_const
      ((t - p) ^ 2)).sub ((d.pow 2).const_mul (G p - G t)) using 1
    ring
  have cont : ContinuousOn F (Icc l r) := fun z hz => (dF z hz).continuousAt.continuousWithinAt
  rcases lt_trichotomy p t with lt | rfl | gt
  · have sub := Icc_subset_Icc hp.1 ht.2
    obtain ⟨z, hz, h⟩ := exists_hasDerivAt_eq_zero lt (cont.mono sub) eq
      (fun z hz => dF z (sub (Ioo_subset_Icc_self hz)))
    exact ⟨z, sub (Ioo_subset_Icc_self hz), (mul_eq_zero.mp h).resolve_left
      (sub_ne_zero.mpr hz.2.ne')⟩
  · exact ⟨p, hp, by simp⟩
  · have sub := Icc_subset_Icc ht.1 hp.2
    obtain ⟨z, hz, h⟩ := exists_hasDerivAt_eq_zero gt (cont.mono sub) eq.symm
      (fun z hz => dF z (sub (Ioo_subset_Icc_self hz)))
    exact ⟨z, sub (Ioo_subset_Icc_self hz), (mul_eq_zero.mp h).resolve_left
      (sub_ne_zero.mpr hz.1.ne)⟩

namespace PeakEnclosures

variable (h : PeakEnclosures G)

include h

private theorem drop {x y : ℝ} (hx : x ∈ Icc (0.12 : ℝ) 0.14)
    (hy : y ∈ Icc (0.12 : ℝ) 0.14) (lt : x < y) :
    deriv G x - deriv G y ∈ Ioo 0 (110 * (y - x)) := by
  have sub := Icc_subset_Icc hx.1 hy.2
  obtain ⟨z, hz, eq⟩ := exists_deriv_eq_slope (deriv G) lt
    (fun t ht => (h.smooth' t (sub ht)).continuousAt.continuousWithinAt)
    (fun t ht => (h.smooth' t (sub (Ioo_subset_Icc_self ht))).differentiableWithinAt)
  obtain ⟨lo, hi⟩ := h.curvature z (sub (Ioo_subset_Icc_self hz))
  have pos := sub_pos.mpr lt
  rw [eq_div_iff pos.ne'] at eq
  exact ⟨by linarith only [pos, eq, mul_lt_mul_of_pos_right hi pos],
    by linarith only [eq, mul_lt_mul_of_pos_right lo pos]⟩

private theorem root :
    ∃ p ∈ Ioo (0.130126079510 : ℝ) 0.130126079520, deriv G p = 0 := by
  have sub : Icc (0.130126079510 : ℝ) 0.130126079520 ⊆ Icc 0.12 0.14 :=
    Icc_subset_Icc (by norm_num) (by norm_num)
  have cont : ContinuousOn (deriv G) (Icc 0.130126079510 0.130126079520) :=
    fun z hz => (h.smooth' z (sub hz)).continuousAt.continuousWithinAt
  exact intermediate_value_Ioo' (by norm_num) cont
    ⟨h.right.trans (by norm_num), lt_trans (by norm_num) h.left⟩

private theorem quadratic (hp : p ∈ Icc (0.12 : ℝ) 0.14) (stat : deriv G p = 0)
    (t : ℝ) (ht : t ∈ Icc (0.12 : ℝ) 0.14) :
    G p - G t ∈ Icc (30 * (t - p) ^ 2) (55 * (t - p) ^ 2) := by
  obtain ⟨z, hz, eq⟩ := stationary_remainder h.smooth h.smooth' hp ht stat
  obtain ⟨lo, hi⟩ := h.curvature z hz
  exact ⟨by linarith only [eq, mul_le_mul_of_nonneg_right hi.le (sq_nonneg (t - p))],
    by linarith only [eq, mul_le_mul_of_nonneg_right lo.le (sq_nonneg (t - p))]⟩

end PeakEnclosures

/-- at amplitude 24. Endpoint slopes locate the critical point and force
it more than `3e-12` time units inside both endpoints.
The upper quadratic loss transfers the midpoint enclosure to the peak. -/
theorem shear_sensor_peak (h : PeakEnclosures G) : ∃ p, PeakResult G p := by
  obtain ⟨p, time, stat⟩ := h.root
  have hp : p ∈ Icc (0.12 : ℝ) 0.14 :=
    ⟨le_trans (by norm_num) time.1.le, time.2.le.trans (by norm_num)⟩
  have loss := h.quadratic hp stat
  have gain : G p ∈ Ioo 1.1533385913717 1.1533385913737 := by
    obtain ⟨lo, hi⟩ := loss 0.130126079515 (by norm_num)
    have sq := mul_nonneg (sub_nonneg.mpr time.1.le) (sub_nonneg.mpr time.2.le)
    exact ⟨by linarith only [lo, sq_nonneg ((0.130126079515 : ℝ) - p), h.midpoint.1],
      by linarith only [hi, sq, h.midpoint.2]⟩
  have outside (t : ℝ) (ht : 0 ≤ t) (far : t ∉ Icc (0.12 : ℝ) 0.14) :
      0.0013 < G p - G t := by
    rcases le_total t 4 with early | late
    · linarith only [gain.1, h.outside t ⟨ht, early⟩ far]
    · linarith only [gain.1, h.late t late]
  have strict (t : ℝ) (ht : 0 ≤ t) (ne : t ≠ p) : G t < G p := by
    by_cases near : t ∈ Icc (0.12 : ℝ) 0.14
    · linarith only [(loss t near).1, sq_pos_of_ne_zero (sub_ne_zero.mpr ne)]
    · linarith only [outside t ht near]
  refine ⟨p, time, gain, stat, ?_, ?_, strict, loss, outside, ?_⟩
  · intro t ht zero
    rcases lt_trichotomy t p with lt | eq | gt
    · linarith only [(h.drop ht hp lt).1, stat, zero]
    · exact eq
    · linarith only [(h.drop hp ht gt).1, stat, zero]
  · intro t ht
    exact (eq_or_ne t p).elim (fun eq => (congrArg G eq).le) (fun ne => (strict t ht ne).le)
  · intro t ht out
    by_cases near : t ∈ Icc (0.12 : ℝ) 0.14
    · have dist : 3e-12 < |t - p| := by
        apply lt_abs.mpr
        by_cases left : 0.130126079510 < t
        · have right := le_of_not_gt fun right => out ⟨left, right⟩
          left
          linarith only [right, h.right, stat, (h.drop hp (by norm_num) time.2).2]
        · right
          linarith only [le_of_not_gt left, h.left, stat, (h.drop (by norm_num) hp time.1).2]
      have sq := pow_lt_pow_left₀ dist (by norm_num) (show (2 : ℕ) ≠ 0 by decide)
      rw [sq_abs] at sq
      linarith only [sq, (loss t near).1]
    · linarith only [outside t ht near]

/-- The maximization and its uniqueness range over the entire nonnegative half-line. -/
theorem shear_sensor_unique (h : PeakEnclosures G) : ∃! p, 0 ≤ p ∧ IsMaxOn G (Ici 0) p := by
  obtain ⟨p, hp⟩ := shear_sensor_peak h
  have nonneg : 0 ≤ p := le_trans (by norm_num) hp.time.1.le
  refine ⟨p, ⟨nonneg, hp.maximum⟩, fun t ht => ?_⟩
  exact by_contra fun ne => (hp.strict t ht.1 ne).not_ge (ht.2 nonneg)

/-- Even a continuous nonnegative scalar gain with the prescribed initial
value and slope can pass every enclosure with margin zero while losing less
than the claimed gap strictly outside the closed bracket. -/
theorem shear_sensor_signs_insufficient :
    ∃ G : ℝ → ℝ, Continuous G ∧ (∀ t, 0 ≤ G t) ∧ G 0 = 1 ∧ deriv G 0 = -6 ∧
      PeakEnclosures G 0 ∧ ∃ p ≥ (0 : ℝ), IsMaxOn G (Ici 0) p ∧
        ∃ t ≥ (0 : ℝ), t ∉ Icc (0.130126079510 : ℝ) 0.130126079520 ∧
          G p - G t < 2.7e-22 := by
  let p : ℝ := 0.130126079511
  let Q (t : ℝ) := 1.1533385913727 - 40 * (t - p) ^ 2
  let B (t : ℝ) := 1 - 6 * t
  let G (t : ℝ) := max (max 0 (B t)) (Q t)
  have dQ (t : ℝ) : HasDerivAt Q (-80 * (t - p)) t := by
    convert! ((((hasDerivAt_id' t).sub_const p).pow 2).const_mul 40).const_sub
      (1.1533385913727 : ℝ) using 1
    ring
  have dB (t : ℝ) : HasDerivAt B (-6) t := by
    simpa only [B, mul_one] using! (((hasDerivAt_id' t).const_mul 6).const_sub (1 : ℝ))
  have cB := continuous_iff_continuousAt.mpr (fun t => (dB t).continuousAt)
  have cQ := continuous_iff_continuousAt.mpr (fun t => (dQ t).continuousAt)
  have near (t : ℝ) (ht : t ∈ Icc (0.12 : ℝ) 0.14) :
      G =ᶠ[nhds t] Q := by
    have pos : max 0 (B t) < Q t := by
      have sq : (t - p) ^ 2 ≤ (0.011 : ℝ) ^ 2 := by
        unfold p
        exact sq_le_sq' (by linarith only [ht.1]) (by linarith only [ht.2])
      unfold B Q
      exact max_lt (by linarith only [sq]) (by linarith only [sq, ht.1])
    filter_upwards [((continuous_const.max cB).continuousAt.eventually_lt
      cQ.continuousAt pos)] with z hz using max_eq_right hz.le
  have dd (t : ℝ) (ht : t ∈ Icc (0.12 : ℝ) 0.14) :
      HasDerivAt (deriv G) (-80) t := by
    have hd : HasDerivAt (deriv Q) (-80) t := by
      rw [show deriv Q = fun z => -80 * (z - p) from funext fun z => (dQ z).deriv]
      simpa only [mul_one] using! (((hasDerivAt_id' t).sub_const p).const_mul (-80))
    exact hd.congr_of_eventuallyEq (near t ht).deriv
  refine ⟨G, (continuous_const.max cB).max cQ,
    fun t => le_trans (le_max_left _ _) (le_max_left _ _), by norm_num [G, B, Q, p], ?_, ?_,
    p, by norm_num [p], ?_, 0.130126079509, by norm_num, by norm_num, ?_⟩
  · apply HasDerivAt.deriv
    apply (dB 0).congr_of_eventuallyEq
    filter_upwards [cB.continuousAt.eventually_const_lt (show 0 < B 0 by norm_num [B]),
      cQ.continuousAt.eventually_lt cB.continuousAt (show Q 0 < B 0 by norm_num [Q, B, p])]
      with z hz hq
    simp only [G, max_eq_right hz.le, max_eq_left hq.le]
  · refine ⟨fun t ht => ((dQ t).congr_of_eventuallyEq (near t ht)).differentiableAt,
      fun t ht => (dd t ht).differentiableAt, ?_, ?_, ?_, by norm_num [G, Q, B, p], ?_, ?_⟩
    · intro t ht
      rw [(dd t ht).deriv]
      norm_num
    · rw [(near _ (by norm_num)).deriv_eq, (dQ _).deriv]
      norm_num [p]
    · rw [(near _ (by norm_num)).deriv_eq, (dQ _).deriv]
      norm_num [p]
    · intro t ht out
      have sq : (0.009 : ℝ) ^ 2 ≤ (t - p) ^ 2 := by
        by_contra! small
        obtain ⟨lo, hi⟩ := abs_lt_of_sq_lt_sq' small (by norm_num)
        unfold p at lo hi
        exact out ⟨by linarith only [lo], by linarith only [hi]⟩
      exact max_lt (max_lt (by norm_num) (by unfold B; linarith only [ht.1]))
        (by unfold Q; linarith only [sq])
    · intro t ht
      exact max_lt (max_lt (by norm_num) (by unfold B; linarith only [ht]))
        (by unfold Q p; linarith only [ht, sq_nonneg (t - 4)])
  · intro t ht
    change 0 ≤ t at ht
    refine le_trans (b := (1.1533385913727 : ℝ)) ?_ (by norm_num [G, B, Q, p])
    exact max_le (max_le (by norm_num) (by unfold B; linarith only [ht]))
      (sub_le_self _ (mul_nonneg (by norm_num) (sq_nonneg (t - p))))
  · norm_num [G, B, Q, p]

end
end Navier.Shear.Chain

/-- info: 'Navier.Shear.Chain.shear_sensor_peak' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Shear.Chain.shear_sensor_peak

/-- info: 'Navier.Shear.Chain.shear_sensor_unique' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Shear.Chain.shear_sensor_unique

/-- info: 'Navier.Shear.Chain.shear_sensor_signs_insufficient' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Shear.Chain.shear_sensor_signs_insufficient
