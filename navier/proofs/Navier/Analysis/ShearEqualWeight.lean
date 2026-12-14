import Navier.Analysis.ShearSwitchCertificate

/-!
#. One family of equal-weight supports determines the switch

Use the same output set at every positive weight. The equal-weight normal has first
fraction u, the weighted one t. Their scores differ by the exact factor
h = w - (w-1)t, where t = h u. No derivative in w is needed.
-/

namespace Navier.Shear.Nonlinear.Crossover

open Real Set Support
open scoped ComplexConjugate

set_option autoImplicit false
noncomputable section

variable {P : Set (ℂ × ℂ)} {V b r w c C ρ h u : ℝ} {A D E F : ℂ}

/-- At zero weight the change of normal is singular at u = 1. -/
theorem Support.peak_zero (P : Set (ℂ × ℂ)) :
    peak P 0 = sSup ((fun y : ℂ × ℂ => ‖y.1‖^2) '' P) := by
  simp only [peak, weighted_eq, energy, zero_mul, add_zero]

namespace Support.Bounds

theorem change_weight (g : Bounds P 1) (hw : 0 ≤ w) : Bounds P w := by
  refine ⟨hw, g.nonempty, (1+w)*peak P 1, ?_⟩
  rintro _ ⟨_, ⟨y, hy, rfl⟩, rfl⟩
  change energy w y ≤ _
  have bound := g.le_peak hy
  unfold energy at *
  linarith only [bound, mul_le_mul_of_nonneg_left bound hw,
    mul_nonneg hw (sq_nonneg ‖y.1‖), sq_nonneg ‖y.2‖]

private theorem scaled (g : Bounds P 1) (hw : 0 < w) (hh : 0 < h)
    (unit : ‖A‖^2 + ‖D‖^2 = 1) (other : ‖E‖^2 + ‖F‖^2 = 1)
    (first : A = ↑(√h)*E) (second : ↑(√w)*D = ↑(√h)*F) :
    squared P w A D = h * squared P 1 E F := by
  have same (y : ℂ × ℂ) : readout w A D y = √h * readout 1 E F y := by
    unfold readout output dot
    dsimp only
    rw [← Complex.re_ofReal_mul]
    congr 1
    have eq := congrArg (fun z : ℂ => conj z) second
    simp only [map_mul, Complex.conj_ofReal] at eq
    rw [first, map_mul, Complex.conj_ofReal, sqrt_one, Complex.ofReal_one]
    linear_combination y.2 * eq
  have gw := g.change_weight hw.le
  have root := sqrt_pos.mpr hh
  have eq : value P w A D = √h * value P 1 E F := by
    apply le_antisymm
    · refine csSup_le (g.nonempty.image _) ?_
      rintro _ ⟨y, hy, rfl⟩
      rw [same]
      exact mul_le_mul_of_nonneg_left (g.le_value other hy) root.le
    rw [← le_div_iff₀' root]
    refine csSup_le (g.nonempty.image _) ?_
    rintro _ ⟨y, hy, rfl⟩
    rw [le_div_iff₀' root, ← same]
    exact gw.le_value unit hy
  rw [squared, squared, eq]
  conv_rhs => rw [← sq_sqrt hh.le, ← mul_pow, mul_max_of_nonneg _ _ root.le, mul_zero]

/-- Pull any weighted normal back to the same equal-weight support family. -/
theorem equal_normal (g : Bounds P 1) (hw : 0 < w)
    (unit : ‖A‖^2 + ‖D‖^2 = 1) :
    ∃ E F : ℂ, ‖E‖^2 + ‖F‖^2 = 1 ∧ ∃ h ∈ Icc (min 1 w) (max 1 w),
      ‖A‖^2 = h * ‖E‖^2 ∧ h * (1 + (w-1)*‖E‖^2) = w ∧
      squared P w A D = h * squared P 1 E F := by
  let y := (A,D)
  have bounds : energy w y ∈ Icc (min 1 w) (max 1 w) := by
    change ‖A‖^2 + w*‖D‖^2 ∈ _
    constructor
    · linarith only [mul_le_mul_of_nonneg_right (min_le_left 1 w) (sq_nonneg ‖A‖),
        mul_le_mul_of_nonneg_right (min_le_right 1 w) (sq_nonneg ‖D‖),
        congrArg (fun s => min 1 w * s) unit]
    · linarith only [mul_le_mul_of_nonneg_right (le_max_left 1 w) (sq_nonneg ‖A‖),
        mul_le_mul_of_nonneg_right (le_max_right 1 w) (sq_nonneg ‖D‖),
        congrArg (fun s => max 1 w * s) unit]
  have pos := (lt_min zero_lt_one hw).trans_le bounds.1
  obtain ⟨other, f, repr, _⟩ := normal_facts hw.le pos
  have first := (eq_div_iff pos.ne').mp f
  refine ⟨_, _, other, _, bounds, (mul_comm _ _ |>.trans first).symm, ?_,
    g.scaled hw pos unit other (congrArg Prod.fst repr) (congrArg Prod.snd repr)⟩
  rw [mul_add, mul_one, mul_left_comm, mul_comm (energy w y), first]
  change ‖A‖^2 + w*‖D‖^2 + (w-1)*‖A‖^2 = w
  linear_combination w * unit

/-- The inverse change of chart for constructing trials at a prescribed t. -/
theorem weighted_normal (g : Bounds P 1) (hw : 0 < w) (hh : 0 < h)
    (other : ‖E‖^2 + ‖F‖^2 = 1) (den : h * (1 + (w-1)*‖E‖^2) = w) :
    ∃ A D : ℂ, ‖A‖^2 + ‖D‖^2 = 1 ∧ ‖A‖^2 = h * ‖E‖^2 ∧
      squared P w A D = h * squared P 1 E F := by
  let A := (↑(√h) : ℂ)*E
  let D := (↑(√h) : ℂ)*F / ↑(√w)
  have first : ‖A‖^2 = h*‖E‖^2 := by
    unfold A
    rw [norm_mul, mul_pow, Complex.norm_of_nonneg (sqrt_nonneg _),
      sq_sqrt hh.le]
  have unit : ‖A‖^2 + ‖D‖^2 = 1 := by
    rw [first]
    simp only [D, norm_div, norm_mul, div_pow, mul_pow,
      Complex.norm_of_nonneg (sqrt_nonneg _), sq_sqrt hw.le, sq_sqrt hh.le]
    field_simp
    linear_combination den + h * other
  exact ⟨_, _, unit, first, g.scaled hw hh unit other rfl
    (mul_div_cancel₀ _ (Complex.ofReal_ne_zero.mpr (sqrt_pos.mpr hw).ne'))⟩

private theorem denom (hw : 0 < w) (unit : ‖A‖^2 + ‖D‖^2 = 1) :
    0 < 1 + (w-1)*‖A‖^2 := by
  rcases le_total w 1 with low | high
  · linarith only [hw, mul_nonneg (sub_nonneg.mpr low) (sq_nonneg ‖D‖),
      unit, congrArg (fun s => w*s) unit]
  exact add_pos_of_pos_of_nonneg zero_lt_one
    (mul_nonneg (sub_nonneg.mpr high) (sq_nonneg ‖A‖))

/-- Exact maximum over the equal-weight unit sphere. The directions attain
the maximum even if no trajectory realizes its support. -/
theorem equal_max (g : Bounds P 1) (hw : 0 < w) :
    IsGreatest {v | ∃ A D : ℂ, ‖A‖^2 + ‖D‖^2 = 1 ∧
      w * squared P 1 A D / (1 + (w-1)*‖A‖^2) = v} (peak P w) := by
  have gw := g.change_weight hw.le
  constructor
  · obtain ⟨A, D, unit, hit⟩ := gw.squared_max.1
    obtain ⟨E, F, other, h, bh, _, den, score⟩ := g.equal_normal hw unit
    have pos := (lt_min zero_lt_one hw).trans_le bh.1
    have dp := pos_of_mul_pos_right (den.trans_gt hw) pos.le
    refine ⟨_, _, other, (div_eq_iff dp.ne').mpr ?_⟩
    rw [← hit, score, mul_right_comm h, den]
  rintro _ ⟨A, D, unit, rfl⟩
  rw [div_le_iff₀ (denom hw unit), mul_comm (peak P w)]
  simpa only [show 1 - (1-w)*‖A‖^2 = 1 + (w-1)*‖A‖^2 by ring] using
    gw.reweight hw zero_le_one unit

/-- All equal-weight secants, including the pure endpoint, control the peak. -/
theorem tangent_iff (g : Bounds P 1) (hw : 0 < w) :
    peak P w ≤ w*V ↔ ∀ A D : ℂ, ‖A‖^2 + ‖D‖^2 = 1 →
      squared P 1 A D ≤ V + (w-1)*V*‖A‖^2 := by
  have eq (A D : ℂ) (unit : ‖A‖^2 + ‖D‖^2 = 1) :
      w * squared P 1 A D / (1 + (w-1)*‖A‖^2) ≤ w*V ↔
        squared P 1 A D ≤ V + (w-1)*V*‖A‖^2 := by
    rw [div_le_iff₀ (denom hw unit), mul_assoc, mul_le_mul_iff_right₀ hw]
    ring_nf
  constructor
  · intro cap A D unit
    exact (eq A D unit).mp (((g.equal_max hw).2 ⟨_, _, unit, rfl⟩).trans cap)
  · intro cap
    obtain ⟨A, D, unit, hit⟩ := (g.equal_max hw).1
    exact hit ▸ (eq A D unit).mpr (cap A D unit)

/-- The normalized support secants have exactly the same least upper
bound as the primal quotients shifted by one. No strict loss is needed. -/
theorem secants (g : Bounds P 1) (m : MixingThreshold (pairs P) V r)
    (hv : 0 < V) (hr : 0 < r) :
    IsLUB {a | ∃ A D : ℂ, ‖A‖^2 + ‖D‖^2 = 1 ∧ 0 < ‖A‖^2 ∧
      (squared P 1 A D-V)/(V*‖A‖^2) = a} (r-1) := by
  have cap := (g.tangent_iff hr).mp ((m.switch hr.le).1.mpr le_rfl).le
  constructor
  · rintro _ ⟨A, D, unit, pos, rfl⟩
    rw [div_le_iff₀ (mul_pos hv pos)]
    linarith only [cap A D unit]
  intro a ha
  by_contra! small
  obtain ⟨x, low, high⟩ := exists_between (max_lt hr (show a+1 < r by linarith only [small]))
  obtain ⟨hx, above⟩ := max_lt_iff.mp low
  apply ((m.switch hx.le).2.mpr high).not_ge
  apply (g.tangent_iff hx).mpr
  intro A D unit
  rcases (sq_nonneg ‖A‖).eq_or_lt with zero | pos
  · simpa only [← zero, mul_zero] using cap A D unit
  have bound := (div_le_iff₀ (mul_pos hv pos)).mp (ha ⟨A, D, unit, pos, rfl⟩)
  linarith only [bound, mul_lt_mul_of_pos_right above (mul_pos hv pos)]

end Support.Bounds

/-- The common tangent at equal weight. Lower trials are scalar supports,
so only the pure pair is required to be realized by an actual output. -/
structure EqualWeight (P : Set (ℂ × ℂ)) (V b c C ρ : ℝ) : Prop where
  bounds : Bounds P 1
  pure : (0,V) ∈ pairs P
  positive : 0 < V
  loss : 0 < c
  cost : 0 < C
  chart : ρ ∈ Ioc (0 : ℝ) 1
  upper : ∀ A D : ℂ, ‖A‖^2 + ‖D‖^2 = 1 →
    squared P 1 A D + c*(‖A‖^2)^2 ≤ V+b*‖A‖^2
  trial : ∀ u ∈ Ioc (0 : ℝ) ρ, ∃ A D : ℂ, ‖A‖^2 + ‖D‖^2 = 1 ∧
    ‖A‖^2 = u ∧ V+b*u-C*u^2 ≤ squared P 1 A D

namespace EqualWeight

variable (g : EqualWeight P V b c C ρ)
include g

theorem endpoint : c ≤ V+b := by
  have up := g.upper 1 0 (by simp)
  simp only [norm_one, one_pow, mul_one] at up
  exact (le_add_of_nonneg_left (sq_nonneg _)).trans up

theorem weight : 0 < 1+b/V := by
  rw [← div_self g.positive.ne', ← add_div]
  exact div_pos (g.loss.trans_le g.endpoint) g.positive

omit g in
private theorem contact (tilt : (r-1)*V = b) (den : h*(1+(r-1)*u) = r) :
    h*(V+b*u) = r*V := by
  linear_combination V * den - h*u * tilt

/-- A direct bridge to the single-weight certificate. The min/max factors
are the two endpoints of the range of h, also when r is less than one. -/
theorem certificate (tilt : r = 1+b/V) :
    SwitchCertificate P V r (c / max 1 r) (C / min 1 r) (min 1 r * ρ) := by
  have hr : 0 < r := tilt ▸ g.weight
  have lo := lt_min zero_lt_one hr
  have hi := zero_lt_one.trans_le (le_max_left 1 r)
  have slope : (r-1)*V = b := by rw [tilt, add_sub_cancel_left, div_mul_cancel₀ _ g.positive.ne']
  refine ⟨g.bounds.change_weight hr.le, g.pure, g.positive, hr, div_pos g.loss hi,
    div_pos g.cost lo, mul_pos lo g.chart.1, ?_, ?_⟩
  · intro A D unit
    obtain ⟨E, F, other, H, bh, coord, den, score⟩ := g.bounds.equal_normal hr unit
    have hp := lo.trans_le bh.1
    rw [score, coord, ← contact slope den]
    have control : c / max 1 r * H ≤ c := by
      rw [div_mul_eq_mul_div, div_le_iff₀ hi]
      exact mul_le_mul_of_nonneg_left bh.2 g.loss.le
    linarith only [mul_le_mul_of_nonneg_left (g.upper E F other) hp.le,
      mul_le_mul_of_nonneg_right control (mul_nonneg hp.le (sq_nonneg (‖E‖^2)))]
  intro t ht
  let H := r-(r-1)*t
  have ht' : t ≤ 1 :=
    ht.2.trans (mul_le_one₀ (min_le_left 1 r) g.chart.1.le g.chart.2)
  have bh : min 1 r ≤ H := by
    unfold H
    rcases le_total r 1 with low | high
    · rw [min_eq_right low]
      linarith only [mul_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr low) ht.1.le]
    rw [min_eq_left high]
    linarith only [mul_nonneg (sub_nonneg.mpr high) (sub_nonneg.mpr ht')]
  have hp := lo.trans_le bh
  have hu : t / H ∈ Ioc (0 : ℝ) ρ := by
    refine ⟨div_pos ht.1 hp, (div_le_iff₀ hp).mpr (ht.2.trans ?_)⟩
    rw [mul_comm ρ]
    exact mul_le_mul_of_nonneg_right bh g.chart.1.le
  obtain ⟨E, F, other, coord, trial⟩ := g.trial _ hu
  have eq : H * (t/H) = t := mul_div_cancel₀ _ hp.ne'
  have den : H*(1+(r-1)*(t/H)) = r := by
    rw [mul_add, mul_one, mul_left_comm, eq]
    unfold H
    ring
  obtain ⟨A, D, unit, first, score⟩ :=
    g.bounds.weighted_normal hr hp other (by rw [coord]; exact den)
  rw [coord, eq] at first
  refine ⟨_, _, unit, first, ?_⟩
  rw [score, ← contact slope den]
  have control : C ≤ C / min 1 r * H := by
    rw [div_mul_eq_mul_div, le_div_iff₀ lo]
    exact mul_le_mul_of_nonneg_left bh g.cost.le
  have paid := mul_le_mul_of_nonneg_right control (mul_nonneg hp.le (sq_nonneg (t/H)))
  rw [show C / min 1 r * H * (H * (t/H)^2) = C / min 1 r * t^2 by
    rw [← mul_assoc, mul_assoc (C / min 1 r), ← sq, mul_assoc, ← mul_pow, eq]] at paid
  linarith only [paid, mul_le_mul_of_nonneg_left trial hp.le]

theorem threshold : MixingThreshold (pairs P) V (1+b/V) :=
  (g.certificate rfl).threshold

/-- No distinct energy pair ties at the critical weight. -/
theorem unique {z : ℝ × ℝ} (hz : z ∈ pairs P)
    (win : (1+b/V)*V ≤ z.1 + (1+b/V)*z.2) : z = (0,V) :=
  (g.certificate rfl).unique hz win

/-- This is the primal quotient of actual outputs, with zero inserted. -/
theorem quotient : sSup (slopes (pairs P) V) = 1+b/V :=
  le_antisymm (g.threshold.toPureBound.threshold.least g.threshold.toPureBound)
    (g.threshold.least g.threshold.toPureBound.threshold.toPureBound)

/-- Every local tilt gives a lower bound with the sharp denominator. -/
theorem gap_lower (hw : 0 < w) (hu : u ∈ Ioc (0 : ℝ) ρ) :
    w*((b-(w-1)*V)*u-C*u^2) ≤ (1+(w-1)*u)*(peak P w-w*V) := by
  obtain ⟨A, D, unit, eq, trial⟩ := g.trial _ hu
  have h := (g.bounds.change_weight hw.le).reweight hw zero_le_one unit
  rw [eq] at h
  linarith only [h, mul_le_mul_of_nonneg_left trial hw.le]

/-- The center x need only supersolve the quadratic equation. Equality
gives the exact interior maximum of the quadratic comparison profile. -/
theorem gap_upper {x : ℝ} (hw : 0 < w)
    (center : b-(w-1)*V ≤ c*(2*x+(w-1)*x^2)) :
    peak P w-w*V ≤ w*c*x^2 := by
  obtain ⟨A, D, unit, hit⟩ := (g.bounds.equal_max hw).1
  rw [← hit, sub_le_iff_le_add, div_le_iff₀ (Support.Bounds.denom hw unit)]
  linarith only [mul_le_mul_of_nonneg_left (g.upper A D unit) hw.le,
    mul_le_mul_of_nonneg_left center (mul_nonneg hw.le (sq_nonneg ‖A‖)),
    mul_nonneg (mul_pos hw g.loss).le (sq_nonneg (‖A‖^2-x))]

/-- For a large tilt the upper comparison maximum moves to the endpoint. -/
theorem gap_endpoint (hw : 0 < w) (large : c*(1+w) ≤ b-(w-1)*V) :
    peak P w-w*V ≤ b-(w-1)*V-c := by
  obtain ⟨A, D, unit, hit⟩ := (g.bounds.equal_max hw).1
  rw [← hit, sub_le_iff_le_add, div_le_iff₀ (Support.Bounds.denom hw unit)]
  have hu : 0 ≤ 1-‖A‖^2 := by linarith only [unit, sq_nonneg ‖D‖]
  linarith only [mul_le_mul_of_nonneg_left (g.upper A D unit) hw.le,
    mul_le_mul_of_nonneg_right large hu,
    mul_nonneg (mul_pos hw g.loss).le (sq_nonneg (1-‖A‖^2))]

/-- The lower center also gives the sharp value if it solves the
stationarity equation and lies in the local chart. -/
theorem gap_center (hw : 0 < w) (hu : u ∈ Ioc (0 : ℝ) ρ)
    (center : C*(2*u+(w-1)*u^2) ≤ b-(w-1)*V) :
    w*C*u^2 ≤ peak P w-w*V := by
  obtain ⟨_, _, unit, eq, _⟩ := g.trial _ hu
  have pos := Support.Bounds.denom hw unit
  rw [eq] at pos
  apply le_of_mul_le_mul_left _ pos
  linarith only [g.gap_lower hw hu, mul_le_mul_of_nonneg_left center (mul_pos hw hu.1).le]

/-- A direct lower bound for the first measured energy. -/
theorem first_energy {z : ℝ × ℝ} {m δ : ℝ} (hw : 0 ≤ w)
    (hz : z ∈ pairs P) (gain : m ≤ peak P w-w*V)
    (near : peak P w-δ ≤ z.1+w*z.2) :
    (1+b/V)*(m-δ) ≤ (1+b/V-w)*z.1 := by
  have h : m-δ ≤ z.1-w*(V-z.2) := by linarith only [gain, near]
  linarith only [mul_le_mul_of_nonneg_left h g.weight.le,
    mul_le_mul_of_nonneg_left (g.threshold.cap z hz) hw]

/-- A peak tolerance strictly below both pure deficits certifies mixing.
The second test matters when the tilt exceeds the endpoint loss. -/
theorem mixed {z : ℝ × ℝ} {m δ : ℝ} (hw : 0 ≤ w)
    (hz : z ∈ pairs P) (gain : m ≤ peak P w-w*V)
    (near : peak P w-δ ≤ z.1+w*z.2)
    (precise : δ < min m (c-(b-(w-1)*V)+m)) :
    0 < z.1 ∧ 0 < z.2 := by
  obtain ⟨first, second⟩ := lt_min_iff.mp precise
  have x : 0 < z.1 := by
    linarith only [first, near, gain,
      mul_le_mul_of_nonneg_left (g.threshold.energy z hz).2.2 hw]
  refine ⟨x, lt_of_le_of_ne (g.threshold.energy z hz).2.1 ?_⟩
  intro zero
  obtain ⟨y, hy, rfl⟩ := hz
  change 0 = ‖y.2‖^2 at zero
  change 0 < ‖y.1‖^2 at x
  have eq : energy 1 y = ‖y.1‖^2 := by simp only [energy, ← zero, mul_zero, add_zero]
  have pos := x.trans_eq eq.symm
  obtain ⟨unit, coord, _⟩ := normal_facts zero_le_one pos
  have up := g.upper _ _ unit
  rw [coord, eq, div_self x.ne', one_pow, mul_one, mul_one] at up
  dsimp at near
  rw [← zero] at near
  linarith only [near, gain, second, up, g.bounds.own_lower hy pos, eq]

end EqualWeight

end
end Navier.Shear.Nonlinear.Crossover

/-- info: 'Navier.Shear.Nonlinear.Crossover.Support.Bounds.change_weight' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Shear.Nonlinear.Crossover.Support.Bounds.change_weight

/-- info: 'Navier.Shear.Nonlinear.Crossover.Support.Bounds.equal_normal' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Shear.Nonlinear.Crossover.Support.Bounds.equal_normal

/-- info: 'Navier.Shear.Nonlinear.Crossover.Support.Bounds.weighted_normal' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Shear.Nonlinear.Crossover.Support.Bounds.weighted_normal

/-- info: 'Navier.Shear.Nonlinear.Crossover.Support.Bounds.equal_max' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Shear.Nonlinear.Crossover.Support.Bounds.equal_max

/-- info: 'Navier.Shear.Nonlinear.Crossover.Support.Bounds.tangent_iff' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Shear.Nonlinear.Crossover.Support.Bounds.tangent_iff

/-- info: 'Navier.Shear.Nonlinear.Crossover.Support.Bounds.secants' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Shear.Nonlinear.Crossover.Support.Bounds.secants

/-- info: 'Navier.Shear.Nonlinear.Crossover.EqualWeight.endpoint' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Shear.Nonlinear.Crossover.EqualWeight.endpoint

/-- info: 'Navier.Shear.Nonlinear.Crossover.EqualWeight.weight' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Shear.Nonlinear.Crossover.EqualWeight.weight

/-- info: 'Navier.Shear.Nonlinear.Crossover.EqualWeight.certificate' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Shear.Nonlinear.Crossover.EqualWeight.certificate

/-- info: 'Navier.Shear.Nonlinear.Crossover.EqualWeight.threshold' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Shear.Nonlinear.Crossover.EqualWeight.threshold

/-- info: 'Navier.Shear.Nonlinear.Crossover.EqualWeight.unique' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Shear.Nonlinear.Crossover.EqualWeight.unique

/-- info: 'Navier.Shear.Nonlinear.Crossover.EqualWeight.quotient' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Shear.Nonlinear.Crossover.EqualWeight.quotient

/-- info: 'Navier.Shear.Nonlinear.Crossover.EqualWeight.gap_lower' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Shear.Nonlinear.Crossover.EqualWeight.gap_lower

/-- info: 'Navier.Shear.Nonlinear.Crossover.EqualWeight.gap_upper' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Shear.Nonlinear.Crossover.EqualWeight.gap_upper

/-- info: 'Navier.Shear.Nonlinear.Crossover.EqualWeight.gap_endpoint' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Shear.Nonlinear.Crossover.EqualWeight.gap_endpoint

/-- info: 'Navier.Shear.Nonlinear.Crossover.EqualWeight.gap_center' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Shear.Nonlinear.Crossover.EqualWeight.gap_center

/-- info: 'Navier.Shear.Nonlinear.Crossover.EqualWeight.first_energy' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Shear.Nonlinear.Crossover.EqualWeight.first_energy

/-- info: 'Navier.Shear.Nonlinear.Crossover.EqualWeight.mixed' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Shear.Nonlinear.Crossover.EqualWeight.mixed

/-- info: 'Navier.Shear.Nonlinear.Crossover.Support.peak_zero' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Shear.Nonlinear.Crossover.Support.peak_zero
