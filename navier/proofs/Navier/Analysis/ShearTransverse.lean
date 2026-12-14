import Navier.Analysis.ShearEndpoint
import Mathlib.Analysis.Analytic.Constructions

/-!
#. Two displacements at the pure second endpoint

Here h² = ε, w = 1 + l ε and t is the first supporting fraction.
Subtract w ε² and divide by ε³. Values accurate to O(h⁴ + h² t²)
already locate the second advantage displacement. Locating the change
of support needs a separate estimate anchored at t = 0.
-/

namespace Navier.Shear.Nonlinear.Crossover

open Real Set

set_option autoImplicit false
noncomputable section

def transverse (d k γ h l t : ℝ) :=
  2 * d * t * √(1 - t) - l * t + h^2 * (k + γ * t)

def advantageTilt (d b γ h : ℝ) :=
  2 * d - 2 * d * b * h + (γ - d * b^2 / 4) * h^2

def transverseCost (d b C : ℝ) := d * b^4 + C * (1 + 2 * b^2)

variable {d k b γ C h l t a : ℝ}

private theorem root_gap (ht : t ∈ Icc (0 : ℝ) 1) :
    1 - √(1 - t) ∈ Icc (t/2) t := by
  have hr := sq_sqrt (sub_nonneg.mpr ht.2)
  have hi : √(1 - t) ≤ 1 := (sqrt_le_left zero_le_one).mpr (by linarith [ht.1])
  exact ⟨by linarith only [hr, sq_nonneg (1 - √(1 - t))],
    by linarith only [hr, mul_le_mul_of_nonneg_right hi (sqrt_nonneg (1 - t))]⟩

private theorem root_remainder (ht : t ∈ Icc (0 : ℝ) 1) :
    (1 - √(1 - t))^2 ∈ Icc (t^2/4) (t^2/4 + t^3) := by
  obtain ⟨lo, hi⟩ := root_gap ht
  have hp := ht.1
  have sq := pow_le_pow_left₀ (by linarith : 0 ≤ 1 - √(1 - t)) hi 2
  have gap : 1 - √(1 - t) - t/2 ≤ t^2/2 := by
    linarith only [sq, sq_sqrt (sub_nonneg.mpr ht.2)]
  constructor
  · linarith only [pow_le_pow_left₀ (by positivity) lo 2]
  · linarith only [mul_le_mul gap (show 1 - √(1 - t) + t/2 ≤ 2*t by linarith)
      (by linarith) (by positivity)]

private theorem transverse_eq (ht : t ∈ Icc (0 : ℝ) 1) :
    transverse d (-d * b^2) γ h l t =
      -(l - advantageTilt d b γ h) * t - d * (t - b*h)^2 +
        d * t * ((b*h)^2/4 - (1 - √(1 - t))^2) := by
  unfold transverse advantageTilt
  linear_combination d * t * sq_sqrt (sub_nonneg.mpr ht.2)

private theorem cubic_loss (ha : 0 ≤ a) (ht : t ∈ Icc (0 : ℝ) 1) :
    t * (a^2/4 - (1 - √(1 - t))^2) ≤ ((t-a)^2 + a^4)/4 := by
  have base := mul_le_mul_of_nonneg_left (root_remainder ht).1 ht.1
  rcases le_total a t with le | le
  · linarith only [base, mul_le_mul_of_nonneg_left (pow_le_pow_left₀ ha le 2) ht.1,
      sq_nonneg (t-a), show 0 ≤ a^4 by positivity]
  have prod := mul_le_mul_of_nonneg_right
    (show t * (t + a) ≤ 2 * a^2 by nlinarith [ht.1]) (sub_nonneg.mpr le)
  linarith only [base, prod, sq_nonneg (a - t - a^2)]

private theorem transverse_upper (hd : 0 < d) (hb : 0 < b) (hp : 0 < h) (hc : 0 ≤ C)
    (absorb : 4 * C * h^2 ≤ d) (ht : t ∈ Icc (0 : ℝ) 1) :
    transverse d (-d * b^2) γ h l t + C * (h^4 + h^2 * t^2) ≤
      transverseCost d b C * h^4 - (l - advantageTilt d b γ h) * t - d/4 * (t - b*h)^2 := by
  rw [transverse_eq ht, transverseCost]
  linarith only [mul_le_mul_of_nonneg_left (cubic_loss (mul_pos hb hp).le ht) hd.le,
    mul_le_mul_of_nonneg_right absorb (sq_nonneg (t-b*h)),
    mul_nonneg (show 0 ≤ C * h^2 by positivity) (sq_nonneg (t-2*b*h)),
    show 0 ≤ d * (b*h)^4 by positivity]

private theorem transverse_lower (hd : 0 < d) (ha : b*h ∈ Icc (0 : ℝ) 1) (hc : 0 ≤ C) :
    -(l - advantageTilt d b γ h) * (b*h) - transverseCost d b C * h^4 ≤
      transverse d (-d * b^2) γ h l (b*h) - C * (h^4 + h^2 * (b*h)^2) := by
  rw [transverse_eq ha, transverseCost]
  linarith only [mul_le_mul_of_nonneg_left (root_remainder ha).2 (mul_nonneg hd.le ha.1),
    show 0 ≤ C * b^2 * h^4 by positivity]

/-- Every zero has second displacement γ + k/4 for k = -d b², to weight
error O(h⁵). E is the set of normalized excesses at that tilt. An upper
comparison and a single lower trial suffice, even without attainment. -/
theorem transverse_crossing {E : Set ℝ}
    (hd : 0 < d) (hb : 0 < b) (hp : 0 < h) (hc : 0 ≤ C) (chart : b*h ≤ 1)
    (absorb : 4 * C * h^2 ≤ d) (small : 16 * transverseCost d b C * h^2 < d * b^2)
    (upper : ∀ v ∈ E, ∃ t ∈ Icc (0 : ℝ) 1,
      v ≤ transverse d (-d * b^2) γ h l t + C * (h^4 + h^2 * t^2))
    (trial : ∃ v ∈ E, transverse d (-d * b^2) γ h l (b*h) -
      C * (h^4 + h^2 * (b*h)^2) ≤ v)
    (hit : sSup E = 0) :
    |1 + l * h^2 - (1 + 2*d*h^2 - 2*d*b*h^3 + (γ - d*b^2/4)*h^4)| ≤
      2 * transverseCost d b C / b * h^5 := by
  let r := l - advantageTilt d b γ h
  let M := transverseCost d b C
  have hm : 0 ≤ M := by unfold M transverseCost; positivity
  have cap (v : ℝ) (hv : v ∈ E) :
      ∃ t ∈ Icc (0 : ℝ) 1, v ≤ M*h^4 - r*t - d/4 * (t - b*h)^2 := by
    obtain ⟨t, ht, bound⟩ := upper v hv
    exact ⟨t, ht, bound.trans (transverse_upper hd hb hp hc absorb ht)⟩
  obtain ⟨v, hv, trial⟩ := trial
  have bdd : BddAbove E := by
    refine ⟨M*h^4 + |r|, fun u hu => ?_⟩
    obtain ⟨t, ht, up⟩ := cap u hu
    linarith only [up, mul_le_mul (neg_le_abs r) ht.2 ht.1 (abs_nonneg r),
      mul_nonneg hd.le (sq_nonneg (t-b*h))]
  have low : -r * (b*h) - M*h^4 ≤ 0 :=
    (transverse_lower hd ⟨(mul_pos hb hp).le, chart⟩ hc).trans
      (trial.trans ((le_csSup bdd hv).trans_eq hit))
  have high : r * (b*h) ≤ 2*M*h^4 := by
    by_contra! bad
    have hr := pos_of_mul_pos_left ((show 0 ≤ 2*M*h^4 by positivity).trans_lt bad)
      (mul_pos hb hp).le
    have gap : M*h^4 < d * (b*h)^2 / 16 := by
      change 16 * M * h^2 < d * b^2 at small
      linarith only [mul_lt_mul_of_pos_right small (pow_pos hp 2)]
    have sup : sSup E ≤ M*h^4 - min (r * (b*h) / 2) (d * (b*h)^2 / 16) := by
      apply csSup_le ⟨v, hv⟩
      intro u hu
      obtain ⟨t, ht, up⟩ := cap u hu
      rcases le_total (b*h/2) t with le | le
      · linarith only [up, mul_le_mul_of_nonneg_left le hr.le,
          mul_nonneg hd.le (sq_nonneg (t-b*h)), min_le_left (r * (b*h) / 2) (d * (b*h)^2 / 16)]
      · have sq := pow_le_pow_left₀ (by positivity : 0 ≤ b*h/2)
          (show b*h/2 ≤ b*h-t by linarith) 2
        linarith only [up, mul_nonneg hr.le ht.1, mul_le_mul_of_nonneg_left sq hd.le,
          min_le_right (r * (b*h) / 2) (d * (b*h)^2 / 16)]
    linarith only [sup, hit, lt_min (show M*h^4 < r * (b*h) / 2 by linarith) gap]
  rw [show 1 + l * h^2 - (1 + 2*d*h^2 - 2*d*b*h^3 + (γ - d*b^2/4)*h^4) =
      r * h^2 by unfold r advantageTilt; ring, abs_mul, abs_of_nonneg (sq_nonneg h)]
  have both : |r * (b*h)| ≤ 2*M*h^4 :=
    abs_le.mpr ⟨by linarith only [low, mul_nonneg hm (show 0 ≤ h^4 by positivity)], high⟩
  rw [abs_mul, abs_of_pos (mul_pos hb hp)] at both
  change _ ≤ 2*M/b*h^5
  field_simp
  apply le_of_mul_le_mul_right _ hp
  linarith only [both]

/-- A remainder measured only from zero. No secant between two positive
fractions is required. The separate exclusion covers the rest of the sphere. -/
structure TransverseLaw (F : ℝ → ℝ) (d A B r : ℝ) : Prop where
  drive : 0 < d
  error : B ∈ Ico (0 : ℝ) d
  chart : r ∈ Ioc (0 : ℝ) 1
  atZero : ∀ t ∈ Icc (0 : ℝ) r,
    |F t - F 0 - A*t + 2*d*t*(1 - √(1-t))| ≤ B*t^2
  away : ∀ t ∈ Ioc r 1, F t < F 0

namespace TransverseLaw

variable {F : ℝ → ℝ} {A B r δ : ℝ} (p : TransverseLaw F d A B r)

include p

private theorem sandwich (ht : t ∈ Icc (0 : ℝ) r) :
    A*t - (2*d + B)*t^2 ≤ F t - F 0 ∧ F t - F 0 ≤ A*t - (d - B)*t^2 := by
  have h := abs_le.mp (p.atZero t ht)
  have g := root_gap (show t ∈ Icc (0 : ℝ) 1 from ⟨ht.1, ht.2.trans p.chart.2⟩)
  have c := mul_nonneg p.drive.le ht.1
  exact ⟨by linarith only [h.1, mul_le_mul_of_nonneg_left g.2 c],
    by linarith only [h.2, mul_le_mul_of_nonneg_left g.1 c]⟩

theorem improve (pos : 0 < A) : ∃ t ∈ Ioo (0 : ℝ) 1, F 0 < F t := by
  have hd := p.drive
  have hb := p.error.1
  have hc : 0 < 2*(2*d+B) := by positivity
  let s := min (r/2) (A/(2*(2*d+B)))
  have hs : 0 < s := lt_min (half_pos p.chart.1) (div_pos pos hc)
  have hr : s < r := lt_of_le_of_lt (min_le_left _ _) (half_lt_self p.chart.1)
  have h := (le_div_iff₀ hc).mp (show s ≤ A/(2*(2*d+B)) from min_le_right _ _)
  refine ⟨s, ⟨hs, hr.trans_le p.chart.2⟩, ?_⟩
  linarith only [(p.sandwich ⟨hs.le, hr.le⟩).1, mul_le_mul_of_nonneg_right h hs.le, mul_pos pos hs]

/-- At the threshold itself the pure endpoint is the only winner. -/
theorem pure_iff : (∀ t ∈ Ioc (0 : ℝ) 1, F t < F 0) ↔ A ≤ 0 := by
  constructor
  · intro win
    by_contra! pos
    obtain ⟨s, hs, better⟩ := p.improve pos
    exact (win s (Ioo_subset_Ioc_self hs)).not_ge better.le
  · intro sign t ht
    rcases le_or_gt t r with le | gt
    · linarith only [(p.sandwich ⟨ht.1.le, le⟩).2,
        mul_nonpos_of_nonpos_of_nonneg sign ht.1.le,
        mul_pos (sub_pos.mpr p.error.2) (pow_pos ht.1 2)]
    exact p.away t ⟨gt, ht.2⟩

/-- Every split matching the pure endpoint collapses continuously as
the slope tends down to zero, regardless of ties between mixed splits. -/
theorem collapse (ht : t ∈ Icc (0 : ℝ) 1) (win : F 0 ≤ F t) :
    (d - B)*t ≤ max 0 A := by
  rcases ht.1.eq_or_lt with eq | pos
  · rw [← eq, mul_zero]
    exact le_max_left _ _
  have inside : t ≤ r := le_of_not_gt fun gt => (p.away t ⟨gt, ht.2⟩).not_ge win
  refine le_trans ?_ (le_max_right _ _)
  apply le_of_mul_le_mul_right _ pos
  linarith only [win, (p.sandwich ⟨ht.1, inside⟩).2]

/-- The nominal trial a = A/(2d) beats the pure reading by order a². -/
theorem trial_gap (ha : a ∈ Icc (0 : ℝ) r) (slope : A = 2*d*a) :
    (d - B - d*a)*a^2 ≤ F a - F 0 := by
  have h1 := ha.2.trans p.chart.2
  have g := root_gap (show a ∈ Icc (0 : ℝ) 1 from ⟨ha.1, h1⟩)
  have sq := pow_le_pow_left₀ (by linarith [ha.1, g.1] : 0 ≤ 1 - √(1-a)) g.2 2
  have cap : 2*(1 - √(1-a)) ≤ a + a^2 := by
    linarith only [sq, sq_sqrt (sub_nonneg.mpr h1)]
  have h := (abs_le.mp (p.atZero a ha)).1
  rw [slope] at h
  linarith only [h, mul_le_mul_of_nonneg_left cap (mul_nonneg p.drive.le ha.1)]

/-- A near winner can be compared directly with the trial. In particular,
B = O(ε), a = O(ε) and δ = O(ε³) give split error O(ε^(3/2)). -/
theorem mixed_split (ha : a ∈ Icc (0 : ℝ) r) (slope : A = 2*d*a)
    (margin : δ < (d - B - d*a)*a^2) (ht : t ∈ Icc (0 : ℝ) 1)
    (near : F a ≤ F t + δ) (inner : A < d - B) :
    t ∈ Ioo (0 : ℝ) 1 ∧ (d - 2*B)*(t-a)^2 ≤ d*a^3 + 3*B*a^2 + δ := by
  have better : F 0 < F t := by linarith only [near, margin, p.trial_gap ha slope]
  have inside : t ≤ r := le_of_not_gt fun gt => (p.away t ⟨gt, ht.2⟩).not_ge better.le
  have pos : 0 < t := lt_of_le_of_ne ht.1 (by rintro eq; rw [eq] at better; exact lt_irrefl _ better)
  have up := (p.sandwich ⟨ht.1, inside⟩).2
  refine ⟨⟨pos, lt_of_le_of_ne ht.2 ?_⟩, ?_⟩
  · intro eq
    rw [eq] at up better
    linarith only [up, better, inner]
  rw [slope] at up
  linarith only [up, near, p.trial_gap ha slope, mul_nonneg p.error.1 (sq_nonneg (t-2*a))]

end TransverseLaw

/-- Take a supremum over the relative phase before testing the transition.
A losing phase may spend its entire linear slope gap in the local error.
The separate quadratic bound excludes remote winners. -/
theorem phase_envelope {ι : Type*} [Nonempty ι] {f : ι → ℝ → ℝ} {s : ι → ℝ}
    {A B r v : ℝ} (hd : 0 < d) (hb : B ∈ Ico (0 : ℝ) d)
    (hr : r ∈ Ioc (0 : ℝ) 1) (best : IsLUB (range s) A)
    (localBound : ∀ i t, t ∈ Icc (0 : ℝ) r →
      |f i t - v - s i*t + 2*d*t*(1 - √(1-t))| ≤ B*t^2 + (A - s i)*t)
    (far : ∀ i t, t ∈ Ioc r 1 → f i t ≤ v + d*t*(r-t)) :
    TransverseLaw (fun t => sSup (range fun i => f i t)) d A B r := by
  have near (t : ℝ) (ht : t ∈ Icc (0 : ℝ) r) :
      |sSup (range fun i => f i t) - v - A*t + 2*d*t*(1 - √(1-t))| ≤ B*t^2 := by
    have up : v + A*t - 2*d*t*(1 - √(1-t)) + B*t^2 ∈
        upperBounds (range fun i => f i t) := by
      rintro _ ⟨i, rfl⟩
      linarith only [(abs_le.mp (localBound i t ht)).2]
    rw [abs_le]
    refine ⟨?_, by linarith only [csSup_le (range_nonempty _) up]⟩
    have low : A * (2*t) ≤
        sSup (range fun i => f i t) - v + A*t + 2*d*t*(1 - √(1-t)) + B*t^2 := by
      apply (best.mul_right (show 0 ≤ 2*t from mul_nonneg (by norm_num) ht.1)).2
      rintro _ ⟨_, ⟨i, rfl⟩, rfl⟩
      linarith only [(abs_le.mp (localBound i t ht)).1,
        le_csSup (show BddAbove (range fun j => f j t) from ⟨_, up⟩)
          (mem_range_self (f := fun j => f j t) i)]
    linarith only [low]
  have zero : sSup (range fun i => f i 0) = v := by
    simpa [sub_eq_zero] using near 0 (left_mem_Icc.mpr hr.1.le)
  refine ⟨hd, hb, hr, ?_, ?_⟩
  · intro t ht
    rw [zero]
    exact near t ht
  · intro t ht
    rw [zero]
    have drop := mul_neg_of_pos_of_neg (mul_pos hd (hr.1.trans ht.1)) (sub_neg.mpr ht.1)
    refine lt_of_le_of_lt (csSup_le (range_nonempty _) ?_)
      (show v + d*t*(r-t) < v by linarith only [drop])
    rintro _ ⟨i, rfl⟩
    exact far i t ht

/-- Phase-resolved sufficient conditions. With u the chord distance to
alignment, the leading slope loss is d u². Lipschitz variation of the
next coefficient in phase costs only O(ε²) at the best slope. -/
theorem phase_slope {ι : Type*} [Nonempty ι] {f : ι → ℝ → ℝ} {s u : ι → ℝ}
    {L ε r v : ℝ} (hd : 0 < d) (he : ε ∈ Ioc (0 : ℝ) 1) (hl : 0 ≤ L)
    (hr : r ∈ Ioc (0 : ℝ) 1) (small : 5*L*ε < d)
    (chord : ∀ i, u i ∈ Icc (0 : ℝ) 2) (align : ∃ i, u i = 0)
    (jet : ∀ i, |s i - (2*d - l + γ*ε - d*(u i)^2)| ≤ L*ε*(u i + ε))
    (remainder : ∀ i t, t ∈ Icc (0 : ℝ) r →
      |f i t - v - s i*t + (2*d - d*(u i)^2)*t*(1 - √(1-t))| ≤ L*ε*t^2)
    (far : ∀ i t, t ∈ Ioc r 1 → f i t ≤ v + d*t*(r-t)) :
    |sSup (range s) - (2*d - l + γ*ε)| ≤ (L + L^2/(4*d))*ε^2 ∧
      TransverseLaw (fun t => sSup (range fun i => f i t)) d (sSup (range s)) (5*L*ε) r := by
  have ep := he.1
  have cap : 2*d - l + γ*ε + (L + L^2/(4*d))*ε^2 ∈ upperBounds (range s) := by
    rintro _ ⟨i, rfl⟩
    have square : 0 ≤ (2*d*u i - L*ε)^2/(4*d) := by positivity
    have eq : (2*d*u i - L*ε)^2/(4*d) =
        d*(u i)^2 - L*ε*u i + L^2/(4*d)*ε^2 := by field_simp; ring
    rw [eq] at square
    linarith only [(abs_le.mp (jet i)).2, square]
  have best := isLUB_csSup (range_nonempty s) (show BddAbove (range s) from ⟨_, cap⟩)
  obtain ⟨j, hj⟩ := align
  have low : 2*d - l + γ*ε - L*ε^2 ≤ sSup (range s) := by
    have a := (abs_le.mp (jet j)).1
    rw [hj] at a
    linarith only [a, best.1 (mem_range_self j)]
  refine ⟨abs_le.mpr ⟨?_, ?_⟩, phase_envelope hd ⟨by positivity, small⟩ hr best ?_ far⟩
  · linarith only [low, show 0 ≤ L^2/(4*d)*ε^2 by positivity]
  · linarith only [best.2 cap]
  intro i t ht
  have gap := sub_nonneg.mpr (best.1 (mem_range_self i))
  have cost : d*(u i)^2 ≤ sSup (range s) - s i + 4*L*ε := by
    linarith only [low, (abs_le.mp (jet i)).2,
      mul_le_mul_of_nonneg_left (chord i).2 (mul_nonneg hl ep.le),
      mul_le_mul_of_nonneg_left he.2 (mul_nonneg hl ep.le)]
  have t1 := ht.2.trans hr.2
  have root := root_gap (show t ∈ Icc (0 : ℝ) 1 from ⟨ht.1, t1⟩)
  have prod := mul_le_mul_of_nonneg_right
    (mul_le_mul cost root.2 (by linarith [root.1, ht.1]) (by positivity)) ht.1
  have rest := abs_le.mp (remainder i t ht)
  have loss := mul_nonneg (mul_nonneg (show 0 ≤ d*(u i)^2 by positivity) ht.1)
    (show 0 ≤ 1 - √(1-t) by linarith [root.1, ht.1])
  refine abs_le.mpr ⟨?_, ?_⟩
  · linarith only [rest.1, loss, mul_nonneg gap ht.1, show 0 ≤ L*ε*t^2 by positivity]
  · linarith only [rest.2, prod, mul_nonneg gap (mul_nonneg ht.1 (sub_nonneg.mpr t1))]

/-- Uniform tilt secants pass through changes of maximizing phase. -/
theorem phase_secant {ι : Type*} [Nonempty ι] {s : ℝ → ι → ℝ} {S : Set ℝ}
    (bdd : ∀ x ∈ S, BddAbove (range (s x)))
    (tilt : ∀ x ∈ S, ∀ y ∈ S, ∀ i, |s x i - s y i + (x-y)| ≤ |x-y|/2) :
    ContinuousOn (fun x => sSup (range (s x))) S ∧ StrictAntiOn (fun x => sSup (range (s x))) S := by
  let A := fun x => sSup (range (s x))
  have upper (x : ℝ) (hx : x ∈ S) (y : ℝ) (hy : y ∈ S) :
      A x ≤ A y - (x-y) + |x-y|/2 := by
    apply csSup_le (range_nonempty _)
    rintro _ ⟨i, rfl⟩
    have below : s y i ≤ A y := le_csSup (bdd y hy) (mem_range_self i)
    linarith only [below, (abs_le.mp (tilt x hx y hy i)).2]
  constructor
  · apply LipschitzOnWith.continuousOn (K := ⟨2, by norm_num⟩)
    refine LipschitzOnWith.of_dist_le_mul fun x hx y hy => ?_
    change dist (A x) (A y) ≤ 2 * dist x y
    rw [Real.dist_eq, Real.dist_eq, abs_le]
    have rev := upper y hy x hx
    rw [abs_sub_comm y x] at rev
    constructor <;> linarith only [upper x hx y hy, rev, le_abs_self (x-y), neg_le_abs (x-y)]
  · intro x hx y hy lt
    have h := upper y hy x hx
    rw [abs_of_pos (sub_pos.mpr lt)] at h
    change A y < A x
    linarith

/-- Only the scalar slope at the endpoint must cross continuously and
strictly. Positive slopes yield a strictly better mixed trial. -/
theorem transverse_switch {F : ℝ → ℝ → ℝ} {A : ℝ → ℝ} {B r lo hi ε : ℝ}
    (he : 0 < ε) (ord : lo ≤ hi) (cont : ContinuousOn A (Icc lo hi))
    (anti : StrictAntiOn A (Icc lo hi)) (left : 0 < A lo) (right : A hi < 0)
    (law : ∀ l ∈ Icc lo hi, TransverseLaw (F l) d (A l) B r)
    (slope : ∀ l ∈ Icc lo hi, |A l - (2*d - l + γ*ε)| ≤ C*ε^2) :
    ∃ z ∈ Ioo lo hi, |1 + z*ε - (1 + 2*d*ε + γ*ε^2)| ≤ C*ε^3 ∧
      ∀ l ∈ Icc lo hi, ((∀ t ∈ Ioc (0 : ℝ) 1, F l t < F l 0) ↔ z ≤ l) ∧
        ((∃ t ∈ Ioo (0 : ℝ) 1, F l 0 < F l t) ↔ l < z) := by
  obtain ⟨z, hz, zero⟩ := intermediate_value_Ioo' ord cont (show (0 : ℝ) ∈ Ioo _ _ from ⟨right, left⟩)
  have mem := Ioo_subset_Icc_self hz
  refine ⟨z, hz, ?_, ?_⟩
  · have err := slope z mem
    rw [zero] at err
    rw [show 1 + z*ε - (1 + 2*d*ε + γ*ε^2) = (0 - (2*d - z + γ*ε))*ε by ring,
      abs_mul, abs_of_pos he]
    linarith only [mul_le_mul_of_nonneg_right err he.le]
  intro l hl
  have pure : (∀ t ∈ Ioc (0 : ℝ) 1, F l t < F l 0) ↔ z ≤ l := by
    rw [(law l hl).pure_iff, ← zero, anti.le_iff_ge hl mem]
  refine ⟨pure, ?_, fun lt => (law l hl).improve (zero ▸ anti hl mem lt)⟩
  rintro ⟨t, ht, good⟩
  exact lt_of_not_ge fun le => good.not_ge (pure.mpr le t (Ioo_subset_Ioc_self ht)).le

/-- Even an analytic perturbation in t at each fixed amplitude, uniformly
bounded by q ε² and vanishing at zero, can shift the mixing coefficient
from γ to γ + q. Its pole approaches the endpoint as ε tends to zero. -/
theorem transverse_drift {q : ℝ} (hp : 0 < h) (hq : q ∈ Ico (0 : ℝ) d) (k γ : ℝ) :
    ∃ R : ℝ → ℝ, AnalyticOnNhd ℝ R (Icc (0 : ℝ) 1) ∧ R 0 = 0 ∧
      (∀ t ∈ Icc (0 : ℝ) 1, R t ∈ Icc (0 : ℝ) (q*h^4)) ∧
      ∀ l : ℝ, let F := fun t => transverse d k γ h l t + R t
        ((∀ t ∈ Ioc (0 : ℝ) 1, F t < F 0) ↔ 2*d + (γ+q)*h^2 ≤ l) ∧
        ((∃ t ∈ Ioo (0 : ℝ) 1, F 0 < F t) ↔ l < 2*d + (γ+q)*h^2) := by
  let R := fun t : ℝ => q*h^4*t / (h^2+t)
  have den (t : ℝ) (ht : 0 ≤ t) : 0 < h^2+t := by positivity
  have hq₀ := hq.1
  refine ⟨R, ?_, by simp [R], ?_, ?_⟩
  · exact (analyticOnNhd_const.mul analyticOnNhd_id).div
      (analyticOnNhd_const.add analyticOnNhd_id) (fun t ht => (den t ht.1).ne')
  · intro t ht
    have ht₀ := ht.1
    refine ⟨div_nonneg (by positivity) (den _ ht₀).le, (div_le_iff₀ (den _ ht₀)).mpr ?_⟩
    exact mul_le_mul_of_nonneg_left (le_add_of_nonneg_left (sq_nonneg _)) (by positivity)
  intro l F
  have law : TransverseLaw F d (2*d + (γ+q)*h^2 - l) q 1 := by
    refine ⟨hq₀.trans_lt hq.2, hq, ⟨zero_lt_one, le_rfl⟩, ?_,
      fun t ht => ((not_lt_of_ge ht.2) ht.1).elim⟩
    intro t ht
    have ht₀ := ht.1
    have eq : F t - F 0 - (2*d + (γ+q)*h^2 - l)*t + 2*d*t*(1 - √(1-t)) =
        -(q*h^2*t^2 / (h^2+t)) := by
      unfold F transverse R
      have hd := den t ht₀
      field_simp
      ring
    rw [eq, abs_neg, abs_of_nonneg (by positivity), div_le_iff₀ (den t ht₀)]
    linarith only [mul_nonneg hq₀ (pow_nonneg ht₀ 3)]
  have pure := law.pure_iff
  rw [sub_nonpos] at pure
  refine ⟨pure, ?_, fun lt => law.improve (sub_pos.mpr lt)⟩
  rintro ⟨t, ht, good⟩
  exact lt_of_not_ge fun le => good.not_ge (pure.mpr le t (Ioo_subset_Ioc_self ht)).le

end
end Navier.Shear.Nonlinear.Crossover

/-- info: 'Navier.Shear.Nonlinear.Crossover.transverse_crossing' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Shear.Nonlinear.Crossover.transverse_crossing

/-- info: 'Navier.Shear.Nonlinear.Crossover.TransverseLaw.improve' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Shear.Nonlinear.Crossover.TransverseLaw.improve

/-- info: 'Navier.Shear.Nonlinear.Crossover.TransverseLaw.pure_iff' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Shear.Nonlinear.Crossover.TransverseLaw.pure_iff

/-- info: 'Navier.Shear.Nonlinear.Crossover.TransverseLaw.collapse' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Shear.Nonlinear.Crossover.TransverseLaw.collapse

/-- info: 'Navier.Shear.Nonlinear.Crossover.TransverseLaw.trial_gap' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Shear.Nonlinear.Crossover.TransverseLaw.trial_gap

/-- info: 'Navier.Shear.Nonlinear.Crossover.TransverseLaw.mixed_split' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Shear.Nonlinear.Crossover.TransverseLaw.mixed_split

/-- info: 'Navier.Shear.Nonlinear.Crossover.phase_envelope' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Shear.Nonlinear.Crossover.phase_envelope

/-- info: 'Navier.Shear.Nonlinear.Crossover.phase_slope' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Shear.Nonlinear.Crossover.phase_slope

/-- info: 'Navier.Shear.Nonlinear.Crossover.phase_secant' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Shear.Nonlinear.Crossover.phase_secant

/-- info: 'Navier.Shear.Nonlinear.Crossover.transverse_switch' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Shear.Nonlinear.Crossover.transverse_switch

/-- info: 'Navier.Shear.Nonlinear.Crossover.transverse_drift' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Shear.Nonlinear.Crossover.transverse_drift
