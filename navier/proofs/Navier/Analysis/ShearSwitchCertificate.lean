import Navier.Analysis.ShearTransverse
import Navier.Analysis.ShearMixing
import Navier.Analysis.ShearSupport

/-!
# A single critical weight certifies the global switch

At weight r the squared support loses order t² in the first normal energy t.
An upper bound on the whole sphere controls every measured pair. Matching
trials near zero suffice for a lower bound at every nearby lighter weight.
Neither a smooth family in the weight nor attainment of the trials is needed.
-/

namespace Navier.Shear.Nonlinear.Crossover

open Real Set Support
open scoped ComplexConjugate

set_option autoImplicit false
noncomputable section

variable {P : Set (ℂ × ℂ)} {V r w c C ρ : ℝ} {A D : ℂ} {z : ℝ × ℝ}

/-- Keep the functional at r and measure its dual norm at w. -/
theorem Support.Bounds.reweight (b : Bounds P w) (hw : 0 < w) (hr : 0 ≤ r)
    (unit : ‖A‖^2 + ‖D‖^2 = 1) :
    w * squared P r A D ≤ (r - (r-w)*‖A‖^2) * peak P w := by
  let T := w*‖A‖^2 + r*‖D‖^2
  have ht : 0 ≤ T := by unfold T; positivity
  rw [show r - (r-w)*‖A‖^2 = T by unfold T; linear_combination -r * unit,
    squared, ← le_div_iff₀' hw]
  have cap : 0 ≤ T * peak P w / w := div_nonneg (mul_nonneg ht b.nonneg) hw.le
  refine (pow_le_pow_left₀ (le_max_left 0 _) ?_ 2).trans_eq (sq_sqrt cap)
  refine max_le (sqrt_nonneg _) (csSup_le (b.nonempty.image _) ?_)
  rintro _ ⟨y, hy, rfl⟩
  have h : readout r A D y ≤ ‖A‖*‖y.1‖ + ‖D‖*(√r*‖y.2‖) := by
    unfold readout dot output
    refine (Complex.re_le_norm _).trans ((norm_add_le _ _).trans ?_)
    simp only [norm_mul, Complex.norm_conj, Complex.norm_of_nonneg (sqrt_nonneg _), le_refl]
  refine h.trans (Real.le_sqrt_of_sq_le ((le_div_iff₀' hw).mpr
    (le_trans ?_ (mul_le_mul_of_nonneg_left (b.le_peak hy) ht))))
  unfold T energy
  linarith only [sq_nonneg (w*‖A‖*‖y.2‖ - √r*‖D‖*‖y.1‖),
    congrArg (fun a => a * ‖D‖^2 * (‖y.1‖^2 + w*‖y.2‖^2)) (sq_sqrt hr)]

/-- All estimates concern the same weight. Only the lower trials are local. -/
structure SwitchCertificate (P : Set (ℂ × ℂ)) (V r c C ρ : ℝ) : Prop where
  bounds : Bounds P r
  pure : (0,V) ∈ pairs P
  positive : 0 < V
  weight : 0 < r
  loss : 0 < c
  cost : 0 < C
  radius : 0 < ρ
  upper : ∀ A D : ℂ, ‖A‖^2 + ‖D‖^2 = 1 →
    squared P r A D + c*(‖A‖^2)^2 ≤ r*V
  trial : ∀ t ∈ Ioc (0 : ℝ) ρ, ∃ A D : ℂ, ‖A‖^2 + ‖D‖^2 = 1 ∧
    ‖A‖^2 = t ∧ r*V - C*t^2 ≤ squared P r A D

namespace SwitchCertificate

variable (g : SwitchCertificate P V r c C ρ)
include g

theorem bound : PureBound (pairs P) V r := by
  obtain ⟨A, D, unit, hit⟩ := g.bounds.squared_max.1
  have cap : peak P r ≤ r*V := by
    linarith only [hit, g.upper A D unit, mul_nonneg g.loss.le (sq_nonneg (‖A‖^2))]
  have allPairs : ∀ z ∈ pairs P, 0 ≤ z.1 ∧ 0 ≤ z.2 ∧ z.1 + r*z.2 ≤ r*V := by
    rintro _ ⟨y, hy, rfl⟩
    exact ⟨sq_nonneg _, sq_nonneg _, (g.bounds.le_peak hy).trans cap⟩
  refine ⟨g.pure, ?_, g.weight.le, ?_⟩
  · intro z hz
    obtain ⟨hx, hy, h⟩ := allPairs z hz
    exact ⟨hx, hy, (mul_le_mul_iff_right₀ g.weight).mp (by linarith only [hx, h])⟩
  · intro z hz
    linarith only [(allPairs z hz).2.2]

/-- At contact the linear supporting inequality has a quadratic surplus. -/
theorem deficit (hz : z ∈ pairs P) :
    c*z.1^2 ≤ (r*V)^2 * (r*(V-z.2) - z.1) := by
  have h := g.bound.cap z hz
  obtain ⟨y, hy, rfl⟩ := hz
  change c*(‖y.1‖^2)^2 ≤ (r*V)^2 * (r*(V-‖y.2‖^2) - ‖y.1‖^2)
  have top : energy r y ≤ r*V := by unfold energy; dsimp at h; linarith only [h]
  rcases (show 0 ≤ energy r y by unfold energy; have := g.weight; positivity).eq_or_lt with e | e
  · have zero : ‖y.1‖^2 = 0 := by
      unfold energy at e
      linarith only [e, sq_nonneg ‖y.1‖, mul_nonneg g.weight.le (sq_nonneg ‖y.2‖)]
    rw [zero, zero_pow (by decide : 2 ≠ 0), mul_zero]
    dsimp at h
    exact mul_nonneg (sq_nonneg _) (by linarith only [zero, h])
  obtain ⟨unit, first, _⟩ := normal_facts g.weight.le e
  have up := g.upper _ _ unit
  rw [first, div_pow, ← mul_div_assoc] at up
  have aux : c*(‖y.1‖^2)^2 / energy r y ^ 2 ≤ r*V - energy r y := by
    linarith only [up, g.bounds.own_lower hy e]
  rw [show r*(V-‖y.2‖^2) - ‖y.1‖^2 = r*V - energy r y by unfold energy; ring, mul_comm ((r*V)^2)]
  exact ((div_le_iff₀ (pow_pos e 2)).mp aux).trans
    (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ e.le top 2) (sub_nonneg.mpr top))

/-- Even at equality there is no second contact. -/
theorem unique (hz : z ∈ pairs P) (win : r*V ≤ z.1 + r*z.2) : z = (0,V) := by
  have x : z.1 = 0 := by
    by_contra ne
    have h := (mul_pos g.loss (sq_pos_of_ne_zero ne)).trans_le (g.deficit hz)
    exact h.not_ge (mul_nonpos_of_nonneg_of_nonpos (sq_nonneg _) (by linarith only [win]))
  exact Prod.ext x ((g.bound.energy z hz).2.2.antisymm
    ((mul_le_mul_iff_right₀ g.weight).mp (by linarith only [x, win])))

/-- Every pair beating the pure point at w approaches it as w rises to r.
In particular take w equal to the pair's own quotient. -/
theorem tangent (hz : z ∈ pairs P) (hw : 0 < w)
    (other : z.2 < V) (win : w*(V-z.2) ≤ z.1) :
    c*w^2*(V-z.2) ≤ (r*V)^2*(r-w) ∧ c*w*z.1 ≤ (r*V)^2*(r-w) := by
  have pos := sub_pos.mpr other
  have hx := (mul_pos hw pos).trans_le win
  have d := g.deficit hz
  have right : c*w*z.1 ≤ (r*V)^2*(r-w) := by
    apply le_of_mul_le_mul_right _ pos
    linarith only [d, mul_le_mul_of_nonneg_left win (mul_pos g.loss hx).le,
      mul_le_mul_of_nonneg_left win (sq_nonneg (r*V))]
  exact ⟨le_trans (by linarith only [mul_le_mul_of_nonneg_left win (mul_pos g.loss hw).le])
    right, right⟩

private theorem trial_bound (hw : w ∈ Ioo (0 : ℝ) r) {t : ℝ} (ht : t ∈ Ioc (0 : ℝ) ρ) :
    w*((r-w)*V*t - C*t^2) ≤ r*(peak P w - w*V) := by
  have b : Bounds P w := ⟨hw.1.le, g.bounds.nonempty, g.bound.bdd w⟩
  have floor : w*V ≤ peak P w := le_csSup b.bounded ⟨(0,V), g.pure, zero_add _⟩
  obtain ⟨A, D, unit, first, trial⟩ := g.trial t ht
  have h := b.reweight hw.1 g.weight.le unit
  rw [first] at h
  linarith only [h, mul_le_mul_of_nonneg_left trial hw.1.le,
    mul_le_mul_of_nonneg_left floor (mul_pos (sub_pos.mpr hw.2) ht.1).le]

/-- Arbitrarily small normal tilts suffice to prove sharpness. -/
theorem threshold : MixingThreshold (pairs P) V r := by
  refine ⟨g.bound, ?_⟩
  intro u hu
  obtain ⟨w, low, high⟩ := exists_between hu.2
  have hw := hu.1.trans_lt low
  have s := mul_pos (sub_pos.mpr high) g.positive
  obtain ⟨t, ht, lt⟩ := exists_between (lt_min g.radius (div_pos s g.cost))
  have lower := g.trial_bound ⟨hw, high⟩ ⟨ht, (lt_min_iff.mp lt).1.le⟩
  have gain : 0 < (r-w)*V*t - C*t^2 := by
    linarith only [mul_lt_mul_of_pos_right ((lt_div_iff₀ g.cost).mp (lt_min_iff.mp lt).2) ht]
  have better := pos_of_mul_pos_right ((mul_pos hw gain).trans_le lower) g.weight.le
  by_contra! bad
  apply (sub_pos.mp better).not_ge
  refine csSup_le ⟨_, (0,V), g.pure, rfl⟩ ?_
  rintro _ ⟨z, hz, rfl⟩
  linarith only [bad z hz, mul_le_mul_of_nonneg_right low.le
    (sub_nonneg.mpr (g.bound.energy z hz).2.2)]

/-- Only normals that can still beat pure at w need the sharp loss.
A fixed gap β on the complement suffices once (r-w)V ≤ β. -/
theorem gap_upper {a : ℝ} (hw : w ∈ Ioo (0 : ℝ) r) (ha : 0 < a)
    (control : ∀ A D : ℂ, ‖A‖^2 + ‖D‖^2 = 1 →
      squared P r A D + a*(‖A‖^2)^2 ≤ r*V ∨ squared P r A D ≤ w*V) :
    4*w*a*(peak P w - w*V) ≤ r*((r-w)*V)^2 := by
  have m := mul_pos (mul_pos (show (0:ℝ) < 4 by norm_num) hw.1) ha
  rw [← le_div_iff₀' m, sub_le_iff_le_add]
  refine csSup_le ⟨_, (0,V), g.pure, rfl⟩ ?_
  rintro _ ⟨_, ⟨y, hy, rfl⟩, rfl⟩
  change energy w y ≤ _
  have mono : energy w y ≤ energy r y := by
    unfold energy
    exact add_le_add_right (mul_le_mul_of_nonneg_right hw.2.le (sq_nonneg _)) _
  rcases le_or_gt (energy r y) (w*V) with low | high
  · exact (mono.trans low).trans (le_add_of_nonneg_left
      (div_nonneg (mul_nonneg g.weight.le (sq_nonneg _)) m.le))
  have pos := (mul_pos hw.1 g.positive).trans high
  obtain ⟨unit, first, _⟩ := normal_facts g.weight.le pos
  have own := g.bounds.own_lower hy pos
  have loss := (control _ _ unit).resolve_right (high.trans_le own).not_ge
  let t := ‖(normal r y).1‖^2
  have h : energy r y + a*t^2 ≤ r*V := (add_le_add_left own _).trans loss
  have h₀ := (le_add_of_nonneg_right (mul_nonneg ha.le (sq_nonneg t))).trans h
  have paid : (r-w)*‖y.1‖^2 ≤ (r-w)*t*(r*V) := by
    have eq : ‖y.1‖^2 = t * energy r y := ((eq_div_iff pos.ne').mp first).symm
    rw [eq, ← mul_assoc]
    exact mul_le_mul_of_nonneg_left h₀ (mul_nonneg (sub_nonneg.mpr hw.2.le) (sq_nonneg _))
  have shift : r*energy w y = w*energy r y + (r-w)*‖y.1‖^2 := by unfold energy; ring
  rw [← sub_le_iff_le_add, le_div_iff₀' m]
  apply le_of_mul_le_mul_left _ g.weight
  have inequality : r*(energy w y-w*V) ≤ r*(r-w)*V*t - w*a*t^2 := by
    linarith only [shift, paid, mul_le_mul_of_nonneg_left h hw.1.le]
  linarith only [mul_le_mul_of_nonneg_left inequality m.le,
    sq_nonneg (2*w*a*t-r*(r-w)*V)]

/-- Two-sided cost of confusing pure second output with optimal output. -/
theorem gap (hw : w ∈ Ioo (0 : ℝ) r) (small : (r-w)*V ≤ 2*C*ρ) :
    w*((r-w)*V)^2 ≤ 4*r*C*(peak P w - w*V) ∧
    4*w*c*(peak P w - w*V) ≤ r*((r-w)*V)^2 := by
  have den : 0 < 2*C := mul_pos zero_lt_two g.cost
  let t := (r-w)*V / (2*C)
  have ht : t ∈ Ioc (0 : ℝ) ρ := ⟨div_pos (mul_pos (sub_pos.mpr hw.2) g.positive) den,
    (div_le_iff₀ den).mpr (by linarith only [small])⟩
  have eq : (r-w)*V = 2*C*t := (mul_div_cancel₀ _ den.ne').symm
  constructor
  · have h := g.trial_bound hw ht
    rw [eq] at h ⊢
    linarith only [mul_le_mul_of_nonneg_left h g.cost.le]
  exact g.gap_upper hw g.loss (fun A D unit => Or.inl (g.upper A D unit))

/-- Locate the first *measured energy* without reconstructing a normal
or assuming attainment. The width records both curvature mismatch and
the value tolerance. -/
theorem first_energy {δ : ℝ} (hw : w ∈ Ioo (0:ℝ) r) (small : (r-w)*V ≤ 2*C*ρ)
    (hz : z ∈ pairs P) (near : peak P w - δ ≤ z.1 + w*z.2) :
    C*(2*w*c*z.1 - (r-w)*(r*V)^2)^2 ≤
      (r*V)^2 * ((C*r^2 - c*w^2)*((r-w)*V)^2 + 4*r*w*c*C*δ) := by
  have hw' := hw.1
  have hr := g.weight
  have hc := g.loss
  have hC := g.cost
  have revenue : w*c*z.1^2 ≤
      (r*V)^2*((r-w)*z.1 - r*(peak P w - w*V - δ)) := by
    linarith only [mul_le_mul_of_nonneg_left (g.deficit hz) hw'.le,
      mul_le_mul_of_nonneg_left near (show 0 ≤ r*(r*V)^2 by positivity)]
  linarith only [mul_le_mul_of_nonneg_left revenue (show 0 ≤ 4*w*c*C by positivity),
    mul_le_mul_of_nonneg_left (g.gap hw small).1 (show 0 ≤ w*c*(r*V)^2 by positivity)]

/-- A sufficiently accurate measured near winner is mixed. -/
theorem mixed {δ : ℝ} (hw : w ∈ Ioo (0 : ℝ) r) (small : (r-w)*V ≤ 2*C*ρ)
    (nearby : (r-w)*V ≤ c) (hz : z ∈ pairs P)
    (near : peak P w - δ ≤ z.1 + w*z.2) (precise : 4*r*C*δ < w*((r-w)*V)^2) :
    0 < z.1 ∧ 0 < z.2 := by
  have margin := lt_of_mul_lt_mul_left (precise.trans_le (g.gap hw small).1)
    (mul_nonneg (mul_nonneg (by norm_num) g.weight.le) g.cost.le)
  have win : w*V < z.1 + w*z.2 := by linarith only [near, margin]
  have x : 0 < z.1 := by
    linarith only [win, mul_le_mul_of_nonneg_left (g.bound.energy z hz).2.2 hw.1.le]
  refine ⟨x, lt_of_le_of_ne (g.bound.energy z hz).2.1 ?_⟩
  intro zero
  obtain ⟨y, hy, rfl⟩ := hz
  change 0 = ‖y.2‖^2 at zero
  change 0 < ‖y.1‖^2 at x
  have eq : energy r y = ‖y.1‖^2 := by simp only [energy, ← zero, mul_zero, add_zero]
  have pos := x.trans_eq eq.symm
  obtain ⟨unit, first, _⟩ := normal_facts g.weight.le pos
  have up := g.upper _ _ unit
  rw [first, eq, div_self x.ne', one_pow, mul_one] at up
  dsimp at win
  rw [← zero] at win
  linarith only [nearby, up, win, g.bounds.own_lower hy pos, eq]

end SwitchCertificate

/-- The leading radial loss is d t² with a relative correction at most t. -/
theorem SwitchCertificate.of_transverse {F : ℝ → ℝ} {d B h β : ℝ}
    (b : Bounds P r) (pure : (0,V) ∈ pairs P) (hv : 0 < V) (hr : 0 < r)
    (scale : 0 < h) (margin : 0 < β) (law : TransverseLaw F d 0 B ρ)
    (upper : ∀ A D : ℂ, ‖A‖^2 + ‖D‖^2 = 1 → ‖A‖^2 ≤ ρ →
      squared P r A D ≤ r*V + h*(F (‖A‖^2) - F 0))
    (away : ∀ A D : ℂ, ‖A‖^2 + ‖D‖^2 = 1 → ρ < ‖A‖^2 →
      squared P r A D + β ≤ r*V)
    (trial : ∀ t ∈ Ioc (0 : ℝ) ρ, ∃ A D : ℂ, ‖A‖^2 + ‖D‖^2 = 1 ∧
      ‖A‖^2 = t ∧ r*V + h*(F t - F 0) ≤ squared P r A D) :
    SwitchCertificate P V r (min (h*(d-B)) β) (h*(d+B+d*ρ)) ρ := by
  have hd := law.drive
  have hb := law.error.1
  have hp := law.chart.1
  refine ⟨b, pure, hv, hr, lt_min (mul_pos scale (sub_pos.mpr law.error.2)) margin,
    by positivity, hp, ?_, ?_⟩
  · intro A D unit
    let t := ‖A‖^2
    have ht : 0 ≤ t := sq_nonneg _
    have hi : t ≤ 1 := by unfold t; linarith only [unit, sq_nonneg ‖D‖]
    rcases le_or_gt t ρ with inside | outside
    · have loss : F t - F 0 ≤ -(d-B)*t^2 := by
        have gap : t ≤ 2*(1-√(1-t)) := by
          linarith only [sq_nonneg (1-√(1-t)), sq_sqrt (sub_nonneg.mpr hi)]
        linarith only [(abs_le.mp (law.atZero t ⟨ht, inside⟩)).2,
          mul_le_mul_of_nonneg_left gap (mul_nonneg hd.le ht)]
      linarith only [upper A D unit inside, mul_le_mul_of_nonneg_left loss scale.le,
        mul_le_mul_of_nonneg_right (min_le_left (h*(d-B)) β) (sq_nonneg t)]
    have small : t^2 ≤ 1 := by simpa using pow_le_pow_left₀ ht hi 2
    exact (add_le_add_right (mul_le_of_le_one_right (le_min
      (mul_pos scale (sub_pos.mpr law.error.2)).le margin.le) small |>.trans
      (min_le_right _ _)) _).trans (away A D unit outside)
  · intro t ht
    obtain ⟨A, D, unit, eq, low⟩ := trial t ht
    refine ⟨A, D, unit, eq, le_trans ?_ low⟩
    have hi := ht.2.trans law.chart.2
    have x : √(1-t) ≤ 1 := (sqrt_le_left zero_le_one).mpr (by linarith only [ht.1])
    have y : 1-√(1-t) ≤ t := by
      linarith only [sq_sqrt (sub_nonneg.mpr hi), mul_le_mul_of_nonneg_left x (sqrt_nonneg (1-t))]
    have gap : 2*(1-√(1-t)) ≤ t + ρ*t := by
      linarith only [sq_sqrt (sub_nonneg.mpr hi),
        pow_le_pow_left₀ (sub_nonneg.mpr x) y 2, mul_le_mul_of_nonneg_right ht.2 ht.1.le]
    have lower : -(d+B+d*ρ)*t^2 ≤ F t - F 0 := by
      linarith only [(abs_le.mp (law.atZero t ⟨ht.1.le, ht.2⟩)).1,
        mul_le_mul_of_nonneg_left gap (mul_pos hd ht.1).le]
    linarith only [mul_le_mul_of_nonneg_left lower scale.le]

/-- A positive extremal quotient forces positive first energy.
A mixed tie requires a separate lower bound on second energy. -/
theorem MixingThreshold.mixed_tie_iff {E : Set (ℝ × ℝ)} (m : MixingThreshold E V r)
    (hr : 0 < r) (hz : z ∈ E) :
    (0 < z.1 ∧ 0 < z.2 ∧ z.1 + r*z.2 = sSup (weighted E r)) ↔
      z.2 ∈ Ioo (0:ℝ) V ∧ z.1 / (V-z.2) = r := by
  constructor
  · rintro ⟨pos, h, eq⟩
    have ne : z ≠ (0,V) := fun e => pos.ne' (congrArg Prod.fst e)
    obtain ⟨lt, slope⟩ := (m.tie_iff hz ne).mp eq
    exact ⟨⟨h, lt⟩, slope⟩
  · rintro ⟨⟨h, lt⟩, slope⟩
    have ne : z ≠ (0,V) := fun e => lt.ne (congrArg Prod.snd e)
    have pos := mul_pos hr (sub_pos.mpr lt)
    rw [← (div_eq_iff (sub_pos.mpr lt).ne').mp slope] at pos
    exact ⟨pos, h, (m.tie_iff hz ne).mpr ⟨lt, slope⟩⟩

theorem two_pure_contacts :
    let E : Set (ℝ × ℝ) := {(0,1), (1,0)}
    MixingThreshold E 1 1 ∧ (1:ℝ) / (1-0) = sSup (slopes E 1) ∧
      ∀ z ∈ E, z.1*z.2 = 0 := by
  intro E
  have m : MixingThreshold E 1 1 := by
    refine ⟨⟨by simp [E], ?_, zero_le_one, ?_⟩, ?_⟩
    · norm_num [E]
    · norm_num [E]
    · intro u hu
      exact ⟨(1,0), by simp [E], by simpa using hu.2⟩
  refine ⟨m, ?_, ?_⟩
  · norm_num
    exact le_antisymm (m.least m.toPureBound.threshold.toPureBound)
      (m.toPureBound.threshold.least m.toPureBound)
  · simp [E]

/-- A smooth detector arc with cubic contact at pure. -/
def flatArc : Set (ℝ × ℝ) :=
  (fun t : ℝ => (t-t^3, 1-t)) '' Icc (0 : ℝ) 1

/-- Tangent-only contact does not force quadratic decay of the gap.
At weight 1-3s² the exact gap above pure is 2s³. -/
theorem flat_contact :
    MixingThreshold flatArc 1 1 ∧
    (∀ z ∈ flatArc, 1 ≤ z.1 + z.2 → z = (0,1)) ∧
    (∀ s ∈ Icc (0 : ℝ) 1,
      sSup (weighted flatArc (1-3*s^2)) = 1-3*s^2 + 2*s^3) ∧
    (∀ M δ : ℝ, 0 < δ → ∃ w ∈ Ioo (1-δ) 1,
      M*(1-w)^2 < sSup (weighted flatArc w) - w) := by
  have peak_eq (s : ℝ) (hs : s ∈ Icc (0 : ℝ) 1) :
      sSup (weighted flatArc (1-3*s^2)) = 1-3*s^2 + 2*s^3 := by
    apply IsGreatest.csSup_eq
    refine ⟨⟨_, ⟨s, hs, rfl⟩, by dsimp; ring⟩, ?_⟩
    rintro _ ⟨_, ⟨t, ht, rfl⟩, rfl⟩
    dsimp
    linarith only [mul_nonneg (sq_nonneg (t-s)) (add_nonneg ht.1 (two_mul s ▸
      add_nonneg hs.1 hs.1 : 0 ≤ 2*s))]
  refine ⟨⟨⟨⟨0, ⟨le_rfl, zero_le_one⟩, by norm_num⟩, ?_, zero_le_one, ?_⟩, ?_⟩,
    ?_, peak_eq, ?_⟩
  · rintro _ ⟨t, ht, rfl⟩
    have h : t^3 ≤ t := by simpa using pow_le_pow_of_le_one ht.1 ht.2 (by decide : 1 ≤ 3)
    exact ⟨sub_nonneg.mpr h, sub_nonneg.mpr ht.2, sub_le_self _ ht.1⟩
  · rintro _ ⟨t, ht, rfl⟩
    dsimp
    linarith only [pow_nonneg ht.1 3]
  · rintro u ⟨hu, lt⟩
    have h : 0 < 1-u := sub_pos.mpr lt
    refine ⟨_, ⟨(1-u)/2, ⟨by linarith, by linarith⟩, rfl⟩, ?_⟩
    dsimp
    linarith only [mul_pos (pow_pos h 2) (show 0 < 3+u by linarith)]
  · rintro _ ⟨t, ht, rfl⟩ hit
    dsimp at hit
    have zero : t = 0 := ht.1.antisymm' (le_of_not_gt fun hp =>
      (pow_pos hp 3).not_ge (by linarith only [hit]))
    simp [zero]
  · intro M δ hδ
    have den : 0 < 9*(|M|+1) := by positivity
    obtain ⟨s, hs, h⟩ := exists_between (lt_min zero_lt_one
      (lt_min (show 0 < δ/3 by positivity) (div_pos zero_lt_one den)))
    obtain ⟨small, rest⟩ := lt_min_iff.mp h
    obtain ⟨close, error⟩ := lt_min_iff.mp rest
    refine ⟨1-3*s^2, ⟨by nlinarith only [mul_lt_mul_of_pos_left small hs, close],
      by linarith only [pow_pos hs 2]⟩, ?_⟩
    rw [peak_eq s ⟨hs.le, small.le⟩]
    have low : 9*M*s < 2 := by
      linarith only [(lt_div_iff₀ den).mp error, mul_le_mul_of_nonneg_right
        (le_abs_self M) hs.le, hs]
    linarith only [mul_lt_mul_of_pos_right low (pow_pos hs 3)]

end
end Navier.Shear.Nonlinear.Crossover

/-- info: 'Navier.Shear.Nonlinear.Crossover.Support.Bounds.reweight' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Shear.Nonlinear.Crossover.Support.Bounds.reweight

/-- info: 'Navier.Shear.Nonlinear.Crossover.SwitchCertificate.bound' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Shear.Nonlinear.Crossover.SwitchCertificate.bound

/-- info: 'Navier.Shear.Nonlinear.Crossover.SwitchCertificate.deficit' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Shear.Nonlinear.Crossover.SwitchCertificate.deficit

/-- info: 'Navier.Shear.Nonlinear.Crossover.SwitchCertificate.unique' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Shear.Nonlinear.Crossover.SwitchCertificate.unique

/-- info: 'Navier.Shear.Nonlinear.Crossover.SwitchCertificate.tangent' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Shear.Nonlinear.Crossover.SwitchCertificate.tangent

/-- info: 'Navier.Shear.Nonlinear.Crossover.SwitchCertificate.threshold' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Shear.Nonlinear.Crossover.SwitchCertificate.threshold

/-- info: 'Navier.Shear.Nonlinear.Crossover.SwitchCertificate.gap_upper' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Shear.Nonlinear.Crossover.SwitchCertificate.gap_upper

/-- info: 'Navier.Shear.Nonlinear.Crossover.SwitchCertificate.gap' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Shear.Nonlinear.Crossover.SwitchCertificate.gap

/-- info: 'Navier.Shear.Nonlinear.Crossover.SwitchCertificate.mixed' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Shear.Nonlinear.Crossover.SwitchCertificate.mixed

/-- info: 'Navier.Shear.Nonlinear.Crossover.SwitchCertificate.of_transverse' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Shear.Nonlinear.Crossover.SwitchCertificate.of_transverse

/-- info: 'Navier.Shear.Nonlinear.Crossover.flat_contact' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Shear.Nonlinear.Crossover.flat_contact

/-- info: 'Navier.Shear.Nonlinear.Crossover.MixingThreshold.mixed_tie_iff' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Shear.Nonlinear.Crossover.MixingThreshold.mixed_tie_iff

/-- info: 'Navier.Shear.Nonlinear.Crossover.two_pure_contacts' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Shear.Nonlinear.Crossover.two_pure_contacts

/-- info: 'Navier.Shear.Nonlinear.Crossover.SwitchCertificate.first_energy' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Shear.Nonlinear.Crossover.SwitchCertificate.first_energy
