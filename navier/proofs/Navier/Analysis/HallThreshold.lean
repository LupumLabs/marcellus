import Navier.Analysis.HallNecessity441
import Navier.Analysis.HallRate
import Navier.Analysis.HallStencil442

/-!
# A finite interval of exact physical Hall radii

Use one signed rule for exclusion at the upper rate and one strict
construction at the lower rate. They need not have the same support.
The conclusion separates weak feasibility anywhere under a budget
from strict feasibility at the budget itself.
-/

namespace Navier.Analysis.Hall.Threshold

open Finset Frontier Necessity Stencil Real

set_option autoImplicit false
noncomputable section

/-- The comparison is division-free in the surplus W − 6. -/
def Obstruction (S : Finset ℕ) (cap : ℝ) : Prop :=
  let w := knots S (fun i => sample i ^ 2)
  32 * cap ^ 2 * max (variation S w - 6) 0 <
    75 * ∑ i ∈ S, max (w i) 0 * (1 / (sample i ^ 2) ^ 2)

variable {S : Finset ℕ} {l cap budget : ℝ} {R : ℕ}

theorem Obstruction.exclude (h : Obstruction S cap) (sub : S ⊆ Icc 1 300)
    (size : S.card = 222) (radius : R < 442) (hl : 0 < l) (le : l ≤ cap)
    {A : Law 1200} (support : Supported A R) (weak : Weak l A) : False := by
  let w := knots S (fun i => sample i ^ 2)
  have rule : Reproduces S (fun i => sample i ^ 2) w (R / 2 + 1) :=
    fun p deg => knots_reproduce (sample_inj sub) (d := 221) size p (by omega)
  have bound := physical_rule_bound (θ := fun i : ℕ => i * π / 600)
    (by decide) hl support weak (fun i hi => (sample_pos (sub hi)).ne')
    (fun i _ => ⟨i, by push_cast; ring⟩) rule
  have upper : 32 * l ^ 2 * (variation S w - 6) ≤ 32 * cap ^ 2 * max (variation S w - 6) 0 :=
    (mul_le_mul_of_nonneg_left (le_max_left _ _) (by positivity)).trans
      (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hl.le le 2)
        (by norm_num)) (le_max_right _ _))
  exact (not_lt_of_ge (bound.trans upper)) h

def Exact (budget : ℝ) (radius : ℕ) : Prop :=
  ∀ R : ℕ,
    ((∃ l : ℝ, 0 < l ∧ l ≤ budget ∧ ∃ A : Law 1200, Supported A R ∧ Weak l A) ↔ radius ≤ R) ∧
    ((∃ A : Law 1200, Supported A R ∧ Strict budget A) ↔ radius ≤ R)

theorem exact_radius (sub : S ⊆ Icc 1 300) (size : S.card = 222)
    (lower : Obstruction S cap) (hl : 0 < l)
    (upper : Hall.Radius.Realized (Icc 1 300) sample l 221)
    (range : budget ∈ Set.Icc l cap) : Exact budget 442 := by
  obtain ⟨A, support, strict⟩ := strict_of_realized (by decide : 2 ∣ 1200)
    (by decide : 0 < 221) positive_speed_1200 upper
  intro R
  have necessary {p : ℝ} (pos : 0 < p) (le : p ≤ budget)
      {B : Law 1200} (sup : Supported B R) (weak : Weak p B) : 442 ≤ R :=
    le_of_not_gt fun lt => lower.exclude sub size lt pos (le.trans range.2) sup weak
  have sufficient (le : 442 ≤ R) : ∃ B : Law 1200, Supported B R ∧ Strict budget B :=
    ⟨_, fun i j far => support.rescale (l / budget) i j (le.trans_lt far),
      strict.raise hl range.1⟩
  have pos := hl.trans_le range.1
  constructor
  · constructor
    · rintro ⟨_, hp, le, _, sup, weak⟩
      exact necessary hp le sup weak
    · intro le
      obtain ⟨B, sup, good⟩ := sufficient le
      exact ⟨budget, pos, le_rfl, B, sup, weak_of_strict good⟩
  · refine ⟨?_, sufficient⟩
    rintro ⟨_, sup, good⟩
    exact necessary pos le_rfl sup (weak_of_strict good)

end
end Navier.Analysis.Hall.Threshold

/-- info: 'Navier.Analysis.Hall.Threshold.Obstruction.exclude' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Analysis.Hall.Threshold.Obstruction.exclude

/-- info: 'Navier.Analysis.Hall.Threshold.exact_radius' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Analysis.Hall.Threshold.exact_radius
