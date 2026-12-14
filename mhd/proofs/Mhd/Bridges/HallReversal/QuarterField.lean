import Mhd.Bridges.HallReversal.Field
import Mhd.Bridges.HallReversal.Quarter
import Mhd.Hall.Reversal.Terminal
import Mhd.Hall.Reversal.Variation

/-! From the captured quarter-turn calculation to the microscopic norm deficit. -/

namespace Mhd.HallReversal.Check

open Mhd.Generated.HallReversal
open Aeneas Aeneas.Std Result

variable {X : Type*} [NormedAddCommGroup X] [InnerProductSpace ℂ X]
  {o : IncidentOrbit} {c : ColumnSquares} {b : QuarterBound}

noncomputable def trajectory (o : IncidentOrbit) (ω : ℝ) : ℝ → PairState :=
  match o with
  | .Abrupt => abruptState ω
  | .Critical => criticalState ω

noncomputable def damping (o : IncidentOrbit) (ω : ℝ) : ℝ :=
  match o with
  | .Abrupt => 0
  | .Critical => 2 * ω

def Covers (c : ColumnSquares) (D : PairState →L[ℂ] X) : Prop :=
  (c.scale.val : ℝ) * ‖D !₂[1, 0]‖ ^ 2 ≤ c.visible.val ∧
  (c.scale.val : ℝ) * ‖D !₂[0, 1]‖ ^ 2 ≤ c.companion.val

theorem Encloses.covers {g : LiftGram} {D : PairState →L[ℂ] X} (h : Encloses g D) :
    Covers ⟨g.scale, g.visible, g.companion⟩ D := ⟨h.visible, h.companion⟩

private theorem rounded_of_run (run : quarter_turn o c = ok (.Ok b)) :
    0 < c.scale.val ∧ Rounded o c b := by
  have h := quarter_turn_spec o c
  split_ifs at h with hs <;> simp [run] at h
  exact ⟨Nat.pos_of_ne_zero hs, h⟩

private theorem covered {s p : U32} {r : U64} {x : ℝ}
    (hs : 0 < s.val) (run : column_radius p s = ok r) (cov : (s.val : ℝ) * x ^ 2 ≤ p.val) :
    x ≤ (r.val : ℝ) / 1000000 := by
  obtain ⟨u, eu, _, h, _⟩ := column_radius_spec p s hs
  rw [run] at eu
  cases eu
  have hh : (p.val : ℝ) * 1000000000000 ≤ (r.val : ℝ) ^ 2 * s.val := by exact_mod_cast h
  apply le_of_sq_le_sq _ (by positivity)
  apply le_of_mul_le_mul_left _ (show 0 < (s.val : ℝ) by exact_mod_cast hs)
  linarith only [cov, hh]

/-- One certificate covers all intermediate fields for the specified incident state. -/
theorem quarter_field (run : quarter_turn o c = ok (.Ok b)) (F : ContractiveFlow X)
    (E J : PairState →L[ℂ] X) (cols : Covers c (J - E))
    {ω t : ℝ} (hω : 0 < ω) (ht : 0 ≤ t) (hp : ω * t ≤ Real.pi / 2)
    (u : GeneratorAt F E J (companionGenerator ω (damping o ω) 0) !₂[1, 0])
    (v : GeneratorAt F E J (companionGenerator ω (damping o ω) 0) !₂[0, 1]) :
    ‖F.S t (E (trajectory o ω 0)) - E (trajectory o ω t)‖ ≤
      (b.field.val : ℝ) / 1000000000 := by
  obtain ⟨hs, hb⟩ := rounded_of_run run
  obtain ⟨a, d, ea, ed, ef⟩ := hb.charge
  have ha := covered hs ea cols.1
  have hd := covered hs ed cols.2
  rw [ef]
  cases o <;> simp only [weight] <;> push_cast
  · apply (F.abrupt_field_error E J ha hd (on_pair u v) hω ht hp).trans
    linarith
  · apply (F.critical_field_error E J ha hd (on_pair u v) hω ht).trans
    linarith only [mul_le_mul_of_nonneg_right exp_neg_one_le (Nat.cast_nonneg (α := ℝ) d.val)]

private theorem endpoints (h : Rounded o c b) :
    (b.lower.val : ℝ) / 1000000000000000000 =
      1 - min 1 ((normHi o : ℝ) / 1000000000 + b.field.val / 1000000000) ^ 2 ∧
    (b.upper.val : ℝ) / 1000000000000000000 =
      1 - max 0 ((normLo o : ℝ) / 1000000000 - b.field.val / 1000000000) ^ 2 := by
  have hi : min 1000000000 (normHi o + b.field.val) ≤ 1000000000 := min_le_left _ _
  have lo : normLo o - b.field.val ≤ 1000000000 :=
    (Nat.sub_le _ _).trans (by cases o <;> decide)
  rw [h.lower, h.upper, Nat.cast_sub (Nat.pow_le_pow_left hi 2),
    Nat.cast_sub (Nat.pow_le_pow_left lo 2)]
  constructor
  · rcases le_total 1000000000 (normHi o + b.field.val) with he | he
    · rw [min_eq_left he]
      have : (1000000000 : ℝ) ≤ normHi o + (b.field.val : ℝ) := by exact_mod_cast he
      rw [min_eq_left (by linarith)]
      norm_num
    · rw [min_eq_right he]
      have : (normHi o : ℝ) + b.field.val ≤ 1000000000 := by exact_mod_cast he
      rw [min_eq_right (by linarith)]
      push_cast
      ring
  · rcases le_total (normLo o) b.field.val with he | he
    · have : (normLo o : ℝ) ≤ b.field.val := by exact_mod_cast he
      rw [Nat.sub_eq_zero_of_le he, max_eq_left (by linarith)]
      norm_num
    · have : (b.field.val : ℝ) ≤ normLo o := by exact_mod_cast he
      rw [Nat.cast_pow, Nat.cast_pow, Nat.cast_sub he, max_eq_right (by linarith)]
      push_cast
      ring

/-- The microscopic norm deficit is physical dissipation under an energy identity. -/
theorem quarter_loss (run : quarter_turn o c = ok (.Ok b)) (F : ContractiveFlow X)
    (E : PairState →ₗᵢ[ℂ] X) (J : PairState →L[ℂ] X)
    (cols : Covers c (J - E.toContinuousLinearMap))
    {ω t : ℝ} (hω : 0 < ω) (ht : 0 ≤ t) (hp : ω * t = Real.pi / 2)
    (u : GeneratorAt F E.toContinuousLinearMap J (companionGenerator ω (damping o ω) 0) !₂[1, 0])
    (v : GeneratorAt F E.toContinuousLinearMap J (companionGenerator ω (damping o ω) 0) !₂[0, 1]) :
    (b.lower.val : ℝ) / 1000000000000000000 ≤ 1 - ‖F.S t (E (trajectory o ω 0))‖ ^ 2 ∧
    1 - ‖F.S t (E (trajectory o ω 0))‖ ^ 2 ≤ (b.upper.val : ℝ) / 1000000000000000000 := by
  obtain ⟨lower, upper⟩ := endpoints (rounded_of_run run).2
  rw [lower, upper]
  have init : ‖E (trajectory o ω 0)‖ = 1 := by
    rw [E.norm_map]
    cases o
    · exact abruptState_norm _ _
    · exact criticalState_norm_zero _
  have refNorm : (normLo o : ℝ) / 1000000000 ≤ ‖E (trajectory o ω t)‖ ∧
      ‖E (trajectory o ω t)‖ ≤ (normHi o : ℝ) / 1000000000 := by
    rw [E.norm_map]
    cases o
    · norm_num [trajectory, normLo, normHi, abruptState_norm]
    · obtain ⟨hl, hu⟩ := criticalState_norm_quarter hp
      norm_num [trajectory, normLo, normHi]
      constructor <;> linarith
  exact terminal_loss_bounds ((F.contract ht _).trans_eq init) refNorm.1 refNorm.2
    (quarter_field run F E.toContinuousLinearMap J cols hω ht hp.le u v)

end Mhd.HallReversal.Check
