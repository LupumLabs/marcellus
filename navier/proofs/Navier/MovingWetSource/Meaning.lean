import Navier.MovingWetSource.MovingDecision
import Navier.NonlinearWetSource.Meaning

/-! The extracted Q48 gain and defect check for the two moving wet stages. -/

namespace NavierMovingWetSource

open Aeneas Aeneas.Std Result WP
open NavierNonlinearWetSource (q48)

set_option autoImplicit false
set_option warningAsError true

private theorem scale_call : SCALE = ok 281474976710656#u64 := by
  unfold SCALE
  rfl

/-- The two guards make all subtractions total. The gain is strict and
the self-map test allows equality. -/
theorem admit_eq (center variation defect : U64) :
    admit center variation defect = ok (decide (center.val + variation.val < 2 ^ 48 ∧
      center.val + variation.val + defect.val ≤ 2 ^ 48)) := by
  by_cases lt : center < 281474976710656#u64
  · have centerLt : center.val < 2 ^ 48 := by scalar_tac
    obtain ⟨margin, first, marginVal, _⟩ := spec_imp_exists
      (U64.sub_spec (x := 281474976710656#u64) (y := center) (by scalar_tac))
    by_cases varLt : variation < margin
    · obtain ⟨rest, second, restVal, _⟩ := spec_imp_exists
        (U64.sub_spec (x := margin) (y := variation) (by scalar_tac))
      have gains : center.val + variation.val < 2 ^ 48 := by scalar_tac
      have invariant : defect ≤ rest ↔ center.val + variation.val + defect.val ≤ 2 ^ 48 := by scalar_tac
      simp only [admit, scale_call, bind_tc_ok, if_pos lt, first, if_pos varLt, second, gains, true_and,
        invariant]
    · have gains : ¬ center.val + variation.val < 2 ^ 48 := by scalar_tac
      simp only [admit, scale_call, bind_tc_ok, if_pos lt, first, if_neg varLt, gains, false_and,
        decide_false]
  · have gains : ¬ center.val + variation.val < 2 ^ 48 := by scalar_tac
    simp only [admit, scale_call, bind_tc_ok, if_neg lt, gains, false_and, decide_false]

/-- A successful call checks the two real inequalities when the three
decoded words enclose the corresponding operands in the same coordinates. -/
theorem admit_sound {center variation defect : U64} {mu delta beta r : ℝ}
    (radius : 0 < r) (centerUpper : mu ≤ q48 center) (variationUpper : delta ≤ q48 variation)
    (defectUpper : beta / r ≤ q48 defect) (accepted : admit center variation defect = ok true) :
    mu + delta < 1 ∧ beta ≤ (1 - (mu + delta)) * r := by
  rw [admit_eq, Result.ok.injEq, decide_eq_true_eq] at accepted
  obtain ⟨strict, margin⟩ := accepted
  have strictReal : (center.val : ℝ) + (variation.val : ℝ) < 2 ^ 48 := by exact_mod_cast strict
  have marginReal : (center.val : ℝ) + (variation.val : ℝ) + (defect.val : ℝ) ≤ 2 ^ 48 := by
    exact_mod_cast margin
  have scale : (0 : ℝ) < 2 ^ 48 := by norm_num
  have qLt : q48 center + q48 variation < 1 := by
    unfold q48
    rw [← add_div]
    exact (div_lt_one scale).mpr strictReal
  have qMargin : q48 defect ≤ 1 - (q48 center + q48 variation) := by
    unfold q48
    rw [le_sub_iff_add_le, ← add_div, ← add_div]
    apply (div_le_one scale).mpr
    linarith only [marginReal]
  have qUpper := add_le_add centerUpper variationUpper
  exact ⟨qUpper.trans_lt qLt,
    (div_le_iff₀ radius).mp (defectUpper.trans (qMargin.trans (sub_le_sub_left qUpper 1)))⟩

end NavierMovingWetSource
