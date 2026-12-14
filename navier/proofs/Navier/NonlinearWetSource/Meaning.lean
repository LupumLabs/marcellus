import Navier.NonlinearWetSource.NonlinearDecision
import Mathlib.Tactic

/-! The extracted Q48 acceptance test and its outward real operands. -/

namespace NavierNonlinearWetSource

open Aeneas Aeneas.Std Result WP

set_option autoImplicit false
set_option warningAsError true

private theorem scale_call : SCALE = ok 281474976710656#u64 := by
  unfold SCALE
  rfl

/-- The initial comparison makes the unsigned subtraction total. -/
theorem admit_eq (gain defect distance : U64) :
    admit gain defect distance = ok (decide (gain.val < 2 ^ 48 ∧
      defect.val ≤ 2 ^ 48 - gain.val ∧ distance.val ≤ 2 ^ 48)) := by
  by_cases lt : gain < 281474976710656#u64
  · have ltVal : gain.val < 2 ^ 48 := by scalar_tac
    obtain ⟨margin, called, marginVal, _⟩ := spec_imp_exists
      (U64.sub_spec (x := 281474976710656#u64) (y := gain) (by scalar_tac))
    have defLe : defect ≤ margin ↔ defect.val ≤ 2 ^ 48 - gain.val := by scalar_tac
    have distLe : distance ≤ 281474976710656#u64 ↔ distance.val ≤ 2 ^ 48 := by scalar_tac
    unfold admit
    rw [scale_call, bind_tc_ok, if_pos lt, called, bind_tc_ok]
    simp only [defLe, distLe, ltVal, true_and]
    by_cases h : defect.val ≤ 2 ^ 48 - gain.val <;> simp only [h, if_true, if_false, true_and, false_and, decide_false]
  · have ltVal : ¬ gain.val < 2 ^ 48 := by scalar_tac
    simp only [admit, scale_call, bind_tc_ok, if_neg lt, ltVal, false_and, decide_false]

noncomputable section

/-- The values actually compared by the native gate. -/
def q48 (word : U64) : ℝ := (word.val : ℝ) / 2 ^ 48

/-- The native arbitrary-precision ceiling conversion is an operand match.
Given that integer, its decoded word encloses the original real value. -/
theorem q48_upper_of_ceil (word : U64) (x : ℝ)
    (rounded : (word.val : ℤ) = ⌈x * 2 ^ 48⌉) : x ≤ q48 word := by
  apply (le_div_iff₀ (by norm_num : (0 : ℝ) < 2 ^ 48)).2
  calc
    x * 2 ^ 48 ≤ (⌈x * 2 ^ 48⌉ : ℝ) := Int.le_ceil _
    _ = (word.val : ℝ) := by exact_mod_cast rounded.symm

/-- The defect margin and the later candidate's membership are separate
consequences of a successfully executed check, in the same radius. -/
theorem admit_sound {gain defect distance : U64} {theta beta delta R : ℝ}
    (radius : 0 < R) (gainUpper : theta ≤ q48 gain)
    (defectUpper : beta / R ≤ q48 defect) (distanceUpper : delta / R ≤ q48 distance)
    (called : admit gain defect distance = ok true) :
    theta < 1 ∧ beta ≤ (1 - theta) * R ∧ delta ≤ R := by
  rw [admit_eq, Result.ok.injEq, decide_eq_true_eq] at called
  obtain ⟨lt, margin, inside⟩ := called
  have cap : gain.val + defect.val ≤ 2 ^ 48 := by omega
  have gainVal : (gain.val : ℝ) < 2 ^ 48 := by exact_mod_cast lt
  have distVal : (distance.val : ℝ) ≤ 2 ^ 48 := by exact_mod_cast inside
  have sumVal : (gain.val : ℝ) + (defect.val : ℝ) ≤ 2 ^ 48 := by exact_mod_cast cap
  have scale : (0 : ℝ) < 2 ^ 48 := by norm_num
  have gainLt : q48 gain < 1 := by unfold q48; exact (div_lt_one scale).mpr gainVal
  have deficit : q48 defect ≤ 1 - q48 gain := by
    unfold q48
    rw [le_sub_iff_add_le, ← add_div]
    exact (div_le_one scale).mpr (by linarith only [sumVal])
  have insideBall : q48 distance ≤ 1 := by unfold q48; exact (div_le_one scale).mpr distVal
  refine ⟨gainUpper.trans_lt gainLt, (div_le_iff₀ radius).mp
      (defectUpper.trans (deficit.trans (sub_le_sub_left gainUpper 1))), ?_⟩
  simpa only [one_mul] using (div_le_iff₀ radius).mp (distanceUpper.trans insideBall)

end
end NavierNonlinearWetSource
