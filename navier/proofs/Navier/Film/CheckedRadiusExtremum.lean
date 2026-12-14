import Navier.Film.CheckedRadiusBound
import Navier.Film.CheckedRadiusControl
import Mathlib.Order.Bounds.Defs

/-! The exact native maximum at two merge credits. -/

open Aeneas Aeneas.Std NavierFilmSource
open Navier.SourceProofs.Film.Coalescence
open Navier.SourceProofs.Film.CheckedRadiusBound

namespace Navier.SourceProofs.Film.CheckedRadiusExtremum

/-- A sorted positive-volume input has at least `count` runs when that many accepted samples
have a rejecting radius between successive samples. Incoming work is zero. -/
def HasAtLeastRuns (count : ℕ) : Prop :=
  ∃ (N : Usize) (input : Drops N), N.val ≤ 64 ∧ input.val.Pairwise Sort.SlotLE ∧
    (∀ (i : Fin N.val) (drop : film.Drop), slot input i.val = some drop → 0 < drop.volume_nl.val) ∧
    ∃ sample : Fin count → U16,
      (∀ i, accepts input (sample i) 2#u32 0#u32 0#u32 = true) ∧
      ∀ i j : Fin count, j.val = i.val + 1 → ∃ r : U16,
        (sample i).val < r.val ∧ r.val < (sample j).val ∧ accepts input r 2#u32 0#u32 0#u32 = false

private def sample : Fin 6 → U16 := ![0#u16, 88#u16, 146#u16, 148#u16, 150#u16, 152#u16]

private def separator : Fin 6 → U16 := ![86#u16, 89#u16, 147#u16, 149#u16, 151#u16, 153#u16]

private abbrev inRanges (r : U16) : Prop :=
  r.val < 86 ∨ r.val = 88 ∨ r.val = 146 ∨ r.val = 148 ∨ r.val = 150 ∨ r.val = 152

open CheckedRadiusControl in
theorem attains_six : HasAtLeastRuns 6 := by
  have label (r : U16) : accepts input r 2#u32 0#u32 0#u32 = true ↔ inRanges r :=
    (accepts_eq_true_iff input r 2#u32 0#u32 0#u32).trans (evaluate_succeeds_iff r)
  have inside : ∀ i, inRanges (sample i) := by decide +kernel
  have outside : ∀ i, ¬ inRanges (separator i) := by decide +kernel
  have between : ∀ i j : Fin 6, j.val = i.val + 1 →
      (sample i).val < (separator i).val ∧ (separator i).val < (sample j).val := by decide +kernel
  refine ⟨9#usize, CheckedRadiusControl.input, by decide, CheckedRadiusControl.input_sorted, ?_,
    sample, fun i => (label (sample i)).mpr (inside i), ?_⟩
  · intro i drop occupied
    simpa only [occupied, amount] using CheckedRadiusControl.input_positive i
  · intro i j next
    have order := between i j next
    exact ⟨separator i, order.1, order.2, Bool.eq_false_iff.mpr (fun yes =>
      outside i ((label (separator i)).mp yes))⟩

/-- The nine-site control attains the maximum over native inputs at allowance two. -/
theorem greatest_attained_run_count : IsGreatest {count | HasAtLeastRuns count} 6 := by
  refine ⟨attains_six, ?_⟩
  rintro _ ⟨N, input, bounded, _, _, radii, accepted, separators⟩
  exact accepted_runs_le_six input 0#u32 0#u32 bounded radii accepted separators

end Navier.SourceProofs.Film.CheckedRadiusExtremum
