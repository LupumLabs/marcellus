import Navier.SamplingCapture.Funs

/-! The half-open search never revisits a delivered sample. -/

namespace Navier.SamplingCapture

open Aeneas Aeneas.Std Result WP NavierSamplingCapture

set_option autoImplicit false

variable {T : Type} (fn : core.ops.function.Fn T U32 Bool) (ctx : T)
  (P : ℕ → Prop) (start stop : U32)

/-- Only indices still in the schedule may reach the callback. -/
def Compares : Prop :=
  ∀ i : U32, start.val ≤ i.val → i.val < stop.val →
    ∃ b, fn.call ctx i = ok b ∧ (b = true ↔ P i.val)

def Cut (r : U32) : Prop :=
  start.val ≤ r.val ∧ r.val ≤ stop.val ∧
    ∀ i, start.val ≤ i → i < stop.val → (P i ↔ i < r.val)

private def Bracket (lo hi : U32) : Prop :=
  start.val ≤ lo.val ∧ lo.val ≤ hi.val ∧ hi.val ≤ stop.val ∧
    ∀ i, start.val ≤ i → i < stop.val → (i < lo.val → P i) ∧ (P i → i < hi.val)

/-- Total on every remaining range, including the empty range at u32::MAX. -/
theorem first_after_spec (ordered : start.val ≤ stop.val)
    (compare : Compares fn ctx P start stop)
    (downward : ∀ i j, start.val ≤ i → i ≤ j → j < stop.val → P j → P i) :
    grid.first_after fn start stop ctx ⦃ r => Cut P start stop r ⦄ := by
  unfold grid.first_after grid.first_after_loop
  apply loop.spec_decr_nat (measure := fun p : U32 × U32 => p.2.val - p.1.val)
    (inv := fun p => Bracket P start stop p.1 p.2)
  · rintro ⟨lo, hi⟩ ⟨low, le, high, part⟩
    dsimp only at *
    by_cases step : lo < hi
    · have lt : lo.val < hi.val := step
      have cap : stop.val ≤ U32.max := by scalar_tac
      obtain ⟨w, sub, hw, _⟩ := spec_imp_exists (U32.sub_spec (x := hi) (y := lo) le)
      obtain ⟨d, half, hd⟩ := spec_imp_exists (U32.div_spec w (y := 2#u32) (by decide))
      change d.val = w.val / 2 at hd
      obtain ⟨mid, add, hm⟩ := spec_imp_exists (U32.add_spec (x := lo) (y := d) (by omega))
      have inside : lo.val ≤ mid.val ∧ mid.val < hi.val := by omega
      obtain ⟨b, call, test⟩ := compare mid (by omega) (by omega)
      simp only [grid.first_after_loop.body, if_pos step, sub, half, add, call, bind_tc_ok]
      cases b
      · simp only [Bool.false_eq_true, if_false, spec_ok]
        refine ⟨⟨low, inside.1, by omega, ?_⟩, by omega⟩
        intro i left right
        refine ⟨(part i left right).1, fun pi => ?_⟩
        by_contra h
        exact Bool.false_ne_true (test.mpr (downward _ i (by omega) (by omega) right pi))
      · obtain ⟨next, succ, hn⟩ :=
          spec_imp_exists (U32.add_spec (x := mid) (y := 1#u32) (by scalar_tac))
        change next.val = mid.val + 1 at hn
        simp only [if_true, succ, bind_tc_ok, spec_ok]
        refine ⟨⟨by omega, by omega, high, ?_⟩, by omega⟩
        intro i left right
        exact ⟨fun h => downward i _ left (by omega) (by omega) (test.mp rfl), (part i left right).2⟩
    · have equal : hi.val = lo.val := by scalar_tac
      simp only [grid.first_after_loop.body, if_neg step, spec_ok]
      refine ⟨low, le.trans high, fun i left right => ?_⟩
      rw [equal] at part
      exact ⟨(part i left right).2, (part i left right).1⟩
  · exact ⟨le_rfl, ordered, le_rfl, fun _ left right =>
      ⟨fun h => (not_lt_of_ge left h).elim, fun _ => right⟩⟩

/-- Repeated cuts keep the intersection of the two future sets, even for
a second cutoff earlier than the first. -/
theorem Cut.compose {a b : U32} {Q : ℕ → Prop}
    (first : Cut P start stop a) (second : Cut Q a stop b) :
    Cut (fun i => P i ∨ Q i) start stop b := by
  refine ⟨first.1.trans second.1, second.2.1, ?_⟩
  intro i left right
  dsimp only
  rw [first.2.2 i left right]
  by_cases earlier : i < a.val
  · exact iff_of_true (.inl earlier) (earlier.trans_le second.1)
  rw [second.2.2 i (le_of_not_gt earlier) right, or_iff_right earlier]

/-- info: 'Navier.SamplingCapture.first_after_spec' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms first_after_spec

/-- info: 'Navier.SamplingCapture.Cut.compose' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in
#print axioms Cut.compose

end Navier.SamplingCapture
