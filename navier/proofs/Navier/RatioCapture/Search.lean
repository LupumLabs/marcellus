import Navier.RatioCapture.Funs

/-! Total correctness for the finite-encoding search and midpoint decision. -/

namespace Navier.RatioCapture

open Aeneas Aeneas.Std Result WP NavierRatioCapture

set_option autoImplicit false

variable {T : Type} (fn : core.ops.function.Fn T U64 Bool) (ctx : T)
  (P : ℕ → Prop) (last : U64)

def Compares : Prop :=
  ∀ x : U64, x.val ≤ last.val → ∃ b, fn.call ctx x = ok b ∧ (b = true ↔ P x.val)

def Greatest (r : U64) : Prop :=
  P r.val ∧ r.val ≤ last.val ∧ ∀ x, x ≤ last.val → P x → x ≤ r.val

private def Bracket (hi lo : U64) : Prop :=
  P lo.val ∧ lo.val ≤ hi.val ∧ hi.val ≤ last.val ∧ ∀ x, x ≤ last.val → P x → x ≤ hi.val

/-- The upper endpoint may itself be admissible, including on overflow. -/
theorem floor_spec (compare : Compares fn ctx P last)
    (zero : P 0) (downward : ∀ i j, i ≤ j → j ≤ last.val → P j → P i) :
    search.floor fn last ctx ⦃ r => Greatest P last r ⦄ := by
  unfold search.floor search.floor_loop
  apply loop.spec_decr_nat (measure := fun p : U64 × U64 => p.1.val - p.2.val)
    (inv := fun p => Bracket P last p.1 p.2)
  · rintro ⟨hi, lo⟩ ⟨low, le, bound, cap⟩
    dsimp only at *
    by_cases step : lo < hi
    · have lt : lo.val < hi.val := step
      obtain ⟨w, sub, hw, _⟩ := spec_imp_exists (U64.sub_spec (x := hi) (y := lo) le)
      obtain ⟨d, half, hd⟩ := spec_imp_exists (U64.div_spec w (y := 2#u64) (by decide))
      change d.val = w.val / 2 at hd
      obtain ⟨mid, sub', hm, _⟩ := spec_imp_exists (U64.sub_spec (x := hi) (y := d) (by omega))
      obtain ⟨b, call, test⟩ := compare mid (by omega)
      simp only [search.floor_loop.body, if_pos step, sub, half, sub', call, bind_tc_ok]
      cases b
      · obtain ⟨prev, pred, hp, _⟩ :=
          spec_imp_exists (U64.sub_spec (x := mid) (y := 1#u64) (by scalar_tac))
        change prev.val = mid.val - 1 at hp
        simp only [Bool.false_eq_true, if_false, pred, bind_tc_ok, spec_ok]
        refine ⟨⟨low, by omega, by omega, ?_⟩, by omega⟩
        intro x hx px
        by_contra h
        exact Bool.false_ne_true (test.mpr (downward _ _ (by omega) hx px))
      · simp only [if_true, spec_ok]
        exact ⟨⟨test.mp rfl, by omega, bound, cap⟩, by omega⟩
    · have equal : hi.val = lo.val := by scalar_tac
      simp only [search.floor_loop.body, if_neg step, spec_ok]
      exact ⟨low, le.trans bound, equal ▸ cap⟩
  · exact ⟨zero, Nat.zero_le _, le_rfl, fun _ h _ => h⟩

/-- The successor may encode infinity. The parity belongs to the lower endpoint. -/
theorem nearest_spec (lo : U64) (side : I8) (room : lo.val < U64.max) :
    search.nearest lo side ⦃ r =>
      r.val = if 0 < side.val ∨ (side.val = 0 ∧ lo.val % 2 = 1)
              then lo.val + 1 else lo.val ⦄ := by
  obtain ⟨next, add, hn⟩ := spec_imp_exists (U64.add_spec (x := lo) (y := 1#u64) (by scalar_tac))
  obtain ⟨parity, rem, hp⟩ := spec_imp_exists (U64.rem_spec lo (y := 2#u64) (by decide))
  change parity.val = lo.val % 2 at hp
  change next.val = lo.val + 1 at hn
  simp only [search.nearest, add, rem, bind_tc_ok, gt_iff_lt, IScalar.lt_equiv,
    IScalar.eq_equiv, UScalar.eq_equiv, hp, show (0#i8).val = 0 by rfl,
    show (1#u64).val = 1 by rfl]
  split_ifs <;> simp only [spec_ok] <;> omega

/-- info: 'Navier.RatioCapture.floor_spec' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms floor_spec

/-- info: 'Navier.RatioCapture.nearest_spec' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms nearest_spec

end Navier.RatioCapture
