import Max.Heat.HarmonicLiftResetExamples
import Max.Heat.HarmonicLiftSmallGames
import Max.Heat.HarmonicLiftThree
import Max.Heat.PrefixChainCheck

/-! # Sharp and non-sharp nested covers -/

namespace Max.PrefixChain

open AdaptiveProbes HarmonicLiftBatches HarmonicLiftOrbit HarmonicLiftRoot
open HarmonicLiftReset HarmonicLiftDensity

set_option autoImplicit false

variable {k : ℕ}

/-- A six-digit fresh interior already consumes the whole budget. -/
theorem accepted_iff {r : ℕ} (width : r ≤ 4) :
    Accepted (6+r) r 3 k ↔ 18 ≤ k := by
  constructor
  · intro win
    have inside : Game 6 3 k := by simpa using win.inside (by omega)
    exact (six_iff (prefix_represented 6) (prefix_selects 6)).mp inside
  intro room
  have upper : Accepted 10 4 3 18 := six_six_ten_ten.accepted (by decide) (by decide)
  have reduce (a d : ℕ) (win : Accepted (6+a+d) (a+d) 3 18) : Accepted (6+a) a 3 18 := by
    induction d with
    | zero => exact win
    | succ d ih => exact ih win.drop
  exact (reduce r (4-r) (by rw [Nat.add_assoc, Nat.add_sub_of_le width]; exact upper)).pad room

theorem prices : (cost 9 3 = 22 ∧ cost 9 4 = 26) ∧ (cost 10 3 = 24 ∧ cost 10 4 = 28) :=
  HarmonicLiftReset.prices ((accepted_iff (r := 4) le_rfl).mpr le_rfl)

open HarmonicLiftThree in
/-- This chain represents the initial weights exactly. The optimal
quarter probe is unavailable to a plan with the leaf on top. -/
theorem fresh_gap :
    ∃ ps, Nested 5 ps ∧ heights 5 ps = [0,0,4,5] ∧ weight 5 ps = state ∧
      (∀ k, Wins cut k 0 (weight 5 ps) ↔ 9 ≤ k) ∧
      (∀ k, Plan (heights 5 ps) k ↔ 10 ≤ k) := by
  let ps := [HarmonicLiftThree.fresh, HarmonicLiftThree.fresh, [false], []]
  have eq : weight 5 ps = state := by
    funext x
    by_cases len : x.length = 5
    · have leaf : HarmonicLiftThree.fresh <+: x ↔ x = HarmonicLiftThree.fresh :=
        ⟨fun h => (h.eq_of_length len.symm).symm, by rintro rfl; exact List.prefix_rfl⟩
      have half : [false] <+: x ↔ x.take 1 = [false] := by
        rw [List.prefix_iff_eq_take, eq_comm, List.length_singleton]
      by_cases h : x = HarmonicLiftThree.fresh
      · subst x
        rfl
      simp [weight, hits, ps, state, len, leaf, half, h]
      split <;> decide
    simp [weight, state, len]
  refine ⟨ps, ?_, rfl, eq, ?_, ?_⟩
  · simp [Nested, ps, HarmonicLiftThree.fresh, List.IsPrefix]
  · intro k
    rw [eq]
    exact exact_budget (prefix_represented 5) (prefix_selects 5)
  intro k
  refine ⟨fun plan => ?_, fresh.pad⟩
  by_contra! low
  exact not_fresh (plan.pad (by omega))

end Max.PrefixChain
