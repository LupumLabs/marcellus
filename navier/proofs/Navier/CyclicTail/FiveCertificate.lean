import Navier.CyclicTail.FiveCheck000
import Navier.CyclicTail.FiveCheck001
import Navier.CyclicTail.FiveCheck011
import Navier.CyclicTail.FiveCheck111
import Navier.CyclicTail.FiveExterior
import Navier.CyclicTail.FiveSector
import Navier.CyclicTail.Rayleigh

/-! Enclose the best real-part floor on the full strong lattice. -/

namespace Navier.CyclicTail

open scoped InnerProductSpace

set_option autoImplicit false

namespace Lattice

namespace Five

set_option maxHeartbeats 3000000 in
theorem reject_changed_key : indexing ![false, false, false] (S000.codes + 1) 447 = false := by
  decide +kernel

theorem reject_changed_pivot :
    checkRow S000.codes (fun i => if i = 0 then S000.raw i - 2^39 else S000.raw i) 0 = false := by
  decide +kernel

end Five

theorem five_direct : Direct 5 Five.q Five.t := by
  refine ⟨by norm_num [Five.q, Five.t], Direct.five_exterior, Five.core ?_⟩
  intro σ h
  rcases h with rfl | rfl | rfl | rfl
  · exact Five.S000.positive
  · exact Five.S001.positive
  · exact Five.S011.positive
  · exact Five.S111.positive

theorem five_floor (x : Lattice) :
    (688453 / 1000000 : ℝ) * ‖x‖ ^ 2 ≤ ⟪operator x, x⟫_ℝ := by
  rw [show (688453 / 1000000 : ℝ) = 1 - Five.q by norm_num [Five.q]]
  exact five_direct.floor x

theorem five_inverse :
    ∃ H : Lattice ≃L[ℝ] Lattice, H.toContinuousLinearMap = operator ∧
      ‖H.symm.toContinuousLinearMap‖ ≤ 1000000 / 688453 := by
  simpa only [inv_div] using AccretiveSchurReturn.inverse_of_floor operator
    (by norm_num : (0 : ℝ) < 688453 / 1000000) five_floor

end Lattice

theorem Admissible.of_five {γ : ℝ} (h : γ ≤ 688453 / 1000000) : Admissible γ :=
  Admissible.mono Lattice.five_floor h

noncomputable def optimalFloor : ℝ := sSup {γ : ℝ | Admissible γ}

/-- The supremum is admissible even if no vector attains its Rayleigh quotient. -/
theorem optimalFloor_greatest : IsGreatest {γ : ℝ | Admissible γ} optimalFloor := by
  have ne : {γ : ℝ | Admissible γ}.Nonempty := ⟨_, Lattice.five_floor⟩
  have hb : BddAbove {γ : ℝ | Admissible γ} :=
    ⟨_, fun _ h => Admissible.rayleigh_upper h⟩
  refine ⟨?_, fun _ h => le_csSup hb h⟩
  change Admissible optimalFloor
  intro x
  by_cases hx : x = 0
  · simp [hx]
  have pos := sq_pos_of_pos (norm_pos_iff.mpr hx)
  apply (le_div_iff₀ pos).mp
  exact csSup_le ne fun γ h => (le_div_iff₀ pos).mpr ((show Admissible γ from h) x)

theorem optimalFloor_interval :
    optimalFloor ∈ Set.Ico (688453 / 1000000) (688455 / 1000000) := by
  refine ⟨optimalFloor_greatest.2 Lattice.five_floor, ?_⟩
  exact lt_of_le_of_lt (Admissible.rayleigh_upper optimalFloor_greatest.1) (by norm_num)

end Navier.CyclicTail

/-- info: 'Navier.CyclicTail.Lattice.five_inverse' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.CyclicTail.Lattice.five_inverse

/-- info: 'Navier.CyclicTail.optimalFloor_interval' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.CyclicTail.optimalFloor_interval
