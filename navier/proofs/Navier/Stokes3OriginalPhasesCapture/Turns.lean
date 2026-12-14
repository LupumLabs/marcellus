import Navier.Stokes3RawPhaseWordCapture.PrimaryModel
import Navier.XPatchGeometryCapture.Meaning

/-! Exact words returned by the original primary mode turn constructors. -/

namespace Navier.Stokes3OriginalPhasesCapture

open Aeneas Aeneas.Std Result
open Navier.XPatchGeometryCapture (turn_returns)
open Navier.Stokes3RawPhaseWordCapture (primaryPhases)
open NavierStokes3PatchWeightCapture.cartesian.stokes3.stress.patch (RationalTurn3)

set_option autoImplicit false

abbrev turnNew := NavierXPatchGeometryCapture.cartesian.stokes3.stress.patch.geometry.RationalTurn3.new

private theorem turn_exact (n d : U32) (positive : 0 < d.val) (below : n.val < d.val)
    (coprime : n.val.Coprime d.val) : turnNew n d = ok (.Ok (⟨n, d⟩ : RationalTurn3)) := by
  obtain ⟨turn, called, meaning⟩ := turn_returns n d positive
  have numerator : turn.numerator = n := UScalar.eq_of_val_eq (by
    simpa only [Nat.mod_eq_of_lt below, coprime.gcd_eq_one, Nat.div_one] using meaning.lowest.numerator)
  have denominator : turn.denominator = d := UScalar.eq_of_val_eq (by
    simpa only [Nat.mod_eq_of_lt below, coprime.gcd_eq_one, Nat.div_one] using meaning.lowest.denominator)
  have equal : turn = (⟨n, d⟩ : RationalTurn3) := by cases turn; simp_all
  exact equal ▸ called

theorem first_turn : turnNew 1#u32 7#u32 = ok (.Ok (⟨1#u32, 7#u32⟩ : RationalTurn3)) :=
  turn_exact _ _ (by decide) (by decide) (by decide)

theorem second_turn : turnNew 2#u32 9#u32 = ok (.Ok (⟨2#u32, 9#u32⟩ : RationalTurn3)) :=
  turn_exact _ _ (by decide) (by decide) (by decide)

theorem third_turn : turnNew 3#u32 11#u32 = ok (.Ok (⟨3#u32, 11#u32⟩ : RationalTurn3)) :=
  turn_exact _ _ (by decide) (by decide) (by decide)

/-- The original three successful calls determine their exact stored words in mode order. -/
theorem primary_turns_eq (u v w : RationalTurn3)
    (first : turnNew 1#u32 7#u32 = ok (.Ok u)) (second : turnNew 2#u32 9#u32 = ok (.Ok v))
    (third : turnNew 3#u32 11#u32 = ok (.Ok w)) :
    Array.make 3#usize [u, v, w] = primaryPhases := by
  have eu := core.result.Result.Ok.inj (Result.ok.inj (first.symm.trans first_turn))
  have ev := core.result.Result.Ok.inj (Result.ok.inj (second.symm.trans second_turn))
  have ew := core.result.Result.Ok.inj (Result.ok.inj (third.symm.trans third_turn))
  subst u v w
  rfl

end Navier.Stokes3OriginalPhasesCapture

/-- info: 'Navier.Stokes3OriginalPhasesCapture.primary_turns_eq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Stokes3OriginalPhasesCapture.primary_turns_eq
