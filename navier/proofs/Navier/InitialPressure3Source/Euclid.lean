import Mathlib.Data.Int.GCD
import Navier.InitialPressure3Source.Library

/-! The actual signed Euclid loop is total on nonnegative machine words. Each
step uses the canonical signed remainder specification and strictly decreases
the second word. No finite fuel bound or caller-supplied gcd is assumed.
-/

open Aeneas Aeneas.Std Result WP NavierInitialPressure3Source

namespace Navier.InitialPressure3Source.Euclid

open cartesian.stokes3.stress.patch.initial_pressure

set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 4000000
set_option maxRecDepth 8192

theorem gcd_remainder (first second : Int) :
    Int.gcd second (first % second) = Int.gcd first second := by
  calc
    Int.gcd second (first % second) =
        Int.gcd second (second * (first / second) + first % second) :=
      (Int.gcd_mul_left_add_right second (first % second) (first / second)).symm
    _ = Int.gcd second first := by rw [Int.add_comm, Int.emod_add_mul_ediv]
    _ = Int.gcd first second := Int.gcd_comm second first

theorem loop_spec (initialFirst initialSecond : I128)
    (firstNonnegative : 0 ≤ initialFirst.val) (secondNonnegative : 0 ≤ initialSecond.val) :
    rational.gcd_loop initialFirst initialSecond ⦃ returned =>
      0 ≤ returned.val ∧
      returned.val = (Int.gcd initialFirst.val initialSecond.val : Int) ⦄ := by
  unfold rational.gcd_loop
  apply loop.spec_decr_nat
    (measure := fun state : I128 × I128 => state.2.val.toNat)
    (inv := fun state => 0 ≤ state.1.val ∧ 0 ≤ state.2.val ∧
      Int.gcd state.1.val state.2.val = Int.gcd initialFirst.val initialSecond.val)
    (post := fun returned => 0 ≤ returned.val ∧
      returned.val = (Int.gcd initialFirst.val initialSecond.val : Int))
    (body := fun state => rational.gcd_loop.body state.1 state.2)
    (x := (initialFirst,initialSecond))
  · rintro ⟨first,second⟩ ⟨firstNonnegative,secondNonnegative,gcdInvariant⟩
    dsimp only at firstNonnegative secondNonnegative gcdInvariant ⊢
    by_cases secondZero : second = 0#i128
    · simp only [rational.gcd_loop.body, secondZero, bne_self_eq_false,
        Bool.false_eq_true, reduceIte, spec_ok]
      refine ⟨firstNonnegative,?_⟩
      have absolute : first.val.natAbs = Int.gcd initialFirst.val initialSecond.val := by
        simpa [secondZero] using gcdInvariant
      have casted := congrArg (fun value : Nat => (value : Int)) absolute
      simpa only [Int.natAbs_of_nonneg firstNonnegative] using casted
    · have secondValueNonzero : second.val ≠ 0 := by
        intro equal
        apply secondZero
        apply IScalar.eq_of_val_eq
        simpa using equal
      have secondPositive : 0 < second.val := by omega
      obtain ⟨remainderWord,remainderCall,remainderValue⟩ := spec_imp_exists
        (I128.rem_spec (x := first) (y := second) secondValueNonzero)
      have remainderEquation : remainderWord.val = first.val % second.val := by
        rw [remainderValue, Int.tmod_eq_emod_of_nonneg firstNonnegative]
      have remainderNonnegative : 0 ≤ remainderWord.val := by
        rw [remainderEquation]
        exact Int.emod_nonneg _ secondValueNonzero
      have remainderLess : remainderWord.val < second.val := by
        rw [remainderEquation]
        exact Int.emod_lt_of_pos _ secondPositive
      simp only [rational.gcd_loop.body, bne_iff_ne, if_pos secondZero,
        remainderCall, bind_tc_ok, spec_ok]
      refine ⟨⟨secondNonnegative,remainderNonnegative,?_⟩,by omega⟩
      rw [remainderEquation,gcd_remainder]
      exact gcdInvariant
  · exact ⟨firstNonnegative,secondNonnegative,rfl⟩

theorem gcd_spec (first second : I128)
    (firstNonnegative : 0 ≤ first.val) (secondNonnegative : 0 ≤ second.val) :
    rational.gcd first second ⦃ returned =>
      0 ≤ returned.val ∧ returned.val = (Int.gcd first.val second.val : Int) ⦄ := by
  exact loop_spec first second firstNonnegative secondNonnegative

theorem gcd_successful (first second output : I128)
    (firstNonnegative : 0 ≤ first.val) (secondNonnegative : 0 ≤ second.val)
    (actual : rational.gcd first second = ok output) :
    0 ≤ output.val ∧ output.val = (Int.gcd first.val second.val : Int) := by
  obtain ⟨returned,called,meaning⟩ := spec_imp_exists
    (gcd_spec first second firstNonnegative secondNonnegative)
  have same : returned = output := Result.ok.inj (called.symm.trans actual)
  simpa only [same] using meaning

theorem gcd_positive_right (first second output : I128)
    (firstNonnegative : 0 ≤ first.val) (secondPositive : 0 < second.val)
    (actual : rational.gcd first second = ok output) : 0 < output.val := by
  have exactValue := (gcd_successful first second output firstNonnegative
    (le_of_lt secondPositive) actual).2
  have positive := Int.gcd_pos_of_ne_zero_right first.val (ne_of_gt secondPositive)
  rw [exactValue]
  exact_mod_cast positive

end Navier.InitialPressure3Source.Euclid
