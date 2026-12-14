import Navier.Stokes3NarrowDotFixedPilot.Funs

/-! Exact unsigned Euclid and LCM steps of the emitted narrow-dot model. -/

open Aeneas Aeneas.Std Result WP

namespace Navier.Stokes3NarrowDotFixedPilot.Euclid

open NavierStokes3NarrowDotFixedPilot.cartesian.stokes3.certificate

set_option autoImplicit false
set_option warningAsError true

/-- The emitted loop terminates as the second unsigned operand decreases. -/
theorem gcd_spec (a b : U128) :
    reference.gcd a b ⦃ result => result.val = Nat.gcd a.val b.val ⦄ := by
  unfold reference.gcd reference.gcd_loop
  apply loop.spec_decr_nat
    (measure := fun state : U128 × U128 => state.2.val)
    (inv := fun state => Nat.gcd state.1.val state.2.val = Nat.gcd a.val b.val)
    (post := fun result => result.val = Nat.gcd a.val b.val)
    (body := fun state => reference.gcd_loop.body state.1 state.2)
    (x := (a, b))
  · rintro ⟨first, second⟩ invariant
    dsimp only at invariant ⊢
    by_cases zero : second = 0#u128
    · simpa [reference.gcd_loop.body, zero] using invariant
    · have nonzero : second.val ≠ 0 := by
        intro equal
        apply zero
        apply UScalar.eq_of_val_eq
        simpa using equal
      obtain ⟨rest, called, value⟩ := spec_imp_exists (U128.rem_spec first (y := second) nonzero)
      simp only [reference.gcd_loop.body, bne_iff_ne, if_pos zero, called, bind_tc_ok, spec_ok]
      refine ⟨?_, ?_⟩
      · rw [value, Nat.gcd_comm second.val, ← Nat.gcd_rec second.val first.val,
          Nat.gcd_comm second.val first.val]
        exact invariant
      · rw [value]
        exact Nat.mod_lt _ (Nat.pos_of_ne_zero nonzero)
  · rfl

/-- Every pair of unsigned words gives an ordinary return with the exact gcd. -/
theorem gcd_returns (a b : U128) :
    ∃ result, reference.gcd a b = ok result ∧ result.val = Nat.gcd a.val b.val :=
  spec_imp_exists (gcd_spec a b)

/-- For positive denominators, only checked multiplication can refuse. A
successful step returns the exact LCM, and `none` characterizes overflow. -/
theorem extend_lcm_spec (common denominator : U128) (positive : 0 < denominator.val) :
    reference.extend_lcm common denominator ⦃ result =>
      match result with
      | some value => value.val = Nat.lcm common.val denominator.val
      | none => U128.max < Nat.lcm common.val denominator.val ⦄ := by
  obtain ⟨g, gcdCall, gcdValue⟩ := gcd_returns common denominator
  have gPositive : 0 < g.val := gcdValue ▸ Nat.gcd_pos_of_pos_right common.val positive
  obtain ⟨quotient, divCall, divValue⟩ := spec_imp_exists (U128.div_spec denominator (y := g) gPositive.ne')
  have product : common.val * quotient.val = Nat.lcm common.val denominator.val := by
    rw [divValue, gcdValue, Nat.lcm_eq_mul_div, Nat.mul_div_assoc _ (Nat.gcd_dvd_right _ _)]
  rw [reference.extend_lcm, gcdCall, bind_tc_ok, divCall, bind_tc_ok, spec_ok]
  have checked := U128.checked_mul_bv_spec common quotient
  cases result : common.checked_mul quotient with
  | none => simpa only [result, product] using checked
  | some value =>
      rw [result, product] at checked
      exact checked.2.1

end Navier.Stokes3NarrowDotFixedPilot.Euclid

/-- info: 'Navier.Stokes3NarrowDotFixedPilot.Euclid.gcd_returns' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Stokes3NarrowDotFixedPilot.Euclid.gcd_returns

/-- info: 'Navier.Stokes3NarrowDotFixedPilot.Euclid.extend_lcm_spec' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Stokes3NarrowDotFixedPilot.Euclid.extend_lcm_spec
