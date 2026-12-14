import Navier.Stokes3FrameInitCapture.Funs
import Mathlib.Data.Int.GCD

/-! The actual signed Euclid loop and successful LCM common-divisibility contract. -/

open Aeneas Aeneas.Std Result WP
open NavierStokes3ViscosityProducerCapture.cartesian.stokes3.certificate.observation

namespace Navier.Stokes3FrameInitCapture.Euclid

set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxRecDepth 8192

theorem gcd_remainder (a b : Int) : Int.gcd b (a % b) = Int.gcd a b := by
  calc
    Int.gcd b (a % b) = Int.gcd b (b * (a / b) + a % b) :=
      (Int.gcd_mul_left_add_right b (a % b) (a / b)).symm
    _ = Int.gcd b a := by rw [Int.add_comm, Int.emod_add_mul_ediv]
    _ = Int.gcd a b := Int.gcd_comm b a

theorem loop_spec (a b : I128) (aNonnegative : 0 ≤ a.val) (bNonnegative : 0 ≤ b.val) :
    row.least_common_multiple_loop a b ⦃ out =>
      0 ≤ out.val ∧ out.val = (Int.gcd a.val b.val : Int) ⦄ := by
  unfold row.least_common_multiple_loop
  apply loop.spec_decr_nat
    (measure := fun state : I128 × I128 => state.2.val.toNat)
    (inv := fun state => 0 ≤ state.1.val ∧ 0 ≤ state.2.val ∧
      Int.gcd state.1.val state.2.val = Int.gcd a.val b.val)
    (post := fun out => 0 ≤ out.val ∧ out.val = (Int.gcd a.val b.val : Int))
    (body := fun state => row.least_common_multiple_loop.body state.1 state.2)
    (x := (a, b))
  · rintro ⟨first, second⟩ ⟨firstNonnegative, secondNonnegative, invariant⟩
    dsimp only at firstNonnegative secondNonnegative invariant ⊢
    by_cases zero : second = 0#i128
    · simp only [row.least_common_multiple_loop.body, zero, bne_self_eq_false,
        Bool.false_eq_true, reduceIte, spec_ok]
      refine ⟨firstNonnegative, ?_⟩
      have absolute : first.val.natAbs = Int.gcd a.val b.val := by
        simpa [zero] using invariant
      have integer := congrArg (fun n : Nat => (n : Int)) absolute
      simpa only [Int.natAbs_of_nonneg firstNonnegative] using integer
    · have nonzero : second.val ≠ 0 := by
        intro equal
        apply zero
        apply IScalar.eq_of_val_eq
        simpa using equal
      have positive : 0 < second.val := by omega
      obtain ⟨remainder, call, value⟩ := spec_imp_exists
        (I128.rem_spec (x := first) (y := second) nonzero)
      have exactValue : remainder.val = first.val % second.val := by
        rw [value, Int.tmod_eq_emod_of_nonneg firstNonnegative]
      have nonnegative : 0 ≤ remainder.val := by
        rw [exactValue]
        exact Int.emod_nonneg _ nonzero
      have smaller : remainder.val < second.val := by
        rw [exactValue]
        exact Int.emod_lt_of_pos _ positive
      simp only [row.least_common_multiple_loop.body, bne_iff_ne, if_pos zero,
        call, bind_tc_ok, spec_ok]
      refine ⟨⟨secondNonnegative, nonnegative, ?_⟩, by omega⟩
      rw [exactValue, gcd_remainder]
      exact invariant
  · exact ⟨aNonnegative, bNonnegative, rfl⟩

theorem loop_successful (a b out : I128) (aNonnegative : 0 ≤ a.val)
    (bNonnegative : 0 ≤ b.val) (called : row.least_common_multiple_loop a b = ok out) :
    0 ≤ out.val ∧ out.val = (Int.gcd a.val b.val : Int) := by
  have meaning := loop_spec a b aNonnegative bNonnegative
  rw [called, spec_ok] at meaning
  exact meaning

theorem least_common_multiple_spec (a b : I128) (aPositive : 0 < a.val)
    (bPositive : 0 < b.val) :
    row.least_common_multiple a b ⦃ result => ∀ out, result = some out →
      0 < out.val ∧ a.val ∣ out.val ∧ b.val ∣ out.val ⦄ := by
  obtain ⟨g, gCall, gMeaning⟩ := spec_imp_exists
    (loop_spec a b aPositive.le bPositive.le)
  have gPositive : 0 < g.val := by
    rw [gMeaning.2]
    exact_mod_cast Int.gcd_pos_of_ne_zero_right a.val bPositive.ne'
  have dividesA : g.val ∣ a.val := by rw [gMeaning.2]; exact Int.gcd_dvd_left _ _
  have dividesB : g.val ∣ b.val := by rw [gMeaning.2]; exact Int.gcd_dvd_right _ _
  obtain ⟨q, qCall, qValue⟩ := spec_imp_exists
    (I128.div_spec (x := a) (y := g) gPositive.ne' (by omega))
  have quotient : q.val * g.val = a.val := by
    rw [qValue]
    exact Int.tdiv_mul_cancel dividesA
  have qPositive : 0 < q.val := by
    by_contra notPositive
    have product : q.val * g.val ≤ 0 :=
      mul_nonpos_of_nonpos_of_nonneg (by omega) gPositive.le
    omega
  unfold row.least_common_multiple
  rw [gCall, bind_tc_ok, qCall, bind_tc_ok, spec_ok]
  intro out returned
  have meaning := Aeneas.Std.core.num.checked_mul_IScalar_bv_spec q b
  change Aeneas.Std.core.num.checked_mul_IScalar q b = some out at returned
  rw [returned] at meaning
  have value : out.val = q.val * b.val := meaning.2.2.1
  refine ⟨by rw [value]; exact mul_pos qPositive bPositive, ?_, ?_⟩
  · obtain ⟨k, same⟩ := dividesB
    refine ⟨k, ?_⟩
    rw [value, same, ← mul_assoc, quotient]
  · exact ⟨q.val, by rw [value, mul_comm]⟩

theorem least_common_multiple_successful (a b out : I128) (aPositive : 0 < a.val)
    (bPositive : 0 < b.val) (called : row.least_common_multiple a b = ok (some out)) :
    0 < out.val ∧ a.val ∣ out.val ∧ b.val ∣ out.val := by
  have meaning := least_common_multiple_spec a b aPositive bPositive
  rw [called, spec_ok] at meaning
  exact meaning out rfl

end Navier.Stokes3FrameInitCapture.Euclid

/-- info: 'Navier.Stokes3FrameInitCapture.Euclid.gcd_remainder' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Stokes3FrameInitCapture.Euclid.gcd_remainder

/-- info: 'Navier.Stokes3FrameInitCapture.Euclid.loop_spec' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Stokes3FrameInitCapture.Euclid.loop_spec

/-- info: 'Navier.Stokes3FrameInitCapture.Euclid.loop_successful' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Stokes3FrameInitCapture.Euclid.loop_successful

/-- info: 'Navier.Stokes3FrameInitCapture.Euclid.least_common_multiple_spec' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Stokes3FrameInitCapture.Euclid.least_common_multiple_spec

/-- info: 'Navier.Stokes3FrameInitCapture.Euclid.least_common_multiple_successful' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Stokes3FrameInitCapture.Euclid.least_common_multiple_successful
