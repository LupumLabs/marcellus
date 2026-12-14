import Navier.Barrier.RationalDivision

/-! A mathematical witness for the explicit laws, not a native BigInt model. -/

open Aeneas Aeneas.Std Result NavierBarrierRationalSource

namespace Navier.SourceProofs.Barrier.Rational.Model

@[reducible] private instance carriers : IntegerTypes := ⟨ℤ, Unit⟩

private def ordering (a b : ℤ) : Ordering :=
  if a < b then .lt else if a = b then .eq else .gt

/-- Operations outside the proved contracts deliberately fail. -/
private instance operations : @Operations carriers where
  ordering_eq a b := ok (decide (a = b))
  ordering_reverse _ := fail .assertionFailure
  add (a b : ℤ) := ok (a + b)
  rem _ _ := fail .assertionFailure
  div (a b : ℤ) := if b = 0 then fail .assertionFailure else ok (a / b)
  is_one _ := fail .assertionFailure
  set_one _ := ok (1 : ℤ)
  one := ok (1 : ℤ)
  mul (a b : ℤ) := ok (a * b)
  is_zero (a : ℤ) := ok (decide (a = 0))
  zero := ok (0 : ℤ)
  eq (a b : ℤ) := ok (decide (a = b))
  sub (a b : ℤ) := ok (a - b)
  parse _ _ := fail .assertionFailure
  from_i64 a := ok a.val
  clone a := ok a
  partial_cmp (a b : ℤ) := ok (some (ordering a b))
  cmp (a b : ℤ) := ok (ordering a b)
  is_odd _ := fail .assertionFailure
  is_even _ := fail .assertionFailure
  is_multiple_of _ _ := fail .assertionFailure
  lcm (a b : ℤ) := ok (Int.lcm a b : ℤ)
  gcd (a b : ℤ) := ok (Int.gcd a b : ℤ)
  div_mod_floor (a b : ℤ) := if b = 0 then fail .assertionFailure else ok (a / b, a % b)
  mod_floor _ _ := fail .assertionFailure
  div_floor _ _ := fail .assertionFailure
  div_rem _ _ := fail .assertionFailure
  bits (a : ℤ) := if h : a.natAbs.size < 2^64 then
    ok (U64.ofNatCore a.natAbs.size h) else fail .assertionFailure
  default_div_mod_floor _ _ _ := fail .assertionFailure
  default_set_one _ _ := fail .assertionFailure
  default_is_one _ _ _ := fail .assertionFailure

private def laws : @IntegerLaws carriers operations where
  integer := id
  clone _ := rfl
  zero := ⟨(0 : ℤ), rfl, rfl⟩
  one := ⟨(1 : ℤ), rfl, rfl⟩
  set_one _ := ⟨(1 : ℤ), rfl, rfl⟩
  from_i64 a := ⟨a.val, rfl, rfl⟩
  is_zero _ := rfl
  equal _ _ := rfl
  partial_cmp _ _ := rfl
  add (a b : ℤ) := ⟨a + b, rfl, rfl⟩
  sub (a b : ℤ) := ⟨a - b, rfl, rfl⟩
  mul (a b : ℤ) := ⟨a * b, rfl, rfl⟩
  div (a b : ℤ) nonzero divides := ⟨a / b, by change (if b = 0 then fail .assertionFailure else _) = _; simp [show b ≠ 0 from nonzero], Int.ediv_mul_cancel divides⟩
  gcd (a b : ℤ) := ⟨(Int.gcd a b : ℤ), rfl, rfl⟩
  lcm (a b : ℤ) := ⟨(Int.lcm a b : ℤ), rfl, rfl⟩

private def comparison : @ZeroComparisonLaws carriers operations laws where
  ordering_equal _ _ := rfl
  cmp _ _ := rfl
  division (a b : ℤ) nonzero := ⟨a / b, a % b, by change (if b = 0 then fail .assertionFailure else _) = _; simp [show b ≠ 0 from nonzero],
    by simpa [laws, mul_comm] using Int.mul_ediv_add_emod a b, by intro h; change a = 0 at h; subst a; simp [laws]⟩

private def interpretation : @Interpretation carriers operations where
  integer := id
  bits a width returned := by
    change (if h : (a : ℤ).natAbs.size < 2^64 then
      ok (U64.ofNatCore a.natAbs.size h) else fail .assertionFailure) = ok width at returned
    split at returned
    · cases returned; rfl
    · contradiction

/-- Algebra and exact finite reports coexist without globally total bit reporting. -/
theorem laws_inhabited : ∃ (types : IntegerTypes) (ops : @Operations types)
    (law : @IntegerLaws types ops) (meaning : @Interpretation types ops),
    Nonempty (@ZeroComparisonLaws types ops law) ∧ meaning.integer = law.integer ∧
    (∀ a, (law.integer a).natAbs.size < 2^64 → ∃ width, ops.bits a = ok width) := by
  refine ⟨carriers, operations, laws, interpretation, ⟨comparison⟩, rfl, ?_⟩
  intro a bounded
  change (a : ℤ).natAbs.size < 2^64 at bounded
  refine ⟨U64.ofNatCore a.natAbs.size bounded, ?_⟩
  change (if h : a.natAbs.size < 2^64 then
    ok (U64.ofNatCore a.natAbs.size h) else fail .assertionFailure) = _
  rw [dif_pos bounded]

end Navier.SourceProofs.Barrier.Rational.Model

/-- info: 'Navier.SourceProofs.Barrier.Rational.Model.laws_inhabited' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.SourceProofs.Barrier.Rational.Model.laws_inhabited
