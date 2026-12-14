import Navier.Stokes3DyadicSubtractCapture.Funs
import Navier.Stokes3DyadicProductCapture.Add
import Navier.Stokes3DyadicShiftCapture.Interval

/-! Exact return order and signed outwardness of the emitted interval subtraction. -/

open Aeneas Aeneas.Std Result
open NavierStokes3DyadicShiftCapture (negate_encloses negate_preserves_normalization)

namespace NavierStokes3DyadicProductCapture

open cartesian.stokes3.certificate cartesian.stokes3.certificate.dyadic

private abbrev negateRoot :=
  NavierStokes3DyadicShiftCapture.cartesian.stokes3.certificate.dyadic.capture_roots.negate_enclosure

private theorem neg_safe (x : dyadic.Dyadic)
    (normal : NavierStokes3DyadicShiftCapture.NormalizedWord x.mantissa x.exponent) :
    x.mantissa ≠ IScalar.min .I128 := by
  intro equal
  have valueEq : x.mantissa.val = I128.min := equal.trans IScalar.min_IScalarTy_I128_eq
  rw [I128.min_eq] at valueEq
  simp [NavierStokes3DyadicShiftCapture.NormalizedWord, valueEq] at normal

private theorem negate_total (y : Enclosure) (yn : NormalizedEndpoints y) :
    ∃ negative : Enclosure, negateRoot y = ok negative ∧ NormalizedEndpoints negative := by
  obtain ⟨v, call, _, _⟩ :=
    NavierStokes3DyadicShiftCapture.negate_enclosure_spec y (neg_safe y.lo yn.1) (neg_safe y.hi yn.2)
  exact ⟨v, call, negate_preserves_normalization call yn.1 yn.2⟩

private theorem subtract_call (x y negative : Enclosure) (negCall : negateRoot y = ok negative) :
    Enclosure.subtract x y = capture_roots.sum_enclosure x negative := by
  change (do let e ← negateRoot y; Enclosure.sum x e) = Enclosure.sum x negative
  rw [negCall, bind_tc_ok]

private def word (x : dyadic.Dyadic) : ℤ × ℤ := (x.mantissa.val, x.exponent.val)

/-- Subtraction first negates the right interval, then checks its lower directed sum.
Only a successful lower sum leads to the upper call. Capacity is the first failed
directed endpoint, and successful words are the exact predicted signed sums. -/
theorem subtract_enclosure_returns (x y : Enclosure) (xn : NormalizedEndpoints x)
    (yn : NormalizedEndpoints y) :
    ∃ (negative : Enclosure) (result : core.result.Result Enclosure CertificateRefusal),
      negateRoot y = ok negative ∧
      Enclosure.subtract x y = ok result ∧
      match addExpected x.lo negative.lo .Down with
      | none => result = .Err .Capacity
      | some low =>
        match addExpected x.hi negative.hi .Up with
        | none => result = .Err .Capacity
        | some high => ∃ out, result = .Ok out ∧ word out.lo = low ∧ word out.hi = high := by
  obtain ⟨negative, negCall, negativeNorm⟩ := negate_total y yn
  obtain ⟨result, sumCall, exactWords⟩ := sum_enclosure_returns x negative xn negativeNorm
  refine ⟨negative, result, negCall, (subtract_call x y negative negCall).trans sumCall, ?_⟩
  change (match (do
    let l ← addExpected x.lo negative.lo .Down
    let h ← addExpected x.hi negative.hi .Up
    pure (l, h))
    with
    | none => result = .Err .Capacity
    | some (l, h) => ∃ out, result = .Ok out ∧ word out.lo = l ∧ word out.hi = h) at exactWords
  cases low : addExpected x.lo negative.lo .Down with
  | none => simpa [low] using exactWords
  | some lo =>
    cases hi : addExpected x.hi negative.hi .Up with
    | none => simpa [low, hi] using exactWords
    | some hi => simpa [low, hi, word] using exactWords

/-- The actual successful subtraction preserves canonical endpoints and encloses
each possible signed rational difference in the given input intervals. -/
theorem subtract_enclosure_outward {x y out : Enclosure} {r s : ℚ}
    (xn : NormalizedEndpoints x) (yn : NormalizedEndpoints y) (xr : Contains x r) (ys : Contains y s)
    (actual : Enclosure.subtract x y = ok (.Ok out)) :
    NormalizedEndpoints out ∧ Contains out (r - s) := by
  obtain ⟨negative, negCall, lower, upper⟩ := negate_encloses y yn.1 yn.2 ys.1 ys.2
  have sumCall : capture_roots.sum_enclosure x negative = ok (.Ok out) :=
    (subtract_call x y negative negCall).symm.trans actual
  have outward := sum_enclosure_outward xn (negate_preserves_normalization negCall yn.1 yn.2)
    xr ⟨lower, upper⟩ sumCall
  simpa only [sub_eq_add_neg] using outward

/-- The proof also applies to the exact emitted capture entry point. -/
theorem subtract_root_outward {x y out : Enclosure} {r s : ℚ}
    (xn : NormalizedEndpoints x) (yn : NormalizedEndpoints y) (xr : Contains x r) (ys : Contains y s)
    (actual : capture_roots.subtract_enclosure x y = ok (.Ok out)) :
    NormalizedEndpoints out ∧ Contains out (r - s) :=
  subtract_enclosure_outward xn yn xr ys actual

end NavierStokes3DyadicProductCapture

/-- info: 'NavierStokes3DyadicProductCapture.subtract_enclosure_returns' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms NavierStokes3DyadicProductCapture.subtract_enclosure_returns

/-- info: 'NavierStokes3DyadicProductCapture.subtract_enclosure_outward' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms NavierStokes3DyadicProductCapture.subtract_enclosure_outward

/-- info: 'NavierStokes3DyadicProductCapture.subtract_root_outward' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms NavierStokes3DyadicProductCapture.subtract_root_outward
