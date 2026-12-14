import Navier.Stokes3DyadicShiftCapture.Shift
import Mathlib.Algebra.Order.Field.Power

/-! Interval consequences of exact dyadic shifts and negation. -/

open Aeneas Aeneas.Std Result

namespace NavierStokes3DyadicShiftCapture

open cartesian.stokes3.certificate.dyadic

/-- The native zero convention and mantissa range, shared across captures. -/
def NormalizedWord (m : I128) (e : I32) : Prop :=
  if m.val = 0 then e.val = 0 else 2 ^ 119 ≤ m.val.natAbs ∧ m.val.natAbs < 2 ^ 120

private theorem not_minimum {m : I128} {e : I32} (normal : NormalizedWord m e) :
    m ≠ IScalar.min .I128 := by
  intro h
  replace h : m.val = I128.min := h.trans IScalar.min_IScalarTy_I128_eq
  rw [I128.min_eq] at h
  simp [NormalizedWord, h] at normal

theorem normalized_of_shift {x y : cartesian.stokes3.certificate.dyadic.Dyadic} {s : I32}
    (normal : NormalizedWord x.mantissa x.exponent) (shifted : shiftMeaning x s (.Ok y)) :
    NormalizedWord y.mantissa y.exponent := by
  obtain ⟨same, ⟨_, exponent⟩ | ⟨nonzero, _⟩⟩ := shifted
  · simpa [same, exponent] using normal
  · have nonzeroVal : x.mantissa.val ≠ 0 := by
      intro h
      apply nonzero
      apply IScalar.eq_of_val_eq
      simpa using h
    simpa [NormalizedWord, same, nonzeroVal] using normal

/-- Negation preserves both the canonical zero and the magnitude range. -/
theorem normalized_of_negation {m n : I128} {e : I32} (normal : NormalizedWord m e)
    (negated : n.val = -m.val) : NormalizedWord n e := by
  simpa [NormalizedWord, negated] using normal

theorem shift_preserves_normalization {x y : Enclosure} {s : I32}
    (actual : capture_roots.shift_enclosure x s = ok (.Ok y))
    (lo : NormalizedWord x.lo.mantissa x.lo.exponent)
    (hi : NormalizedWord x.hi.mantissa x.hi.exponent) :
    NormalizedWord y.lo.mantissa y.lo.exponent ∧ NormalizedWord y.hi.mantissa y.hi.exponent := by
  obtain ⟨result, called, meaning⟩ := shift_enclosure_spec x s
  rw [actual] at called
  cases called
  exact ⟨normalized_of_shift lo meaning.1, normalized_of_shift hi meaning.2⟩

theorem shift_encloses {x y : Enclosure} {s : I32} {z : ℚ}
    (actual : capture_roots.shift_enclosure x s = ok (.Ok y))
    (lo : value x.lo ≤ z) (hi : z ≤ value x.hi) :
    value y.lo ≤ z * (2 : ℚ) ^ s.val ∧ z * (2 : ℚ) ^ s.val ≤ value y.hi := by
  obtain ⟨result, called, meaning⟩ := shift_enclosure_spec x s
  rw [actual] at called
  cases called
  have nonneg : 0 ≤ (2 : ℚ) ^ s.val := le_of_lt (zpow_pos (by decide) _)
  exact ⟨(value_of_shift meaning.1).le.trans (mul_le_mul_of_nonneg_right lo nonneg),
    (mul_le_mul_of_nonneg_right hi nonneg).trans (value_of_shift meaning.2).symm.le⟩

theorem negate_encloses (x : Enclosure) {z : ℚ}
    (normalLo : NormalizedWord x.lo.mantissa x.lo.exponent)
    (normalHi : NormalizedWord x.hi.mantissa x.hi.exponent)
    (lo : value x.lo ≤ z) (hi : z ≤ value x.hi) :
    ∃ y, capture_roots.negate_enclosure x = ok y ∧ value y.lo ≤ -z ∧ -z ≤ value y.hi := by
  obtain ⟨y, actual, low, high⟩ := negate_enclosure_spec x (not_minimum normalLo) (not_minimum normalHi)
  exact ⟨y, actual, low.le.trans (neg_le_neg hi), (neg_le_neg lo).trans high.symm.le⟩

theorem negate_preserves_normalization {x y : Enclosure}
    (actual : capture_roots.negate_enclosure x = ok y)
    (lo : NormalizedWord x.lo.mantissa x.lo.exponent)
    (hi : NormalizedWord x.hi.mantissa x.hi.exponent) :
    NormalizedWord y.lo.mantissa y.lo.exponent ∧ NormalizedWord y.hi.mantissa y.hi.exponent := by
  obtain ⟨l, calledLo, exponentLo, negLo⟩ := negate_dyadic x.hi (not_minimum hi)
  obtain ⟨h, calledHi, exponentHi, negHi⟩ := negate_dyadic x.lo (not_minimum lo)
  have called : capture_roots.negate_enclosure x = ok (⟨l, h⟩ : Enclosure) := by
    simp [capture_roots.negate_enclosure, Enclosure.negate, calledLo, calledHi]
  rw [actual] at called
  cases called
  exact ⟨exponentLo.symm ▸ normalized_of_negation hi negLo,
    exponentHi.symm ▸ normalized_of_negation lo negHi⟩

/-- info: 'NavierStokes3DyadicShiftCapture.normalized_of_shift' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms normalized_of_shift

/-- info: 'NavierStokes3DyadicShiftCapture.shift_preserves_normalization' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms shift_preserves_normalization

/-- info: 'NavierStokes3DyadicShiftCapture.shift_encloses' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms shift_encloses

/-- info: 'NavierStokes3DyadicShiftCapture.negate_encloses' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms negate_encloses

/-- info: 'NavierStokes3DyadicShiftCapture.negate_preserves_normalization' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms negate_preserves_normalization

end NavierStokes3DyadicShiftCapture
