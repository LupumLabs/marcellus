import Navier.Arithmetic.ResidueSign.FractionalEnclosure

/-! Model obligations for the native source bounds and retained word schedule. -/

namespace Navier.Arithmetic.ResidueSign.NativeReplay

open RationalCancellation

set_option autoImplicit false

/-- The absolute numerator majorant uses the same denominator product as replay. -/
def magnitudeStep (s : ℕ × ℕ) (a : Term) : ℕ × ℕ :=
  (s.1 * a.den, s.2 * a.den + a.num.natAbs * s.1)

def productBound (xs : List Term) (candidate : Term) : ℕ :=
  (magnitudeStep (xs.foldl magnitudeStep (1, 0)) candidate).2

private theorem fold_bound (xs : List Term) (state : ℤ × ℤ) (bound : ℕ × ℕ)
    (denominator : state.1 = (bound.1 : ℤ)) (numerator : state.2.natAbs ≤ bound.2) :
    (xs.foldl step state).1 = ((xs.foldl magnitudeStep bound).1 : ℤ) ∧
      (xs.foldl step state).2.natAbs ≤ (xs.foldl magnitudeStep bound).2 := by
  induction xs generalizing state bound with
  | nil => exact ⟨denominator, numerator⟩
  | cons a xs ih =>
    simp only [List.foldl_cons]
    apply ih
    · simp [step, magnitudeStep, denominator]
    · unfold step magnitudeStep
      refine (Int.natAbs_add_le _ _).trans ?_
      simp only [Int.natAbs_mul, Int.natAbs_natCast, denominator]
      exact Nat.add_le_add_right (Nat.mul_le_mul_right a.den numerator) _

theorem product_bound (xs : List Term) (candidate : Term) :
    (discrepancy ℤ xs candidate).natAbs ≤ productBound xs candidate := by
  obtain ⟨denominator, numerator⟩ := fold_bound xs (1, 0) (1, 0) (by simp) (by simp)
  unfold discrepancy fold productBound magnitudeStep
  rw [sub_eq_add_neg]
  refine (Int.natAbs_add_le _ _).trans ?_
  simp only [Int.natAbs_neg, Int.natAbs_mul, Int.natAbs_natCast, denominator]
  rw [mul_comm candidate.den]
  exact Nat.add_le_add_right (Nat.mul_le_mul_right candidate.den numerator) _

private theorem sum_natAbs_le (values : List ℤ) :
    values.sum.natAbs ≤ (values.map Int.natAbs).sum := by
  induction values with
  | nil => simp
  | cons v vs ih =>
    simp only [List.sum_cons, List.map_cons]
    exact (Int.natAbs_add_le v vs.sum).trans (Nat.add_le_add_left ih v.natAbs)

/-- Common-scale admission sums absolute contributions after exact division. -/
def commonBound (xs : List Term) (candidate : Term) (scale : ℕ) : ℕ :=
  ((signedTerms xs candidate).map fun a => a.num.natAbs * (scale / a.den)).sum

theorem common_bound (xs : List Term) (candidate : Term) (scale : ℕ)
    (positive : 0 < scale) (divides : ∀ a ∈ signedTerms xs candidate, a.den ∣ scale) :
    (commonScale xs candidate scale positive divides).integer.natAbs ≤ commonBound xs candidate scale := by
  have cleared_abs (a : Term) : (cleared scale a).natAbs = a.num.natAbs * (scale / a.den) := by
    simp only [cleared, Int.natAbs_mul, Int.natAbs_natCast]
  simpa only [commonScale, commonBound, List.map_map, Function.comp_def, cleared_abs] using
    sum_natAbs_le ((signedTerms xs candidate).map (cleared scale))

/-- A retained lane starts with the inverse-weighted residue. -/
def retainedWeight (modulus seed : ℕ) : ℕ → ℕ
  | 0 => seed % modulus
  | n + 1 =>
    let weight := retainedWeight modulus seed n
    addModulo modulus weight weight

theorem retained_weight {modulus : ℕ} (positive : 0 < modulus) (seed round : ℕ) :
    retainedWeight modulus seed round = (2 ^ round * seed) % modulus := by
  induction round with
  | zero => simp [retainedWeight]
  | succ round ih =>
    rw [retainedWeight, ih, addModulo_spec (Nat.mod_lt _ positive) (Nat.mod_lt _ positive),
      Nat.mod_add_mod, Nat.add_mod_mod]
    congr 1
    rw [pow_succ]
    ring

theorem retained_anchor {k : ℕ} (moduli residues inverses : Fin k → ℕ)
    (positive : ∀ i, 0 < moduli i) (precision round : ℕ) :
    (∑ i, (quotientBits (moduli i)
      (retainedWeight (moduli i) (residues i * inverses i) round) precision).1) % 2 ^ precision =
      roundAnchor moduli (fun i => (2 ^ round * residues i) % moduli i) inverses precision := by
  unfold roundAnchor
  apply congrArg (fun sum : ℕ => sum % 2 ^ precision)
  apply Finset.sum_congr rfl
  intro i _
  have same : retainedWeight (moduli i) (residues i * inverses i) round =
      (((2 ^ round * residues i) % moduli i) * inverses i) % moduli i := by
    rw [retained_weight (positive i), ← mul_assoc]
    exact ((Nat.mod_modEq (2 ^ round * residues i) (moduli i)).mul_right (inverses i)).symm
  exact congrArg (fun weight => (quotientBits (moduli i) weight precision).1) same

end Navier.Arithmetic.ResidueSign.NativeReplay
