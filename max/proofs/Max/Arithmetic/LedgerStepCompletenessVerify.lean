import Max.Arithmetic.LedgerStepCompletenessControls
import Max.Arithmetic.LedgerStepCaptureVerifyCertificate

/-!
# Completeness limits through the captured public entry

`verify_spec` makes the extracted `max::ledger_step::verify` return the model verdict on the
decoded step, so the facts of `Max.LedgerStepCompleteness` hold for every accepted public step.
`decodeStep_denominators_lt`: the decoded factor denominators of a public step are below `2 ^ 64`,
because the public fields are `NonZeroU64`.

`pairCertificate_of_verify_of_le`: an accepted public step certifies every real coefficient at
least its decoded coefficient, under the span, Gram, residual and read hypotheses of
`pairCertificate_of_verify` and nothing else, so a caller needs no second replay for a larger
coefficient. `kernel_of_verify` and `excess_eq_zero_of_verify` restate `kernel_of_check` and
`excess_eq_zero_of_kernel` for the decoded step. `row_dominant_of_verify`: if `W i i` for the first
coordinate `i` is below `1 / (2 ^ 64 - 1)`, acceptance forces the first row of `W` to be
diagonally dominant.

`tiny_refused_verify`, `singular_refused_verify` and `order_refused_verify`: for every public step
`s` with `SameData (decodeStep s) t` for `t` one of `tiny`, `singular` or `order` of
`Max.LedgerStepCompletenessControls`, whatever its factor, `verify` does not return an accepted
result. `SameData` compares encodings, not rational values: the dimension and every numerator and
denominator of `G`, `D`, `h`, the weight and the coefficient must equal those of the fixture. A
step with the same rational tables in another encoding, such as a coefficient with both fields
doubled, is not covered.
-/

namespace Max.LedgerStepCapture

open Matrix MaxLedgerStepSource RemeshingProjectionCycle RemeshingProjectionLedger
open RemeshingProjectionLedgerForm Max.LedgerStepReplay
open Aeneas.Std (Result UScalar)
open scoped InnerProductSpace

set_option autoImplicit false

/-- The decoded lower and pivot denominators of a public step are below `2 ^ 64`. -/
theorem decodeStep_denominators_lt (s : ledger_step.Step) :
    ((decodeStep s).lower.denominator : ℕ) < 2 ^ 64 ∧
      ((decodeStep s).pivots.denominator : ℕ) < 2 ^ 64 := by
  have lower : ((decodeStep s).lower.denominator : ℕ) =
      (Subtype.val s.factor.lower.denominator).val := decode_pnat (nonzero_val _)
  have pivots : ((decodeStep s).pivots.denominator : ℕ) =
      (Subtype.val s.factor.pivots.denominator).val := decode_pnat (nonzero_val _)
  rw [lower, pivots]
  exact ⟨UScalar.hBounds _, UScalar.hBounds _⟩

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]

/-- Let the extracted `verify` accept the public step `s`, and let the decoded `G`, `D` and `h` of
`s` be the Gram table of `ψ`, the Gram table of its `target` residuals and their reads by `e`,
where the combinations of `ψ` include every field fixed by `source` and orthogonal to the common
space. Then the pair has the static certificate with every real coefficient `c` at least the
decoded coefficient of `s`. -/
theorem pairCertificate_of_verify_of_le {source target common : Projection H} {e : H}
    {s : ledger_step.Step} {a : ledger_step.Admitted} {c : ℝ}
    (accepted : ledger_step.verify s = Result.ok (.Ok a)) (le : (decodeStep s).coefficient ≤ c)
    (ψ : Fin (decodeStep s).dimension → H)
    (spans : ∀ y, source y = y → common y = 0 →
      ∃ u : Fin (decodeStep s).dimension → ℝ, ∑ i, u i • ψ i = y)
    (gram : ∀ i j, ⟪ψ i, ψ j⟫_ℝ = (decodeStep s).gram.square (decodeStep s).dimension i j)
    (residual : ∀ i j, ⟪ψ i - target (ψ i), ψ j - target (ψ j)⟫_ℝ =
      (decodeStep s).residual.square (decodeStep s).dimension i j)
    (read : ∀ i,
      ⟪e, ψ i - target (ψ i)⟫_ℝ = (decodeStep s).read.vector (decodeStep s).dimension i) :
    PairCertificate source target common e c :=
  pairCertificate_mono (pairCertificate_of_verify accepted ψ spans gram residual read) le

/-- `kernel_of_check` for an accepted public step `s` and a rational `v` with `W v = 0` for the
decoded `W` of `s`. -/
theorem kernel_of_verify {s : ledger_step.Step} {a : ledger_step.Admitted}
    (accepted : ledger_step.verify s = Result.ok (.Ok a))
    {v : Fin (decodeStep s).dimension → ℚ} (kernel : (decodeStep s).form (K := ℚ) *ᵥ v = 0) :
    (decodeStep s).excess (K := ℚ) *ᵥ v = 0 ∧
      (∀ k, (decodeStep s).pivots.vector (K := ℚ) (decodeStep s).dimension k *
        (((decodeStep s).lower.square (K := ℚ) (decodeStep s).dimension)ᵀ *ᵥ v) k = 0) ∧
      (∀ i j, i ≠ j → 0 < (decodeStep s).excess (K := ℚ) i j → v i = -v j) ∧
      (∀ i j, i ≠ j → (decodeStep s).excess (K := ℚ) i j < 0 → v i = v j) ∧
      ∀ i, v i ≠ 0 → ∑ j, (if i = j then 0 else |(decodeStep s).excess (K := ℚ) i j|) =
        (decodeStep s).excess i i :=
  kernel_of_check (check_of_verify accepted) kernel

/-- `excess_eq_zero_of_kernel` for an accepted public step: a rational kernel vector of the decoded
`W` with no zero entry and pairwise distinct absolute values forces `W = L diag(d) Lᵀ`. -/
theorem excess_eq_zero_of_verify {s : ledger_step.Step} {a : ledger_step.Admitted}
    (accepted : ledger_step.verify s = Result.ok (.Ok a))
    {v : Fin (decodeStep s).dimension → ℚ} (kernel : (decodeStep s).form (K := ℚ) *ᵥ v = 0)
    (support : ∀ i, v i ≠ 0) (distinct : ∀ i j, i ≠ j → |v i| ≠ |v j|) :
    (decodeStep s).excess (K := ℚ) = 0 ∧
      (decodeStep s).form (K := ℚ) = (decodeStep s).lower.square (decodeStep s).dimension *
        diagonal ((decodeStep s).pivots.vector (decodeStep s).dimension) *
        ((decodeStep s).lower.square (decodeStep s).dimension)ᵀ :=
  excess_eq_zero_of_kernel (check_of_verify accepted) kernel support distinct

/-- Let the extracted `verify` accept the public step `s`, let `i` be the first coordinate and let
`W i i * (2 ^ 64 - 1) < 1` for the decoded `W`. Then the first row of `W` is diagonally
dominant. -/
theorem row_dominant_of_verify {s : ledger_step.Step} {a : ledger_step.Admitted}
    (accepted : ledger_step.verify s = Result.ok (.Ok a)) (i : Fin (decodeStep s).dimension)
    (first : i.val = 0) (below : (decodeStep s).form (K := ℚ) i i * (2 ^ 64 - 1) < 1) :
    ∑ j, (if i = j then 0 else |(decodeStep s).form (K := ℚ) i j|) ≤ (decodeStep s).form i i := by
  refine row_dominant_of_check (check_of_verify accepted) i first ?_
  have grid : (((decodeStep s).pivots.denominator : ℕ) : ℚ) + 1 ≤ 2 ^ 64 := by
    have : ((decodeStep s).pivots.denominator : ℕ) + 1 ≤ 2 ^ 64 := (decodeStep_denominators_lt s).2
    exact_mod_cast this
  have positive : (0 : ℚ) < ((decodeStep s).pivots.denominator : ℕ) := by positivity
  rcases le_or_gt ((decodeStep s).form (K := ℚ) i i) 0 with nonpos | pos
  · nlinarith
  · nlinarith

/-- For every public step whose dimension and whose numerators and denominators of `G`, `D`, `h`,
the weight and the coefficient equal those of `tiny` field by field (`SameData`), whatever its
factor, the extracted `verify` does not accept. Other encodings of the same rational tables are
not covered. -/
theorem tiny_refused_verify (s : ledger_step.Step) (data : SameData (decodeStep s) tiny)
    (a : ledger_step.Admitted) : ledger_step.verify s ≠ Result.ok (.Ok a) := by
  intro accepted
  have checked := check_of_verify accepted
  rw [eq_with_of_sameData data] at checked
  exact tiny_refused _ _ (lt_of_lt_of_le (decodeStep_denominators_lt s).2 (by norm_num)) checked

/-- For every public step whose dimension and whose numerators and denominators of `G`, `D`, `h`,
the weight and the coefficient equal those of `singular` field by field (`SameData`), whatever its
factor, the extracted `verify` does not accept. Other encodings of the same rational tables are
not covered. -/
theorem singular_refused_verify (s : ledger_step.Step) (data : SameData (decodeStep s) singular)
    (a : ledger_step.Admitted) : ledger_step.verify s ≠ Result.ok (.Ok a) := by
  intro accepted
  have checked := check_of_verify accepted
  rw [eq_with_of_sameData data] at checked
  exact singular_refused _ _ (lt_of_lt_of_le (decodeStep_denominators_lt s).1 (by norm_num))
    checked

/-- For every public step whose dimension and whose numerators and denominators of `G`, `D`, `h`,
the weight and the coefficient equal those of `order` field by field (`SameData`), whatever its
factor, the extracted `verify` does not accept. Other encodings of the same rational tables are
not covered. -/
theorem order_refused_verify (s : ledger_step.Step) (data : SameData (decodeStep s) order)
    (a : ledger_step.Admitted) : ledger_step.verify s ≠ Result.ok (.Ok a) := by
  intro accepted
  have checked := check_of_verify accepted
  rw [eq_with_of_sameData data] at checked
  exact order_refused _ _ (lt_of_lt_of_le (decodeStep_denominators_lt s).2 (by norm_num)) checked

end Max.LedgerStepCapture

/-- info: 'Max.LedgerStepCapture.pairCertificate_of_verify_of_le' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Max.LedgerStepCapture.pairCertificate_of_verify_of_le

/-- info: 'Max.LedgerStepCapture.excess_eq_zero_of_verify' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Max.LedgerStepCapture.excess_eq_zero_of_verify

/-- info: 'Max.LedgerStepCapture.row_dominant_of_verify' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Max.LedgerStepCapture.row_dominant_of_verify

/-- info: 'Max.LedgerStepCapture.tiny_refused_verify' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Max.LedgerStepCapture.tiny_refused_verify

/-- info: 'Max.LedgerStepCapture.singular_refused_verify' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Max.LedgerStepCapture.singular_refused_verify

/-- info: 'Max.LedgerStepCapture.order_refused_verify' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Max.LedgerStepCapture.order_refused_verify
