import Navier.Stokes3ArchivedRowMaximumCapture.ArchivedVerdict

/-! Rational continuation checks for the two archived elapsed-time quadratics. -/

namespace NavierStokes3ArchivedRowMaximumCapture.ArchivedContinuation

open Set MeasureTheory
open Navier.Stokes3Analytic Navier.Stokes3Analytic.Observation Navier.Stokes3Analytic.Reference
open TwoSlab Continuation PolynomialBarrier Lattice FinitePath Mild
open NavierStokes3ArchivedRowMaximumCapture.ArchivedCorrection
open NavierStokes3NormalJudgmentCapture.Meaning (wordValue)
open scoped ENNReal

set_option autoImplicit false

noncomputable section

private def firstDefect : ℕ → ℝ
  | 0 => 1 / 10 ^ 9
  | 1 => 1 / 10 ^ 9
  | 2 => 4704 / 1000
  | 3 => 548 / 1000
  | 4 => 494 / 1000
  | _ => 0

private def secondDefect : ℕ → ℝ
  | 0 => 562 / 10 ^ 6
  | 1 => 31508 / 10 ^ 6
  | 2 => 3948 / 1000
  | 3 => 454 / 1000
  | 4 => 385 / 1000
  | _ => 0

/-- The original first slab, with zero padding on the canonical signed order-three carrier. -/
def first : Slab where
  duration := 1 / 32
  carrier := Supplier.carrier fixtureK 3
  coeff := firstCoefficients
  massCap := ![789 / 1000, 405 / 1000, 908 / 1000, 0]
  momentCap := ![3625 / 1000, 2700 / 1000, 7198 / 1000, 0]
  defectCap := firstDefect
  tube := 1 / 1000

/-- The original second slab has independent elapsed-time coefficients. -/
def second : Slab where
  duration := 1 / 32
  carrier := Supplier.carrier fixtureK 3
  coeff := secondCoefficients
  massCap := ![801 / 1000, 399 / 1000, 798 / 1000, 0]
  momentCap := ![3708 / 1000, 2665 / 1000, 6157 / 1000, 0]
  defectCap := secondDefect
  tube := 1 / 1000

private theorem first_rate : first.growthRate (1 / 20) ≤ 7 := by
  norm_num [Slab.growthRate, Continuation.rate, Slab.velocity, Slab.moment, first, Fin.sum_univ_four,
    Matrix.cons_val_two, Matrix.cons_val_three, Matrix.vecHead, Matrix.vecTail, Matrix.cons_val_succ]

private theorem second_rate : second.growthRate (1 / 20) ≤ 36 / 5 := by
  norm_num [Slab.growthRate, Continuation.rate, Slab.velocity, Slab.moment, second, Fin.sum_univ_four,
    Matrix.cons_val_two, Matrix.cons_val_three, Matrix.vecHead, Matrix.vecTail, Matrix.cons_val_succ]

private theorem denominator_pos {α : ℝ} (rate : α ≤ 36 / 5) (q : ℕ) :
    0 < 1 - α * (1 / 32) / ((q : ℝ) + 2) := by
  rw [sub_pos, div_lt_iff₀ (by positivity : 0 < (q : ℝ) + 2)]
  have degree : (0 : ℝ) ≤ q := Nat.cast_nonneg q
  linarith

private theorem envelope_formula (α : ℝ) (δ : ℕ → ℝ) :
    envelope α (Finset.range 7) δ (1 / 32) =
      ∑ q ∈ Finset.range 7,
        δ q * (1 / 32) ^ (q + 1) / (((q : ℝ) + 1) * (1 - α * (1 / 32) / ((q : ℝ) + 2))) :=
  rfl

private theorem envelope_rate_le {α a : ℝ} (rate : α ≤ a) (upper : a ≤ 36 / 5)
    {δ : ℕ → ℝ} (nonneg : ∀ q ∈ Finset.range 7, 0 ≤ δ q) :
    envelope α (Finset.range 7) δ (1 / 32) ≤ envelope a (Finset.range 7) δ (1 / 32) := by
  simp only [envelope_formula]
  refine Finset.sum_le_sum fun q inside => ?_
  have weight := nonneg q inside
  refine div_le_div_of_nonneg_left (by positivity)
    (mul_pos (by positivity) (denominator_pos upper q)) ?_
  exact mul_le_mul_of_nonneg_left
    (sub_le_sub_left (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right rate (by norm_num))
      (by positivity)) _) (by positivity)

private theorem first_defect_check :
    envelope (first.growthRate (1 / 20)) (Finset.range 7) first.defectCap first.duration ≤ 51 / 10 ^ 6 := by
  refine (envelope_rate_le first_rate (by norm_num) (δ := firstDefect) ?_).trans ?_
  · intro q inside
    have small := Finset.mem_range.mp inside
    interval_cases q <;> norm_num [firstDefect]
  · norm_num [envelope_formula, firstDefect, Finset.sum_range_succ]

private theorem second_defect_check :
    envelope (second.growthRate (1 / 20)) (Finset.range 7) second.defectCap second.duration ≤ 80 / 10 ^ 6 := by
  refine (envelope_rate_le second_rate le_rfl (δ := secondDefect) ?_).trans ?_
  · intro q inside
    have small := Finset.mem_range.mp inside
    interval_cases q <;> norm_num [secondDefect]
  · norm_num [envelope_formula, secondDefect, Finset.sum_range_succ]

/-- The exact first-slab scalar check using the declared per-degree caps. -/
theorem first_check : first.Check (1 / 20) 0 1 (51 / 10 ^ 6) (51 / 10 ^ 6) := by
  exact ⟨fun impossible => (lt_irrefl 0 impossible).elim,
    fun q _ => denominator_pos (first_rate.trans (by norm_num)) q,
    first_defect_check, by norm_num, by norm_num [first]⟩

/-- The incoming charge is the first outgoing radius because the exact value seam is zero. -/
theorem second_check : second.Check (1 / 20) (51 / 10 ^ 6) (63 / 50) (80 / 10 ^ 6) (145 / 10 ^ 6) := by
  refine ⟨fun _ => ?_, fun q _ => denominator_pos second_rate q,
    second_defect_check, by norm_num, by norm_num [second]⟩
  have xnonneg : 0 ≤ (9 / 40 : ℝ) := by norm_num
  have order : second.growthRate (1 / 20) * second.duration ≤ 9 / 40 := by
    change second.growthRate (1 / 20) * (1 / 32) ≤ 9 / 40
    calc
      _ ≤ (36 / 5 : ℝ) * (1 / 32) := mul_le_mul_of_nonneg_right second_rate (by norm_num)
      _ = _ := by norm_num
  exact (Real.exp_le_exp.mpr order).trans
    ((exp_le_taylorUpper (n := 3) xnonneg (by norm_num) (by decide)).trans
      (by norm_num [taylorUpper, Finset.sum_range_succ, Nat.factorial]))

/-- The two verified scalar checks apply to the original mild solution once the finite
mass, moment and complete signed residual sums have been bounded per degree. -/
theorem terminal_radius {u : ℝ → Coeff}
    (firstCaps : first.Caps (1 / 20) fixtureLengths PrimarySeeds.velocity (Supplier.carrier fixtureK 1))
    (secondCaps : second.Caps (1 / 20) fixtureLengths PrimarySeeds.velocity (Supplier.carrier fixtureK 1))
    (path : PathIn 0 fixtureLengths (1 / 16) u)
    (solenoidal : ∀ t ∈ Icc 0 (1 / 16), Solenoidal fixtureLengths (u t))
    (evolution : ∀ t ∈ Icc 0 (1 / 16), u t = Local.mild (1 / 20) fixtureLengths PrimarySeeds.velocity
      (Residual.forcing (1 / 20) fixtureLengths PrimarySeeds.velocity) u t)
    (dissipation : (∫⁻ t in Ioc 0 (1 / 16), Dissipation.dissipation 0 fixtureLengths (u t)) ≠ ∞) :
    normRho 0 fixtureLengths (u (1 / 16) - endpoint) ≤ 145 / 10 ^ 6 := by
  have time : first.duration + second.duration = 1 / 16 := by norm_num [first, second]
  have seam : first.value first.duration = second.coeff 0 := archived_value_seam
  have join : (∑ l ∈ first.carrier ∪ second.carrier,
      ‖first.value first.duration l - second.coeff 0 l‖) ≤ (0 : ℝ) := by simp [seam]
  have endValue : second.value second.duration = endpoint := rfl
  have result := two_slab_error first second (by norm_num) PrimarySeeds.velocity_onCarrier archived_initial
    firstCaps secondCaps first_check second_check join (by norm_num)
    (time.symm ▸ path) (time.symm ▸ solenoidal) (time.symm ▸ evolution) (time.symm ▸ dissipation)
  simpa only [time, endValue] using result.2.2.2.2

/-- The outward signed reference upper from the archive, awaiting a same-patch enclosure proof. -/
def referenceUpper : ℝ := 26611575383179776647422002906738025 / 2 ^ 120

private theorem centre_value : (wordValue primaryFineWord : ℝ) = 3194333133229177 / 144115188075855872 := by
  let W := primaryFineWord
  have sign : W.val / 2 ^ 63 = 0 := by decide
  have exponent : Navier.SourceProofs.Word.exponent W = 1017 := by decide
  have fraction : Navier.SourceProofs.Word.fraction W = 1885066639087858 := by decide
  have magnitude : Navier.SourceProofs.Word.magnitude W = 6388666266458354 * 2 ^ 1016 := by
    rw [Navier.SourceProofs.Word.magnitude, exponent, if_neg (by decide), fraction]
    rw [show (1017 : ℕ) - 1 = 1016 by decide,
      show (2 : ℕ) ^ 52 + 1885066639087858 = 6388666266458354 by decide]
  change (wordValue W : ℝ) = _
  rw [wordValue, if_pos sign, magnitude]
  simp only [Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat, Rat.cast_div, Rat.cast_mul,
    Rat.cast_pow, Rat.cast_ofNat]
  rw [show (1074 : ℕ) = 58 + 1016 by decide, pow_add, mul_div_mul_right _ _ (by positivity)]
  norm_num

private def widen (r : ℝ) : ℝ := (863 / 1000 : ℝ) * r + (12 / 25 : ℝ) * r ^ 2

/-- The archived signed upper and checked continuation radius leave strict fine-high margin. -/
theorem fine_high_margin {upper : ℝ} (reference : upper ≤ referenceUpper) :
    (19 / 10 ^ 6 : ℝ) < (wordValue primaryFineWord : ℝ) - 1 / 500 - (upper + widen (145 / 10 ^ 6)) := by
  rw [centre_value]
  unfold referenceUpper at reference
  norm_num [widen] at reference ⊢
  linarith

/-- A coarser directed upper leaves room for the finite evaluator's outward rounding. -/
theorem fine_high_margin_of_rounded_upper {upper : ℝ} (reference : upper ≤ 20020325 / 10 ^ 9) :
    (19668 / 10 ^ 9 : ℝ) < (wordValue primaryFineWord : ℝ) - 1 / 500 - (upper + widen (145 / 10 ^ 6)) := by
  rw [centre_value]
  norm_num [widen] at reference ⊢
  linarith

/-- A picounit bracket on the radius budget from the same fine word, upper and price. -/
theorem fine_high_radius_bracket :
    referenceUpper + widen (167787964 / 10 ^ 12) < (wordValue primaryFineWord : ℝ) - 1 / 500 ∧
    (wordValue primaryFineWord : ℝ) - 1 / 500 < referenceUpper + widen (167787965 / 10 ^ 12) := by
  rw [centre_value]
  norm_num [referenceUpper, widen]

end
end NavierStokes3ArchivedRowMaximumCapture.ArchivedContinuation

/-- info: 'NavierStokes3ArchivedRowMaximumCapture.ArchivedContinuation.first_check' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms NavierStokes3ArchivedRowMaximumCapture.ArchivedContinuation.first_check

/-- info: 'NavierStokes3ArchivedRowMaximumCapture.ArchivedContinuation.second_check' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms NavierStokes3ArchivedRowMaximumCapture.ArchivedContinuation.second_check

/-- info: 'NavierStokes3ArchivedRowMaximumCapture.ArchivedContinuation.terminal_radius' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms NavierStokes3ArchivedRowMaximumCapture.ArchivedContinuation.terminal_radius

/-- info: 'NavierStokes3ArchivedRowMaximumCapture.ArchivedContinuation.fine_high_margin' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms NavierStokes3ArchivedRowMaximumCapture.ArchivedContinuation.fine_high_margin

/-- info: 'NavierStokes3ArchivedRowMaximumCapture.ArchivedContinuation.fine_high_margin_of_rounded_upper' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms NavierStokes3ArchivedRowMaximumCapture.ArchivedContinuation.fine_high_margin_of_rounded_upper

/-- info: 'NavierStokes3ArchivedRowMaximumCapture.ArchivedContinuation.fine_high_radius_bracket' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms NavierStokes3ArchivedRowMaximumCapture.ArchivedContinuation.fine_high_radius_bracket
