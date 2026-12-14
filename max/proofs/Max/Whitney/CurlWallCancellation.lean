import Mathlib.Topology.Algebra.Polynomial
import Mathlib.Topology.Order.DenselyOrdered

/-! Real wall values of reduced rational functions with rational coefficients. -/

namespace Max.CurlWallCancellation

open Filter Polynomial Set
open scoped Topology

set_option autoImplicit false

private theorem coprime_eval_ne_zero_of_eval_eq_zero {P Q : ℚ[X]} (hcoprime : IsCoprime P Q)
    {x : ℝ} (hQ : aeval x Q = 0) : aeval x P ≠ 0 := by
  obtain ⟨U, V, hbezout⟩ := hcoprime
  intro hP
  have heval := congrArg (fun p : ℚ[X] => aeval x p) hbezout
  simp [hP, hQ] at heval

/-- A reduced quotient bounded on a set has nonzero denominator at every real closure point. -/
theorem eval_denominator_ne_zero_of_bounded_quotient (P Q : ℚ[X]) (hcoprime : IsCoprime P Q)
    {S : Set ℝ} {wall bound : ℝ} (hwall : wall ∈ closure S)
    (hden : ∀ x ∈ S, aeval x Q ≠ 0)
    (hbound : ∀ x ∈ S, |aeval x P / aeval x Q| ≤ bound) : aeval wall Q ≠ 0 := by
  have hPcont : Continuous (fun x : ℝ => aeval x P) := P.continuous_aeval
  have hQcont : Continuous (fun x : ℝ => aeval x Q) := Q.continuous_aeval
  have hclosed : IsClosed {x : ℝ | |aeval x P| ≤ bound * |aeval x Q|} :=
    isClosed_le hPcont.abs (continuous_const.mul hQcont.abs)
  have hsubset : S ⊆ {x : ℝ | |aeval x P| ≤ bound * |aeval x Q|} := by
    intro x hx
    have hb := hbound x hx
    rw [abs_div] at hb
    exact (div_le_iff₀ (abs_pos.mpr (hden x hx))).mp hb
  have hwallBound : |aeval wall P| ≤ bound * |aeval wall Q| :=
    closure_minimal hsubset hclosed hwall
  intro hQwall
  have hPwall : aeval wall P = 0 := by
    apply abs_eq_zero.mp
    exact le_antisymm (by simpa [hQwall] using hwallBound) (abs_nonneg _)
  exact coprime_eval_ne_zero_of_eval_eq_zero hcoprime hQwall hPwall

/-- A continuous scalar entry agreeing with a reduced quotient has its exact quotient value at the
wall. Continuity is needed only within the approaching set at that point. -/
theorem eval_at_wall_of_continuous_agreement (P Q : ℚ[X]) (hcoprime : IsCoprime P Q)
    {S : Set ℝ} {wall : ℝ} {f : ℝ → ℝ} (hwall : wall ∈ closure S)
    (hden : ∀ x ∈ S, aeval x Q ≠ 0) (hf : ContinuousWithinAt f S wall)
    (hagree : EqOn f (fun x => aeval x P / aeval x Q) S) :
    aeval wall Q ≠ 0 ∧ f wall = aeval wall P / aeval wall Q := by
  have hproduct : EqOn (fun x => f x * aeval x Q) (fun x => aeval x P) S := by
    intro x hx
    exact (eq_div_iff (hden x hx)).mp (hagree hx)
  haveI : (𝓝[S] wall).NeBot := mem_closure_iff_nhdsWithin_neBot.mp hwall
  have hwallProduct : f wall * aeval wall Q = aeval wall P :=
    tendsto_nhds_unique_of_eventuallyEq (hf.mul Q.continuousWithinAt_aeval)
      P.continuousWithinAt_aeval (hproduct.eventuallyEq_of_mem self_mem_nhdsWithin)
  have hQwall : aeval wall Q ≠ 0 := by
    intro hQwall
    have hPwall : aeval wall P = 0 := by simpa [hQwall] using hwallProduct.symm
    exact coprime_eval_ne_zero_of_eval_eq_zero hcoprime hQwall hPwall
  exact ⟨hQwall, (eq_div_iff hQwall).mpr hwallProduct⟩

/-- Before reduction, the quotient `X / X` equals one on the chamber to the right of zero but its
denominator vanishes at the wall. -/
theorem unreduced_X_div_X_wall :
    (0 : ℝ) ∈ closure (Ioo (0 : ℝ) 1) ∧
      (∀ x ∈ Ioo (0 : ℝ) 1, aeval x (X : ℚ[X]) ≠ 0 ∧
        aeval x (X : ℚ[X]) / aeval x (X : ℚ[X]) = 1) ∧
      aeval (0 : ℝ) (X : ℚ[X]) = 0 ∧ ¬ IsCoprime (X : ℚ[X]) X := by
  have hzero : aeval (0 : ℝ) (X : ℚ[X]) = 0 := by simp
  refine ⟨?_, ?_, hzero, fun h => coprime_eval_ne_zero_of_eval_eq_zero h hzero hzero⟩
  · rw [closure_Ioo zero_ne_one]
    exact ⟨le_rfl, zero_le_one⟩
  · intro x hx
    have hx0 : x ≠ 0 := hx.1.ne'
    simp [hx0]

end Max.CurlWallCancellation

/-- info: 'Max.CurlWallCancellation.eval_denominator_ne_zero_of_bounded_quotient' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Max.CurlWallCancellation.eval_denominator_ne_zero_of_bounded_quotient

/-- info: 'Max.CurlWallCancellation.eval_at_wall_of_continuous_agreement' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Max.CurlWallCancellation.eval_at_wall_of_continuous_agreement

/-- info: 'Max.CurlWallCancellation.unreduced_X_div_X_wall' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Max.CurlWallCancellation.unreduced_X_div_X_wall
