import Navier.Analysis.ShearFlow
import Mathlib.Algebra.Module.ZLattice.Summable
import Mathlib.Analysis.Normed.Ring.InfiniteSum
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.FieldSimp

/-!
# Absolute convergence of the three-dimensional convection form

One derivative falls on the middle field. The other two fields supply
one Sobolev weight each. A translated inverse-weight product is bounded
by the average of two inverse squares, summable in three dimensions.
-/

namespace Navier.Shear.Nonlinear.Fourier

set_option autoImplicit false
noncomputable section

private abbrev Grid := Submodule.span ℤ (Set.range (Pi.basisFun ℝ (Fin 3)))

private def coord (l : Wave) : Fin 3 → ℤ := ![l.1, l.2.1, l.2.2]

private def grid (l : Wave) : Grid :=
  ⟨fun j => (coord l j : ℝ),
    ((Pi.basisFun ℝ (Fin 3)).mem_span_iff_repr_mem ℤ _).mpr fun j =>
      ⟨coord l j, by simp⟩⟩

private theorem grid_injective : Function.Injective grid := by
  intro l m h
  have hc (j : Fin 3) : coord l j = coord m j := by
    have e : (coord l j : ℝ) = (coord m j : ℝ) := congrArg (fun p : Grid => p.val j) h
    exact_mod_cast e
  exact Prod.ext (hc 0) (Prod.ext (hc 1) (hc 2))

private theorem grid_sq (l : Wave) : ‖grid l‖^2 ≤ 1 + weight l := by
  have h : ‖grid l‖ ≤ Real.sqrt (1 + weight l) := by
    change ‖(grid l).val‖ ≤ _
    rw [pi_norm_le_iff_of_nonneg (Real.sqrt_nonneg _)]
    intro j
    change ‖(coord l j : ℝ)‖ ≤ _
    apply Real.le_sqrt_of_sq_le
    rw [Real.norm_eq_abs, sq_abs]
    have h0 : coord l 0 = l.1 := rfl
    have h1 : coord l 1 = l.2.1 := rfl
    have h2 : coord l 2 = l.2.2 := rfl
    fin_cases j <;> simp [h0, h1, h2, weight] <;>
      linarith [sq_nonneg (l.1 : ℝ), sq_nonneg (l.2.1 : ℝ), sq_nonneg (l.2.2 : ℝ)]
  exact (pow_le_pow_left₀ (norm_nonneg _) h 2).trans_eq
    (Real.sq_sqrt (by unfold weight; positivity))

theorem inverse_weight_sum : Summable fun l : Wave => ((1 + weight l)⁻¹)^2 := by
  have hr : Module.finrank ℤ Grid < 4 := by
    rw [ZLattice.rank ℝ, Module.finrank_fintype_fun_eq_card]
    decide
  have hs := (ZLattice.summable_norm_pow_inv Grid 4 hr).comp_injective grid_injective
  refine hs.of_norm_bounded_eventually ?_
  filter_upwards [Filter.eventually_cofinite_ne (0 : Wave)] with l hl
  have hp : 0 < ‖grid l‖ := by
    apply norm_pos_iff.mpr
    intro h
    apply hl
    apply grid_injective
    rw [h]
    ext j
    change (0 : ℝ) = (coord 0 j : ℝ)
    rw [show coord 0 j = 0 by fin_cases j <;> rfl, Int.cast_zero]
  change ‖((1 + weight l)⁻¹)^2‖ ≤ ‖grid l‖⁻¹ ^ 4
  rw [Real.norm_of_nonneg (sq_nonneg _), show 4 = 2 * 2 by decide, pow_mul, inv_pow ‖grid l‖]
  apply pow_le_pow_left₀ (by unfold weight; positivity)
  simpa only [one_div] using one_div_le_one_div_of_le (by positivity) (grid_sq l)

private theorem weighted_product (a b c u v : ℝ) (hu : 0 < u) (hv : 0 < v) :
    a * b * c ≤ (u * a^2) * (v * c^2) + ((u⁻¹)^2 * b^2 + (v⁻¹)^2 * b^2) := by
  have h₁ : 2 * (a * b * c) ≤ (u * a^2) * (v * c^2) + u⁻¹ * v⁻¹ * b^2 := by
    field_simp
    nlinarith only [sq_nonneg (u * v * a * c - b)]
  have h₂ : 2 * (u⁻¹ * v⁻¹ * b^2) ≤ (u⁻¹)^2 * b^2 + (v⁻¹)^2 * b^2 := by
    nlinarith only [sq_nonneg ((u⁻¹ - v⁻¹) * b)]
  linarith only [h₁, h₂, show 0 ≤ (u * a^2) * (v * c^2) by positivity,
    show 0 ≤ u⁻¹ * v⁻¹ * b^2 by positivity]

/-- Absolute triple products with a single derivative in the middle slot. -/
theorem transport_product (a b c : Wave → ℝ)
    (ha : Summable fun l => (1 + weight l) * (a l)^2)
    (hb : Summable fun m => (b m)^2)
    (hc : Summable fun l => (1 + weight l) * (c l)^2)
    (hn : ∀ l m, 0 ≤ a l * b m * c (l + m)) :
    Summable fun r : Wave × Wave => a r.1 * b r.2 * c (r.1 + r.2) := by
  have h₁ : Function.Injective (fun r : Wave × Wave => (r.1, r.1 + r.2)) := by
    rintro ⟨l,m⟩ ⟨j,k⟩ h
    obtain ⟨rfl, hmk⟩ := Prod.mk.inj h
    exact Prod.ext rfl (add_left_cancel hmk)
  have h₂ : Function.Injective (fun r : Wave × Wave => (r.1 + r.2, r.2)) := by
    rintro ⟨l,m⟩ ⟨j,k⟩ h
    obtain ⟨hlj, rfl⟩ := Prod.mk.inj h
    exact Prod.ext (add_right_cancel hlj) rfl
  have hu (l : Wave) : 0 < 1 + weight l := by unfold weight; positivity
  have hac := (ha.mul_of_nonneg hc
    (fun l => mul_nonneg (hu l).le (sq_nonneg _))
    (fun l => mul_nonneg (hu l).le (sq_nonneg _))).comp_injective h₁
  have hi := inverse_weight_sum.mul_of_nonneg hb (fun _ => sq_nonneg _) (fun _ => sq_nonneg _)
  exact (hac.add (hi.add (hi.comp_injective h₂))).of_nonneg_of_le
    (fun r => hn _ _) (fun r => weighted_product _ _ _ _ _ (hu _) (hu _))

end
end Navier.Shear.Nonlinear.Fourier

/-- info: 'Navier.Shear.Nonlinear.Fourier.inverse_weight_sum' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Shear.Nonlinear.Fourier.inverse_weight_sum

/-- info: 'Navier.Shear.Nonlinear.Fourier.transport_product' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Shear.Nonlinear.Fourier.transport_product
