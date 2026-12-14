import Navier.Analysis.ShearFourierMajorant
import Navier.Analysis.ShearFourierProduction

/-!
# Fourier test bounds in terms of the full linear energy pairing

The plane rows agree with the linear operator on all three-dimensional
competitors. The energy ball absorbs the difference between dissipation
and the absolute value of the linear pairing.
-/

namespace Navier.Shear.Nonlinear.Fourier

open scoped InnerProductSpace

set_option autoImplicit false
noncomputable section

variable {T : ℝ}

theorem linRow_eq_linearRate (x : Wave → Vec) (y : Series T) (s : Set.Icc (0 : ℝ) T) (k : K) :
    linRow x y s k = ⟪linearRate x (0,k), coeff k y s⟫_ℝ / 2 := by
  have h (z : ℂ) : (!₂[z,0,0] : Vec) = EuclideanSpace.single 0 z := by
    ext i
    fin_cases i <;> simp
  simp [linRow, linearRate, weight, d, h, sub_eq_add_neg]

theorem uniform_rows_production (y : Series T) (g : K → Path T)
    (hg : Summable fun k => ‖g k‖ / wt k) (M : ℝ) :
    ∃ C : ℝ, ∀ (S : Finset K) (x : Wave → Vec),
      Summable (fun l => ‖x l‖^2) → Summable (fun l => weight l * ‖x l‖^2) →
      e3 x ≤ M^2 → ∀ s, (∑ k ∈ S, (|dtRow x g s k| + |driftRow x y s k|)) ≤
        C + |production x| := by
  obtain ⟨C, hC⟩ := uniform_rows y g hg M
  refine ⟨C + 6 * M^2, ?_⟩
  intro S x hx hd hM s
  have h : d3 x ≤ 6 * e3 x + |production x| := dissipation_le x hx
  exact (hC S x hx hd hM s).trans (by linarith only [h, hM])

end
end Navier.Shear.Nonlinear.Fourier

/-- info: 'Navier.Shear.Nonlinear.Fourier.linRow_eq_linearRate' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Shear.Nonlinear.Fourier.linRow_eq_linearRate

/-- info: 'Navier.Shear.Nonlinear.Fourier.uniform_rows_production' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Shear.Nonlinear.Fourier.uniform_rows_production
