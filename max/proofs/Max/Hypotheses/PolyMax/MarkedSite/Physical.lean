import Max.Hypotheses.Electrostatics.Ordinary
import Max.Hypotheses.PolyMax.MarkedSite.Profiles

/-! # The physical consequence of the marked profile theorem

For exceptional Coulomb equilibria the homogeneous profile equations
hold with exponents 2 and 3. The ordinary (nonexceptional) locus is
finite by the previously proved all-dimensional theorem.
-/

namespace Max.Hypotheses.PolyMax.MarkedSite

open Electrostatics

set_option autoImplicit false
noncomputable section

variable {ι V : Type*} [Fintype ι] [NormedAddCommGroup V] [InnerProductSpace ℝ V]
  [FiniteDimensional ℝ V] {p : ι → V} {q : ι → ℝ} {j : ι}

omit [FiniteDimensional ℝ V] [Fintype ι] [InnerProductSpace ℝ V] in
theorem weight_sq {x : V} {i : ι} (away : x ≠ p i) :
    weight p q x i ^ 2 * (dist x (p i) ^ 2)^3 = q i ^ 2 := by
  rw [weight,div_pow,← pow_mul,← pow_mul,show 2*3 = (3*2 : ℕ) by decide]
  exact div_mul_cancel₀ _ (pow_ne_zero _ (dist_ne_zero.mpr away))

/-- The exceptional locus is finite even after union over the signs.
Only the marked charge must be active for this part. -/
theorem finite_exceptional_signs (h : General p j) (active : q j ≠ 0) :
    {x | ∃ r : ι → ℝ, (∀ i, |r i| = |q i|) ∧ Exceptional p r x}.Finite := by
  refine ((finite_coulomb h active).image Prod.fst).subset ?_
  rintro x ⟨r,sign,hx⟩
  obtain ⟨off,rel⟩ := (exceptional_iff p r x).mp hx
  refine ⟨(x,‖x‖^2),⟨_,rel,fun i => ?_⟩,rfl⟩
  have eq : profile p (x,‖x‖^2) i = dist x (p i)^2 := by
    rw [profile,dist_eq_norm,norm_sub_sq_real]
    dsimp
    ring
  rw [eq,weight_sq (off i),← sq_abs (r i),sign,sq_abs]

/-- For arbitrary active signed sites in any finite dimension,
one site in the required general position ensures global finiteness.
No assumption on regularity, total charge or potential is needed. -/
theorem finite (hp : Function.Injective p) (hq : ∀ i, q i ≠ 0) (h : General p j) :
    {x | Equilibrium p q x}.Finite := by
  refine ((finite_nonexceptional hp hq).union (finite_exceptional_signs h (hq j))).subset ?_
  intro x hx
  by_cases nz : ∑ i, weight p q x i ≠ 0
  · exact .inl ⟨hx,nz⟩
  exact .inr ⟨q,fun _ => rfl,hx,not_ne_iff.mp nz⟩

end
end Max.Hypotheses.PolyMax.MarkedSite
