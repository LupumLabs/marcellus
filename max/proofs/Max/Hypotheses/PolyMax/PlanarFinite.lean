import Max.Hypotheses.PolyMax.PlanarFinite.Real

/-! # Signed Coulomb equilibria in the plane are finite

The complex coordinate z and its conjugate w are allowed to vary
independently. The two force equations and the power equations for
the weights give a polynomial system. Its complex coordinate projections
are finite or cofinite by Chevalley's theorem and the Nullstellensatz.
The compact boundary argument rules out the latter at any active pole.
It works even at roots where the sum of the inverse-cube weights is zero.

The proof makes no genericity or regularity assumption. The same reasoning
proves `finite_rational` for any rational denominator exponent above one.
At exponent one two equal charges already give an entire segment.
-/

namespace Max.Hypotheses.PolyMax.PlanarFinite

open Set
open scoped ComplexConjugate

set_option autoImplicit false
noncomputable section

variable {ι : Type*} [Fintype ι] {a : ι → ℂ} {q : ι → ℝ}

/-- One finite complex system covers every assignment of signs
to the given absolute strengths. -/
theorem finite_signs (ha : Function.Injective a) (active : ∃ i, q i ≠ 0) :
    {z : ℂ | (∀ i, z ≠ a i) ∧ ∃ r : ι → ℝ, (∀ i, |r i| = |q i|) ∧
      ∑ i, (r i / ‖z-a i‖^3) • (z-a i) = 0}.Finite := by
  obtain ⟨j,hj⟩ := active
  have act : ∃ j, (q j : ℂ)^2 ≠ 0 := ⟨j,pow_ne_zero _ (Complex.ofReal_ne_zero.mpr hj)⟩
  apply (finite_left ha ((starRingEnd ℂ).injective.comp ha) act (by decide)
    (by decide : 2 < 2*3)).subset
  rintro z ⟨off,r,sign,zero⟩
  have e : (fun i => (r i : ℂ)^2) = (fun i => (q i : ℂ)^2) := by
    funext i
    rw [← Complex.ofReal_pow,← Complex.ofReal_pow,← sq_abs (r i),sign,sq_abs]
  have h := coulomb_lift off zero
  rw [e] at h
  exact ⟨_,_,h⟩

/-- The real Coulomb field on the complex plane with arbitrary signed
strengths. All sites are excluded from the domain. -/
theorem finite [Nonempty ι] (ha : Function.Injective a) (hq : ∀ i, q i ≠ 0) :
    {z : ℂ | (∀ i, z ≠ a i) ∧ ∑ i, (q i / ‖z-a i‖^3) • (z-a i) = 0}.Finite :=
  finite_active ha (by obtain ⟨i⟩ := ‹Nonempty ι›; exact ⟨i,hq i⟩)

/-- The strict threshold in `finite_rational` cannot be dropped. -/
theorem infinite_at_one :
    {z : ℂ | z ≠ 0 ∧ z ≠ 1 ∧ (1/‖z‖) • z + (1/‖z-1‖) • (z-1) = 0}.Infinite := by
  refine ((Set.Ioo_infinite (zero_lt_one : (0:ℝ) < 1)).image
    Complex.ofReal_injective.injOn).mono ?_
  rintro _ ⟨t,⟨lo,hi⟩,rfl⟩
  have neg := sub_neg.mpr hi
  refine ⟨Complex.ofReal_ne_zero.mpr lo.ne',fun eq => hi.ne
    (Complex.ofReal_injective (by simpa using eq)),?_⟩
  rw [show (t:ℂ)-1 = ((t-1:ℝ):ℂ) by simp,Complex.norm_real,Complex.norm_real,
    Real.norm_eq_abs,Real.norm_eq_abs,abs_of_pos lo,abs_of_neg neg,
    Complex.real_smul,Complex.real_smul,← Complex.ofReal_mul,← Complex.ofReal_mul,
    ← Complex.ofReal_add]
  have h : 1/t*t + 1/(-(t-1))*(t-1) = 0 := by
    rw [div_mul_cancel₀ _ lo.ne', div_neg, neg_mul, div_mul_cancel₀ _ neg.ne, add_neg_cancel]
  rw [h,Complex.ofReal_zero]

end
end Max.Hypotheses.PolyMax.PlanarFinite
