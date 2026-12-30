import Max.Hypotheses.PolyMax.PlanarFinite.Projection

/-! # The real plane inside the complex system

The two complex coordinates now become conjugates. Raising the radial
denominator to the k-th power uses only a natural power of squared
distance. In particular k = 2 and l = 3 work simultaneously for all
choices of charge signs in the Coulomb field.
-/

namespace Max.Hypotheses.PolyMax.PlanarFinite

open Set
open scoped ComplexConjugate

set_option autoImplicit false
noncomputable section

variable {ι : Type*} [Fintype ι] {a : ι → ℂ} {q : ι → ℝ} {k l : ℕ} {z : ℂ}

theorem lift_of_real {d : ι → ℝ} (pos : ∀ i, 0 < d i)
    (pow : ∀ i, d i ^ k = (‖z-a i‖^2)^l) (zero : ∑ i, (q i / d i) • (z-a i) = 0) :
    Lift a (conj ∘ a) (fun i => (q i : ℂ)^k) k l z (conj z)
      (fun i => ((q i / d i : ℝ) : ℂ)) := by
  simp only [Complex.real_smul] at zero
  refine ⟨fun i => ?_,zero,?_⟩
  · simp only [Function.comp_apply,← map_sub]
    rw [mul_assoc,← mul_pow,Complex.mul_conj,Complex.normSq_eq_norm_sq,
      ← Complex.ofReal_pow,← Complex.ofReal_pow,← Complex.ofReal_mul,div_pow,
      ← pow i,div_mul_cancel₀ _ (pow_pos (pos i) _).ne',Complex.ofReal_pow]
  · simpa only [map_sum,map_mul,map_sub,map_zero,Complex.conj_ofReal,Function.comp_apply]
      using congrArg conj zero

theorem coulomb_lift (away : ∀ i, z ≠ a i)
    (zero : ∑ i, (q i / ‖z-a i‖^3) • (z-a i) = 0) :
    Lift a (conj ∘ a) (fun i => (q i : ℂ)^2) 2 3 z (conj z)
      (fun i => ((q i / ‖z-a i‖^3 : ℝ) : ℂ)) :=
  lift_of_real (fun i => pow_pos (norm_pos_iff.mpr (sub_ne_zero.mpr (away i))) _)
    (fun i => by ring) zero

/-- For rational r > 1 the same proof gives finiteness for
denominators ‖z − aᵢ‖ʳ. The relation r k = 2l avoids any rounding. -/
theorem finite_power {r : ℝ} (ha : Function.Injective a) (active : ∃ i, q i ≠ 0)
    (hk : 0 < k) (hl : k < 2*l) (e : r * k = ((2*l : ℕ) : ℝ)) :
    {z : ℂ | (∀ i, z ≠ a i) ∧ ∑ i, (q i / ‖z-a i‖^r) • (z-a i) = 0}.Finite := by
  obtain ⟨j,hj⟩ := active
  have act : ∃ j, (q j : ℂ)^k ≠ 0 := ⟨j,pow_ne_zero _ (Complex.ofReal_ne_zero.mpr hj)⟩
  apply (finite_left ha ((starRingEnd ℂ).injective.comp ha) act hk hl).subset
  rintro z ⟨off,zero⟩
  refine ⟨conj z,_,lift_of_real (fun i => Real.rpow_pos_of_pos
    (norm_pos_iff.mpr (sub_ne_zero.mpr (off i))) r) (fun i => ?_) zero⟩
  rw [← Real.rpow_mul_natCast (norm_nonneg _),e,Real.rpow_natCast,pow_mul]

theorem finite_rational (ha : Function.Injective a) (active : ∃ i, q i ≠ 0)
    (r : ℚ) (hr : 1 < r) :
    {z : ℂ | (∀ i, z ≠ a i) ∧ ∑ i, (q i / ‖z-a i‖^(r:ℝ)) • (z-a i) = 0}.Finite := by
  have hn := Rat.num_pos.mpr (show 0 < r by linarith)
  have hd := r.den_pos
  have he : (r:ℝ) * r.den = r.num.natAbs := by
    rw [Rat.cast_def,div_mul_cancel₀ _ (by positivity : (r.den:ℝ) ≠ 0)]
    rw [← Int.cast_natCast,Int.natCast_natAbs,abs_of_pos hn]
  have lt : (r.den:ℝ) < r.num.natAbs := he ▸
    lt_mul_of_one_lt_left (by positivity : 0 < (r.den:ℝ)) (by exact_mod_cast hr : (1:ℝ) < r)
  have less : r.den < r.num.natAbs := by exact_mod_cast lt
  refine finite_power (k := 2*r.den) (l := r.num.natAbs) ha active (by omega) (by omega) ?_
  push_cast
  rw [mul_left_comm,he]

/-- At least one active site suffices, and the positions of any
zero-strength sites may still be excluded from the domain. -/
theorem finite_active (ha : Function.Injective a) (active : ∃ i, q i ≠ 0) :
    {z : ℂ | (∀ i, z ≠ a i) ∧ ∑ i, (q i / ‖z-a i‖^3) • (z-a i) = 0}.Finite := by
  obtain ⟨j,hj⟩ := active
  have act : ∃ j, (q j : ℂ)^2 ≠ 0 := ⟨j,pow_ne_zero _ (Complex.ofReal_ne_zero.mpr hj)⟩
  apply (finite_left ha ((starRingEnd ℂ).injective.comp ha) act (by decide) (by decide : 2 < 2*3)).subset
  rintro z ⟨off,zero⟩
  exact ⟨_,_,coulomb_lift off zero⟩

end
end Max.Hypotheses.PolyMax.PlanarFinite
