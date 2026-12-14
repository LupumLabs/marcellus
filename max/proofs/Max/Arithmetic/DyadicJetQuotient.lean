import Max.Arithmetic.DyadicJetIntegral

/-!
#. Recovering cyclic factors from coordinate divisibility

Work over the rationals integral at two. Nonpositive signed exponents
give the zero quotient by the unit ideal.
-/

namespace Max.Arithmetic.DyadicJetQuotient

open DyadicJetIntegral

set_option autoImplicit false

noncomputable section

theorem pow_dvd_iff {x : R} (hx : (x : ℚ) ≠ 0) (s : ℕ) :
    (2 : R)^s ∣ x ↔ (s : ℤ) ≤ padicValRat 2 (x : ℚ) := by
  constructor
  · rintro ⟨y, rfl⟩
    change (2 : ℚ)^s * (y : ℚ) ≠ 0 at hx
    change (s : ℤ) ≤ padicValRat 2 ((2 : ℚ)^s * (y : ℚ))
    rw [padicValRat.mul (left_ne_zero_of_mul hx) (right_ne_zero_of_mul hx),
      padicValRat.pow, two, mul_one]
    exact le_add_of_nonneg_right y.property
  intro h
  obtain ⟨y, eq, hd⟩ := lift_dvd h
  rwa [← show y = x from Subtype.ext eq]

/-- Remove a common denominator of depth s from a nonzero diagonal entry. -/
theorem pivot_dvd {s : ℕ} {e : ℤ} {d : R} (hd : (d : ℚ) ≠ 0)
    (hv : padicValRat 2 (d : ℚ) = (s : ℤ) - e) (x : R) :
    (2 : R)^s ∣ d*x ↔ (2 : R)^e.toNat ∣ x := by
  by_cases hx : (x : ℚ) = 0
  · simp [show x = 0 from Subtype.ext hx]
  have hm : ((d*x : R) : ℚ) ≠ 0 := mul_ne_zero hd hx
  have ge : 0 ≤ padicValRat 2 (x : ℚ) := x.property
  rw [pow_dvd_iff hm, pow_dvd_iff hx, Subring.coe_mul, padicValRat.mul hd hx, hv]
  omega

private def reduce (e : ℤ) : R →ₗ[R] (R ⧸ Ideal.span {(2 : R)^e.toNat}) :=
  (Ideal.span {(2 : R)^e.toNat}).mkQ

private theorem reduce_zero (e : ℤ) (a : R) :
    reduce e a = 0 ↔ (2 : R)^e.toNat ∣ a := by
  rw [reduce, Submodule.mkQ_apply, Submodule.Quotient.mk_eq_zero, Ideal.mem_span_singleton]

variable {n : ℕ} {M : Type*} [AddCommGroup M] [Module R M]

/-- Surjective paired coordinates and their exact divisibility test determine the quotient. -/
theorem decompose (x : M →ₗ[R] (Fin n → R × R)) (hx : Function.Surjective x)
    (N : Submodule R M) (e f : Fin n → ℤ)
    (h : ∀ p, p ∈ N ↔ ∀ i, (2 : R)^(e i).toNat ∣ (x p i).1 ∧
      (2 : R)^(f i).toNat ∣ (x p i).2) :
    Nonempty ((M ⧸ N) ≃ₗ[R] (∀ i : Fin n,
      (R ⧸ Ideal.span {(2 : R)^(e i).toNat}) × (R ⧸ Ideal.span {(2 : R)^(f i).toNat}))) := by
  let L := LinearMap.pi fun i : Fin n =>
    ((reduce (e i)).prodMap (reduce (f i))).comp ((LinearMap.proj i).comp x)
  have hs : Function.Surjective L := by
    intro y
    choose a ha using fun i => (Ideal.span {(2 : R)^(e i).toNat}).mkQ_surjective (y i).1
    choose b hb using fun i => (Ideal.span {(2 : R)^(f i).toNat}).mkQ_surjective (y i).2
    obtain ⟨p, hp⟩ := hx fun i => (a i, b i)
    refine ⟨p, ?_⟩
    funext i
    change (reduce (e i) (x p i).1, reduce (f i) (x p i).2) = y i
    rw [hp]
    exact Prod.ext (ha i) (hb i)
  have hk : N = L.ker := by
    ext p
    rw [h, LinearMap.mem_ker, funext_iff]
    apply forall_congr'
    intro i
    change _ ↔ (reduce (e i) (x p i).1, reduce (f i) (x p i).2) = 0
    rw [Prod.mk_eq_zero, reduce_zero, reduce_zero]
  exact ⟨(Submodule.quotEquivOfEq _ _ hk).trans (L.quotKerEquivOfSurjective hs)⟩

end
end Max.Arithmetic.DyadicJetQuotient
