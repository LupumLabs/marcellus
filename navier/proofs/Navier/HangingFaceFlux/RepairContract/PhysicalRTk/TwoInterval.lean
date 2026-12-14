import Navier.HangingFaceFlux.RepairContract.PhysicalRTk.Interval

/-! The two-interval moment map on the hanging edge, for all `k` and `p`.
A whole-edge polynomial of degree at most `p` is tested against `P_k` on each half.
The map is injective for `p ≤ 2k+1` and has rank `min(p+1, 2k+2)`. The proof is a Hermite
count, not a sign-change count: the `(k+1)`-fold primitive vanishes to order `k+1` at
`0`, `1/2` and `1`. The scout run `h4_misc.py` (external) agrees through `k = 12`. -/

namespace Navier.HangingFaceFlux.RepairContract.PhysicalRTk

open Polynomial
open Navier.Semantics.FreeSurfacePolynomial (moment moment_add)
open Navier.Semantics.FreeSurfacePolynomialDenotation (forwardRat moment_smul)
open Navier.FreeSurface.PiecewisePolynomial (dense forward_derivative forward_left forward_degree)
open FiniteComparison.SplitRT0 (polynomialProductMoment)

noncomputable section

private instance (n : ℕ) : FiniteDimensional ℚ (degreeLT ℚ n) :=
  LinearEquiv.finiteDimensional (degreeLTEquiv ℚ n).symm

private theorem integral_zero_poly (a b : ℚ) : integral a b 0 = 0 := by
  simp [integral, Navier.Semantics.FreeSurfacePolynomialDenotation.forwardRat_zero]

/-- The `j`-fold primitive vanishing at `0`. -/
def primitiveIter (j : ℕ) (φ : ℚ[X]) : ℚ[X] := forwardRat^[j] φ

private theorem derivative_primitiveIter (j : ℕ) (φ : ℚ[X]) :
    derivative (primitiveIter (j + 1) φ) = primitiveIter j φ := by
  rw [primitiveIter, Function.iterate_succ_apply', forward_derivative]
  rfl

private theorem primitiveIter_zero_eval (j : ℕ) (φ : ℚ[X]) :
    (primitiveIter (j + 1) φ).eval 0 = 0 := by
  rw [primitiveIter, Function.iterate_succ_apply', forward_left]

private theorem natDegree_primitiveIter (j : ℕ) (φ : ℚ[X]) :
    (primitiveIter j φ).natDegree ≤ φ.natDegree + j := by
  induction j with
  | zero => simp [primitiveIter]
  | succ j ih =>
    rw [primitiveIter, Function.iterate_succ_apply']
    exact (forward_degree _).trans (by simp only [primitiveIter] at ih; omega)

private theorem iterate_derivative_primitiveIter (φ : ℚ[X]) :
    ∀ i j, i ≤ j → derivative^[i] (primitiveIter j φ) = primitiveIter (j - i) φ := by
  intro i
  induction i with
  | zero => intro j _; simp
  | succ i ih =>
    intro j hij
    rw [Function.iterate_succ_apply, show j = (j - 1) + 1 by omega, derivative_primitiveIter,
      ih (j - 1) (by omega)]
    congr 1
    omega

/-- Repeated integration by parts on `[0,a]`. -/
theorem integral_byParts_iter (a : ℚ) (φ g : ℚ[X]) (j : ℕ) :
    integral 0 a (φ * g) =
      ∑ i ∈ Finset.range j, (-1) ^ i * (primitiveIter (i + 1) φ).eval a * (derivative^[i] g).eval a +
        (-1) ^ j * integral 0 a (primitiveIter j φ * derivative^[j] g) := by
  induction j with
  | zero => simp [primitiveIter]
  | succ j ih =>
    rw [ih, Finset.sum_range_succ, ← derivative_primitiveIter j φ, integral_derivative_mul,
      primitiveIter_zero_eval, Function.iterate_succ_apply']
    ring

/-- Cauchy's repeated integration: `∫₀ᵃ φ (x-a)ᵐ = (-1)ᵐ m! Φ_{m+1}(a)`. -/
theorem integral_mul_X_sub_pow (a : ℚ) (φ : ℚ[X]) (m : ℕ) :
    integral 0 a (φ * (X - C a) ^ m) =
      (-1) ^ m * (m.factorial : ℚ) * (primitiveIter (m + 1) φ).eval a := by
  rw [integral_byParts_iter a φ _ (m + 1), iterate_derivative_eq_zero
    (by rw [natDegree_pow, natDegree_X_sub_C]; omega), mul_zero, integral_zero_poly, mul_zero,
    add_zero, Finset.sum_range_succ, Finset.sum_eq_zero]
  · rw [iterate_derivative_X_sub_pow_self]
    simp
    ring
  · intro i hi
    rw [Finset.mem_range] at hi
    rw [iterate_derivative_X_sub_pow, eval_smul, eval_pow, eval_sub, eval_X, eval_C, sub_self,
      zero_pow (by omega), smul_zero, mul_zero]

private theorem integral_finsetSum (a b : ℚ) (s : Finset ℕ) (f : ℕ → ℚ[X]) :
    integral a b (∑ i ∈ s, f i) = ∑ i ∈ s, integral a b (f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [integral, Navier.Semantics.FreeSurfacePolynomialDenotation.forwardRat_zero]
  | insert i s hi ih => rw [Finset.sum_insert hi, Finset.sum_insert hi, integral_add, ih]

/-- Zero moments against the monomials of degree at most `k` give zero moments against `P_k`. -/
theorem integral_mul_eq_zero_of_monomials {a b : ℚ} {φ : ℚ[X]} {k : ℕ}
    (h : ∀ i ≤ k, integral a b (φ * X ^ i) = 0) (q : ℚ[X]) (hq : q.natDegree ≤ k) :
    integral a b (φ * q) = 0 := by
  rw [as_sum_range' q (k + 1) (by omega), Finset.mul_sum, integral_finsetSum]
  apply Finset.sum_eq_zero
  intro i hi
  rw [← C_mul_X_pow_eq_monomial, mul_left_comm, integral_C_mul,
    h i (by rw [Finset.mem_range] at hi; omega), mul_zero]

private theorem primitive_roots {a : ℚ} {φ : ℚ[X]} {k : ℕ}
    (h : ∀ i ≤ k, integral 0 a (φ * X ^ i) = 0) :
    ∀ m ≤ k, (primitiveIter (m + 1) φ).eval a = 0 := by
  intro m hm
  have hz := integral_mul_eq_zero_of_monomials h ((X - C a) ^ m)
    (by rw [natDegree_pow, natDegree_X_sub_C]; omega)
  rw [integral_mul_X_sub_pow] at hz
  have hf : ((-1 : ℚ) ^ m * (m.factorial : ℚ)) ≠ 0 :=
    mul_ne_zero (pow_ne_zero _ (by norm_num)) (by exact_mod_cast m.factorial_ne_zero)
  exact (mul_eq_zero.mp hz).resolve_left hf

private theorem pow_dvd_primitive {a : ℚ} {φ : ℚ[X]} {k : ℕ}
    (hroot : ∀ m ≤ k, (primitiveIter (m + 1) φ).eval a = 0)
    (hne : primitiveIter (k + 1) φ ≠ 0) :
    (X - C a) ^ (k + 1) ∣ primitiveIter (k + 1) φ := by
  rw [← le_rootMultiplicity_iff hne, Nat.succ_le_iff,
    lt_rootMultiplicity_iff_isRoot_iterate_derivative hne]
  intro i hi
  rw [iterate_derivative_primitiveIter φ i (k + 1) (by omega), IsRoot,
    show k + 1 - i = (k - i) + 1 by omega]
  exact hroot (k - i) (by omega)

/-- Injectivity of the two-interval moment map for `p ≤ 2k+1`, for all `k`. -/
theorem twoInterval_injective (k : ℕ) (φ : ℚ[X]) (hφ : φ.natDegree ≤ 2 * k + 1)
    (hlow : ∀ i ≤ k, integral 0 (1 / 2) (φ * X ^ i) = 0)
    (hup : ∀ i ≤ k, integral (1 / 2) 1 (φ * X ^ i) = 0) : φ = 0 := by
  have hone : ∀ i ≤ k, integral 0 1 (φ * X ^ i) = 0 := by
    intro i hi
    rw [← integral_split 0 (1 / 2) 1, hlow i hi, hup i hi, add_zero]
  have hd : (primitiveIter (k + 1) φ).natDegree ≤ φ.natDegree + (k + 1) :=
    natDegree_primitiveIter (k + 1) φ
  set Φ := primitiveIter (k + 1) φ
  by_cases hne : Φ = 0
  · have := derivative_primitiveIter k φ
    have hφ' : φ = derivative^[k + 1] Φ := by
      rw [iterate_derivative_primitiveIter φ (k + 1) (k + 1) le_rfl, Nat.sub_self]
      rfl
    rw [hφ', hne]
    simp
  · exfalso
    have h0 : (X - C 0) ^ (k + 1) ∣ Φ := pow_dvd_primitive (fun m _ => primitiveIter_zero_eval m φ) hne
    have hh : (X - C (1 / 2)) ^ (k + 1) ∣ Φ := pow_dvd_primitive (primitive_roots hlow) hne
    have h1 : (X - C 1) ^ (k + 1) ∣ Φ := pow_dvd_primitive (primitive_roots hone) hne
    have c01 : IsCoprime ((X - C (0 : ℚ)) ^ (k + 1)) ((X - C (1 / 2)) ^ (k + 1)) :=
      (isCoprime_X_sub_C_of_isUnit_sub (by norm_num)).pow
    have c02 : IsCoprime ((X - C (0 : ℚ)) ^ (k + 1) * (X - C (1 / 2)) ^ (k + 1))
        ((X - C 1) ^ (k + 1)) :=
      IsCoprime.mul_left (isCoprime_X_sub_C_of_isUnit_sub (by norm_num)).pow
        (isCoprime_X_sub_C_of_isUnit_sub (by norm_num)).pow
    have hdvd := c02.mul_dvd (c01.mul_dvd h0 hh) h1
    have hdeg := natDegree_le_of_dvd hdvd hne
    rw [natDegree_mul (by simp [X_sub_C_ne_zero]) (pow_ne_zero _ (X_sub_C_ne_zero _)),
      natDegree_mul (pow_ne_zero _ (X_sub_C_ne_zero _)) (pow_ne_zero _ (X_sub_C_ne_zero _)),
      natDegree_pow, natDegree_pow, natDegree_pow, natDegree_X_sub_C, natDegree_X_sub_C,
      natDegree_X_sub_C] at hdeg
    omega

/-- The moment map `P_p → (P_k on [0,1/2]) × (P_k on [1/2,1])` in monomial tests. -/
def momentMap (k p : ℕ) :
    degreeLT ℚ (p + 1) →ₗ[ℚ] (Fin (k + 1) → ℚ) × (Fin (k + 1) → ℚ) where
  toFun φ := (fun i => integral 0 (1 / 2) (φ.1 * X ^ i.val),
    fun i => integral (1 / 2) 1 (φ.1 * X ^ i.val))
  map_add' φ ψ := by
    ext i <;> simp [add_mul, integral_add]
  map_smul' c φ := by
    ext i <;> simp [integral_smul]

private theorem natDegree_of_mem {p : ℕ} (φ : degreeLT ℚ (p + 1)) : φ.1.natDegree ≤ p := by
  have h := mem_degreeLT.mp φ.2
  by_cases h0 : φ.1 = 0
  · rw [h0, natDegree_zero]
    omega
  · rw [degree_eq_natDegree h0] at h
    exact_mod_cast Nat.lt_succ_iff.mp (by exact_mod_cast h)

theorem momentMap_injective (k p : ℕ) (hp : p ≤ 2 * k + 1) :
    Function.Injective (momentMap k p) := by
  rw [← LinearMap.ker_eq_bot, LinearMap.ker_eq_bot']
  intro φ hφ
  have hl : ∀ i ≤ k, integral 0 (1 / 2) (φ.1 * X ^ i) = 0 := fun i hi =>
    congrFun (congrArg Prod.fst hφ) ⟨i, by omega⟩
  have hu : ∀ i ≤ k, integral (1 / 2) 1 (φ.1 * X ^ i) = 0 := fun i hi =>
    congrFun (congrArg Prod.snd hφ) ⟨i, by omega⟩
  exact Subtype.ext (twoInterval_injective k φ.1 ((natDegree_of_mem φ).trans hp) hl hu)

private theorem finrank_domain (p : ℕ) : Module.finrank ℚ (degreeLT ℚ (p + 1)) = p + 1 := by
  rw [(degreeLTEquiv ℚ (p + 1)).finrank_eq, Module.finrank_fin_fun]

private theorem finrank_codomain (k : ℕ) :
    Module.finrank ℚ ((Fin (k + 1) → ℚ) × (Fin (k + 1) → ℚ)) = 2 * k + 2 := by
  rw [Module.finrank_prod, Module.finrank_fin_fun]
  ring

/-- Rank `min(p+1, 2k+2)` of the two-interval moment map, for all `k` and `p`. -/
theorem twoInterval_rank (k p : ℕ) :
    Module.finrank ℚ (LinearMap.range (momentMap k p)) = min (p + 1) (2 * k + 2) := by
  rcases le_or_gt p (2 * k + 1) with hp | hp
  · rw [LinearMap.finrank_range_of_inj (momentMap_injective k p hp), finrank_domain,
      min_eq_left (by omega)]
  · rw [min_eq_right (by omega)]
    let ι : degreeLT ℚ (2 * k + 1 + 1) →ₗ[ℚ] degreeLT ℚ (p + 1) :=
      Submodule.inclusion (degreeLT_mono (by omega))
    have hcomp : momentMap k p ∘ₗ ι = momentMap k (2 * k + 1) := by
      ext φ i <;> rfl
    have hsurj : Function.Surjective (momentMap k (2 * k + 1)) :=
      (LinearMap.injective_iff_surjective_of_finrank_eq_finrank
        (by rw [finrank_domain, finrank_codomain])).mp (momentMap_injective k _ le_rfl)
    have htop : LinearMap.range (momentMap k p) = ⊤ := by
      rw [eq_top_iff]
      intro y _
      obtain ⟨φ, hφ⟩ := hsurj y
      exact ⟨ι φ, by rw [← hφ, ← hcomp]; rfl⟩
    rw [htop, finrank_top, finrank_codomain]

end

/-- Signed hanging-face jumps at order two on the lower and upper half, in fine-local
coordinates: restricted coarse trace minus fine trace (`coverageField_defects`,
`coverage_tie_rows`). -/
def coverageLower : Fin 3 → ℚ := ![-1 / 24, 3 / 8, -1 / 2]

def coverageUpper : Fin 3 → ℚ := ![1 / 6, -5 / 8, 1 / 2]

/-- The monomial `tⁱ` as a degree-five coefficient vector. -/
def monomialCoeff (i : ℕ) (j : Fin 6) : ℚ := if j.val = i then 1 else 0

private theorem coverage_monomial (i : ℕ) (hi : i < 5) :
    polynomialProductMoment coverageLower (lowerCoeff (monomialCoeff i)) +
      polynomialProductMoment coverageUpper (upperCoeff (monomialCoeff i)) = 0 := by
  interval_cases i <;>
    norm_num [polynomialProductMoment, lowerCoeff, upperCoeff, shiftCoeff, coverageLower,
      coverageUpper, monomialCoeff, Fin.sum_univ_succ, Nat.choose]

private theorem coverage_top :
    (polynomialProductMoment coverageLower (lowerCoeff (monomialCoeff 5)) +
      polynomialProductMoment coverageUpper (upperCoeff (monomialCoeff 5))) / 2 = 1 / 32256 := by
  norm_num [polynomialProductMoment, lowerCoeff, upperCoeff, shiftCoeff, coverageLower,
    coverageUpper, monomialCoeff, Fin.sum_univ_succ, Nat.choose]

noncomputable section

private theorem dense_monomialCoeff (i : ℕ) (hi : i < 6) : dense (monomialCoeff i) = X ^ i := by
  rw [dense, Finset.sum_eq_single ⟨i, hi⟩]
  · simp [monomialCoeff, X_pow_eq_monomial]
  · intro j _ hj
    have : j.val ≠ i := fun h => hj (Fin.ext h)
    simp [monomialCoeff, this]
  · simp

private def halfPairing (φ : ℚ[X]) : ℚ :=
  moment (dense coverageLower * lowerHalf φ) + moment (dense coverageUpper * upperHalf φ)

private theorem halfPairing_add (φ ψ : ℚ[X]) :
    halfPairing (φ + ψ) = halfPairing φ + halfPairing ψ := by
  simp only [halfPairing, lowerHalf, upperHalf, add_comp, mul_add, moment_add]
  ring

private theorem halfPairing_C_mul (c : ℚ) (φ : ℚ[X]) :
    halfPairing (C c * φ) = c * halfPairing φ := by
  have hl : lowerHalf (C c * φ) = C c * lowerHalf φ := by simp [lowerHalf, mul_comp]
  have hu : upperHalf (C c * φ) = C c * upperHalf φ := by simp [upperHalf, mul_comp]
  rw [halfPairing, halfPairing, hl, hu, mul_left_comm (dense coverageLower),
    mul_left_comm (dense coverageUpper), ← smul_eq_C_mul, ← smul_eq_C_mul, moment_smul,
    moment_smul]
  ring

private theorem halfPairing_sum (s : Finset ℕ) (f : ℕ → ℚ[X]) :
    halfPairing (∑ i ∈ s, f i) = ∑ i ∈ s, halfPairing (f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [halfPairing, lowerHalf, upperHalf,
      Navier.Semantics.FreeSurfacePolynomialDenotation.moment_zero]
  | insert i s hi ih => rw [Finset.sum_insert hi, Finset.sum_insert hi, halfPairing_add, ih]

private theorem halfPairing_monomial (i : ℕ) (hi : i < 6) :
    halfPairing (X ^ i) =
      polynomialProductMoment coverageLower (lowerCoeff (monomialCoeff i)) +
        polynomialProductMoment coverageUpper (upperCoeff (monomialCoeff i)) := by
  rw [halfPairing, polynomialProductMoment_eq_moment, polynomialProductMoment_eq_moment,
    dense_lowerCoeff, dense_upperCoeff, dense_monomialCoeff i hi]

/-- Edge obstruction at `k = 2`, `p = 4` (instance): the densities `f₀ = -1/24 + 3s/8 - s²/2`
and `f₁ = 1/6 - 5s/8 + s²/2` on the two halves have zero half-weighted work against the
restrictions of every polynomial of degree at most `4`, and work `1/32256` against `t⁵`.
`coverage_k2_p4_patch` realizes them as the defects of a padded field of `V_2`. -/
theorem coverage_k2_p4_witness :
    (∀ φ : ℚ[X], φ.natDegree ≤ 4 →
      (moment (dense coverageLower * lowerHalf φ) + moment (dense coverageUpper * upperHalf φ)) / 2 = 0) ∧
    (moment (dense coverageLower * lowerHalf (X ^ 5)) +
      moment (dense coverageUpper * upperHalf (X ^ 5))) / 2 = 1 / 32256 := by
  constructor
  · intro φ hφ
    change halfPairing φ / 2 = 0
    rw [as_sum_range' φ 5 (by omega), halfPairing_sum, Finset.sum_eq_zero, zero_div]
    intro i hi
    rw [Finset.mem_range] at hi
    rw [← C_mul_X_pow_eq_monomial, halfPairing_C_mul, halfPairing_monomial i (by omega),
      coverage_monomial i hi, mul_zero]
  · change halfPairing (X ^ 5) / 2 = 1 / 32256
    rw [halfPairing_monomial 5 (by omega), coverage_top]

end

end Navier.HangingFaceFlux.RepairContract.PhysicalRTk
