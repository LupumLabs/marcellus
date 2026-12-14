import Max.BackwardEuler.ImplicitEulerLossRelative
import Mathlib.Analysis.Convex.Combination

/-! # Ordered pairs of flows under a total duration bound

A mixed entry between an eigenvector of the first generator and an eigenvector of the
second isolates a joint exponential moment whenever the two vectors have nonzero inner
product. The moment tests below retain this overlap condition, including the diagonal
case in which only moments of the total duration can be observed.
-/

namespace Max.BackwardEulerCoupled

open LossRelative Matrix
open scoped InnerProductSpace NNReal

set_option autoImplicit false
noncomputable section

variable {ι κ : Type*} [Fintype ι] [DecidableEq ι]

/-- The flows act in chronological order at the indicated two durations. -/
def exactPair (A B : Matrix ι ι ℝ) (t : ℝ≥0 × ℝ≥0) :
    Module.End ℝ (EuclideanSpace ℝ ι) :=
  (exactFlow B t.2).comp (exactFlow A t.1)

/-- The chronological backward Euler operator at the two supplied step lengths. -/
def eulerPair (A B : Matrix ι ι ℝ) (h : ℝ≥0 × ℝ≥0) : Module.End ℝ (EuclideanSpace ℝ ι) :=
  (implicitEuler B h.2).comp (implicitEuler A h.1)

/-- Two chronological backward Euler steps of unit duration. -/
def unitEulerPair (A B : Matrix ι ι ℝ) : Module.End ℝ (EuclideanSpace ℝ ι) := eulerPair A B (1, 1)

/-- Operator mixtures over pairs whose total physical duration is at most `H`. -/
def totalTimeHull (A B : Matrix ι ι ℝ) (H : ℝ) : Set (Module.End ℝ (EuclideanSpace ℝ ι)) :=
  convexHull ℝ {T | ∃ t : ℝ≥0 × ℝ≥0, (t.1 : ℝ) + t.2 ≤ H ∧ exactPair A B t = T}

theorem mem_totalTimeHull_iff {A B : Matrix ι ι ℝ} {H : ℝ}
    {T : Module.End ℝ (EuclideanSpace ℝ ι)} :
    T ∈ totalTimeHull A B H ↔
      ∃ (K : Type) (_ : Fintype K) (w : K → ℝ) (t : K → ℝ≥0 × ℝ≥0),
        (∀ k, 0 ≤ w k) ∧ (∑ k, w k = 1) ∧ (∀ k, ((t k).1 : ℝ) + (t k).2 ≤ H) ∧
        ∑ k, w k • exactPair A B (t k) = T := by
  rw [totalTimeHull, mem_convexHull_iff_exists_fintype]
  constructor
  · rintro ⟨K, inst, w, z, hw, mass, hz, eq⟩
    choose t ht he using hz
    exact ⟨K, inst, w, t, hw, mass, ht, by simpa only [he] using eq⟩
  · rintro ⟨K, inst, w, t, hw, mass, ht, eq⟩
    exact ⟨K, inst, w, fun k => exactPair A B (t k), hw, mass, fun k => ⟨t k, ht k, rfl⟩, eq⟩

/-- The exponential base coordinate at a physical time. -/
def decay (t : ℝ≥0) : ℝ := Real.exp (-(t : ℝ))

theorem decay_le_one (t : ℝ≥0) : decay t ≤ 1 :=
  Real.exp_le_one_iff.mpr (neg_nonpos.mpr t.coe_nonneg)

/-- A total duration constraint is precisely a lower bound on the product of the bases. -/
theorem total_time_le_iff {t : ℝ≥0 × ℝ≥0} {H : ℝ} :
    (t.1 : ℝ) + t.2 ≤ H ↔ Real.exp (-H) ≤ decay t.1 * decay t.2 := by
  rw [decay, decay, ← Real.exp_add, ← neg_add, Real.exp_le_exp, neg_le_neg_iff]

private theorem exp_time_nat (t : ℝ≥0) (n : ℕ) : Real.exp (-((t : ℝ) * n)) = decay t ^ n := by
  rw [decay, ← Real.exp_nat_mul]
  congr 1
  ring

private theorem exactFlow_nat_eigen {A : Matrix ι ι ℝ} (t : ℝ≥0) {u : EuclideanSpace ℝ ι}
    {n : ℕ} (hu : A.toEuclideanLin u = (n : ℝ) • u) :
    exactFlow A t u = decay t ^ n • u := by rw [exactFlow_apply_of_eigen t hu, exp_time_nat]

private theorem mixed_entry {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {A B : Module.End ℝ E} {u v : E} {a b : ℝ} (hB : B.IsSymmetric)
    (hu : A u = a • u) (hv : B v = b • v) :
    ⟪v, (B.comp A) u⟫_ℝ = (a * b) * ⟪v, u⟫_ℝ := by
  rw [LinearMap.comp_apply, ← hB, hu, hv, real_inner_smul_left, real_inner_smul_right]
  ring

/-- The target of the unit Euler step for a nonnegative integer eigenvalue. -/
def unitMoment (i : ℕ) : ℝ := (1 + (i : ℝ))⁻¹

/-- The `(i,j)` mixed power moment of a finite weighted family of base coordinates. -/
def moment [Fintype κ] (w x y : κ → ℝ) (i j : ℕ) : ℝ := ∑ k, w k * (x k ^ i * y k ^ j)

/-- A marginal law matching all spectral powers represents the corresponding unit
resolvent on the whole space. -/
theorem marginal_mixture_of_moments [Fintype κ] {A : Matrix ι ι ℝ} (hA : A.PosSemidef)
    (u : OrthonormalBasis ι ℝ (EuclideanSpace ℝ ι)) (a : ι → ℕ)
    (eu : ∀ i, A.toEuclideanLin (u i) = (a i : ℝ) • u i)
    (w : κ → ℝ) (t : κ → ℝ≥0) (hm : ∀ i, ∑ k, w k * decay (t k) ^ a i = unitMoment (a i)) :
    (∑ k, w k • exactFlow A (t k)) = implicitEuler A 1 := by
  apply u.toBasis.ext
  intro i
  simp only [OrthonormalBasis.coe_toBasis, LinearMap.sum_apply, LinearMap.smul_apply,
    exactFlow_nat_eigen _ (eu i), smul_smul, ← Finset.sum_smul, hm i]
  symm
  simpa [unitMoment] using implicitEuler_apply_of_eigen hA 1 (Nat.cast_nonneg _) (eu i)

/-- For arbitrary nonnegative spectra and Euler step lengths, a weighted ordered
operator identity holds exactly when the joint Laplace moments match at all pairs
of eigenvectors with nonzero overlap. Each atom uses the same two durations across
all these tests. -/
theorem mixture_iff_spectral_moments [Fintype κ] {A B : Matrix ι ι ℝ}
    (hA : A.PosSemidef) (hB : B.PosSemidef)
    (u v : OrthonormalBasis ι ℝ (EuclideanSpace ℝ ι)) (a b : ι → ℝ≥0)
    (eu : ∀ i, A.toEuclideanLin (u i) = (a i : ℝ) • u i)
    (ev : ∀ j, B.toEuclideanLin (v j) = (b j : ℝ) • v j)
    (h : ℝ≥0 × ℝ≥0) (w : κ → ℝ) (t : κ → ℝ≥0 × ℝ≥0) :
    (∑ k, w k • exactPair A B (t k)) = eulerPair A B h ↔
      ∀ i j, ⟪v j, u i⟫_ℝ ≠ 0 →
        (∑ k, w k * (Real.exp (-(((t k).1 : ℝ) * a i)) * Real.exp (-(((t k).2 : ℝ) * b j)))) =
          (1 + (h.1 : ℝ) * a i)⁻¹ * (1 + (h.2 : ℝ) * b j)⁻¹ := by
  let flowEntry (s : ℝ≥0 × ℝ≥0) (i j : ι) :=
    Real.exp (-((s.1 : ℝ) * a i)) * Real.exp (-((s.2 : ℝ) * b j))
  let eulerEntry (i j : ι) := (1 + (h.1 : ℝ) * a i)⁻¹ * (1 + (h.2 : ℝ) * b j)⁻¹
  have entry (i j : ι) (s : ℝ≥0 × ℝ≥0) :
      ⟪v j, exactPair A B s (u i)⟫_ℝ = flowEntry s i j * ⟪v j, u i⟫_ℝ :=
    mixed_entry (exactFlow_isSymmetric hB _) (exactFlow_apply_of_eigen _ (eu i))
      (exactFlow_apply_of_eigen _ (ev j))
  have target (i j : ι) : ⟪v j, eulerPair A B h (u i)⟫_ℝ = eulerEntry i j * ⟪v j, u i⟫_ℝ :=
    mixed_entry (implicitEuler_isSymmetric hB _)
      (implicitEuler_apply_of_eigen hA _ (a i).coe_nonneg (eu i))
      (implicitEuler_apply_of_eigen hB _ (b j).coe_nonneg (ev j))
  have sum_entry (i j : ι) : ⟪v j, (∑ k, w k • exactPair A B (t k)) (u i)⟫_ℝ =
      (∑ k, w k * flowEntry (t k) i j) * ⟪v j, u i⟫_ℝ := by
    simp only [LinearMap.sum_apply, LinearMap.smul_apply, inner_sum, real_inner_smul_right,
      entry, Finset.sum_mul, mul_assoc]
  change _ ↔ ∀ i j, ⟪v j, u i⟫_ℝ ≠ 0 → (∑ k, w k * flowEntry (t k) i j) = eulerEntry i j
  constructor
  · intro eq i j h
    exact mul_right_cancel₀ h ((sum_entry i j).symm.trans ((congrArg
      (fun T : Module.End ℝ (EuclideanSpace ℝ ι) => ⟪v j, T (u i)⟫_ℝ) eq).trans (target i j)))
  · intro hm
    apply u.toBasis.ext
    intro i
    apply v.repr.injective
    ext j
    rw [OrthonormalBasis.repr_apply_apply, OrthonormalBasis.repr_apply_apply,
      OrthonormalBasis.coe_toBasis, sum_entry, target]
    by_cases h : ⟪v j, u i⟫_ℝ = 0
    · simp [h]
    · rw [hm i j h]

/-- At integer rates and unit steps the Laplace tests are ordinary bivariate power moments. -/
theorem mixture_iff_mixed_moments [Fintype κ] {A B : Matrix ι ι ℝ}
    (hA : A.PosSemidef) (hB : B.PosSemidef)
    (u v : OrthonormalBasis ι ℝ (EuclideanSpace ℝ ι)) (a b : ι → ℕ)
    (eu : ∀ i, A.toEuclideanLin (u i) = (a i : ℝ) • u i)
    (ev : ∀ j, B.toEuclideanLin (v j) = (b j : ℝ) • v j)
    (w : κ → ℝ) (t : κ → ℝ≥0 × ℝ≥0) :
    (∑ k, w k • exactPair A B (t k)) = unitEulerPair A B ↔
      ∀ i j, ⟪v j, u i⟫_ℝ ≠ 0 →
        moment w (fun k => decay (t k).1) (fun k => decay (t k).2) (a i) (b j) =
          unitMoment (a i) * unitMoment (b j) := by
  simpa only [unitEulerPair, NNReal.coe_one, one_mul, NNReal.coe_natCast, exp_time_nat,
    moment, unitMoment] using mixture_iff_spectral_moments hA hB u v
      (fun i => (a i : ℝ≥0)) (fun j => (b j : ℝ≥0)) eu ev (1, 1) w t

/-- Testing `(1-x)(x-q)` turns a lower bound on all base coordinates into a linear
inequality on the first two moments. -/
theorem scalar_support_dual [Fintype κ] (w x : κ → ℝ) {q : ℝ}
    (hw : ∀ k, 0 ≤ w k) (hx : ∀ k, x k ≤ 1) (hq : ∀ k, q ≤ x k) :
    q * ((∑ k, w k) - ∑ k, w k * x k) ≤ (∑ k, w k * x k) - ∑ k, w k * x k ^ 2 := by
  simp only [mul_sub, Finset.mul_sum, ← Finset.sum_sub_distrib]
  apply Finset.sum_le_sum
  intro k _
  nlinarith only [mul_nonneg (mul_nonneg (hw k) (sub_nonneg.mpr (hx k)))
    (sub_nonneg.mpr (hq k))]

/-- On the coupled domain `xy ≥ q`, the polynomial `(1-x)(1-y)(xy-q)` is nonnegative.
Its mean is observable using bidegrees at most `(2,2)`. -/
theorem product_support_dual [Fintype κ] (w x y : κ → ℝ) {q : ℝ}
    (hw : ∀ k, 0 ≤ w k) (hx : ∀ k, x k ≤ 1) (hy : ∀ k, y k ≤ 1)
    (hq : ∀ k, q ≤ x k * y k) :
    q * (moment w x y 0 0 - moment w x y 1 0 - moment w x y 0 1 + moment w x y 1 1) ≤
      moment w x y 1 1 - moment w x y 2 1 - moment w x y 1 2 + moment w x y 2 2 := by
  simp only [moment, pow_zero, pow_one, one_mul, mul_one, mul_add, mul_sub, Finset.mul_sum,
    ← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
  apply Finset.sum_le_sum
  intro k _
  nlinarith only [mul_nonneg
    (mul_nonneg (mul_nonneg (hw k) (sub_nonneg.mpr (hx k))) (sub_nonneg.mpr (hy k)))
    (sub_nonneg.mpr (hq k))]

/-- The nine product Euler moments imply the sharp lower bound on the total time
for any finite joint schedule representation having these moments. -/
theorem log_nine_le_of_product_moments [Fintype κ] (w : κ → ℝ) (t : κ → ℝ≥0 × ℝ≥0)
    {H : ℝ} (hw : ∀ k, 0 ≤ w k) (ht : ∀ k, ((t k).1 : ℝ) + (t k).2 ≤ H)
    (hm : ∀ i j : Fin 3,
      moment w (fun k => decay (t k).1) (fun k => decay (t k).2) i.val j.val =
        unitMoment i.val * unitMoment j.val) :
    Real.log 9 ≤ H := by
  have h := product_support_dual w _ _ hw (fun k => decay_le_one _)
    (fun k => decay_le_one _) (fun k => total_time_le_iff.mp (ht k))
  have e00 := hm 0 0
  have e10 := hm 1 0
  have e01 := hm 0 1
  have e11 := hm 1 1
  have e21 := hm 2 1
  have e12 := hm 1 2
  have e22 := hm 2 2
  norm_num [unitMoment] at e00 e10 e01 e11 e21 e12 e22
  rw [e00, e10, e01, e11, e21, e12, e22] at h
  have h' : Real.exp (-H) ≤ (9 : ℝ)⁻¹ := by linarith
  rw [Real.exp_neg, inv_le_inv₀ (Real.exp_pos _) (by norm_num)] at h'
  exact (Real.log_le_iff_le_exp (by norm_num)).mpr h'

/-- info: 'Max.BackwardEulerCoupled.mixture_iff_spectral_moments' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms mixture_iff_spectral_moments

/-- info: 'Max.BackwardEulerCoupled.log_nine_le_of_product_moments' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms log_nine_le_of_product_moments

end
end Max.BackwardEulerCoupled
