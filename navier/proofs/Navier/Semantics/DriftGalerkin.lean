import Mathlib.Analysis.Complex.Basic
import Mathlib.Data.Complex.BigOperators
import Mathlib.LinearAlgebra.Matrix.Hermitian
import Navier.Semantics.DriftRelaxation

/-! Galerkin matrices of the scalar drift relaxation on the hats of `DriftRelaxation`.

The mass and stiffness matrices `M`, `K` are assembled tridiagonal (`Δ / 3`, `Δ / 6` and
`1 / Δ`, `-1 / Δ` per element); the shear matrix is `G = -i (H - Hᵀ) / 2` with
`H i j = ∫_0^L γ φ_i ∫_0^x φ_j`. At the complex nodal vector `c = u₀ - i u₁`,
`re (c* M c) = ‖v‖²`, `re (c* K c) = ‖v'‖²` and `re (c* G c) = ∫ γ (v₁ V₀ - v₀ V₁)`,
`V = ∫_0^x v`: the matrix forms of the interpolant of two real phases. -/

namespace Navier.Semantics.DriftGalerkin

open MeasureTheory Set Finset Matrix ComplexConjugate DriftRelaxation

set_option autoImplicit false

noncomputable section

/-- Primitive of a hat from the surface `x = 0`. -/
def hatPrimitive (N : ℕ) (L : ℝ) (j : ℕ) (x : ℝ) : ℝ := ∫ t in (0 : ℝ)..x, hat N L j t

/-- Hat primitives are continuous. -/
theorem continuous_hatPrimitive (N : ℕ) (L : ℝ) (j : ℕ) : Continuous (hatPrimitive N L j) :=
  intervalIntegral.continuous_primitive (fun _ _ => (continuous_hat N L j).intervalIntegrable _ _) 0

/-! ### Matrices -/

/-- Assembled tridiagonal entry: `p` per element adjacent to node `i` on the diagonal, `q`
between neighbours, zero elsewhere. -/
def tridiagonal (N : ℕ) (p q : ℝ) (i j : ℕ) : ℝ :=
  if i = j then p * ((if 0 < i then 1 else 0) + (if i < N then 1 else 0))
  else if i = j + 1 ∨ j = i + 1 then q else 0

/-- Mass matrix entry: `Δ / 3` per adjacent element, `Δ / 6` between neighbours. -/
def massEntry (N : ℕ) (L : ℝ) : ℕ → ℕ → ℝ := tridiagonal N (width N L / 3) (width N L / 6)

/-- Stiffness matrix entry: `1 / Δ` per adjacent element, `-1 / Δ` between neighbours. -/
def stiffnessEntry (N : ℕ) (L : ℝ) : ℕ → ℕ → ℝ :=
  tridiagonal N (1 / width N L) (-(1 / width N L))

/-- Shear entry `H i j = ∫_0^L γ φ_i ∫_0^x φ_j`. -/
def shearEntry (γ : ℝ → ℝ) (N : ℕ) (L : ℝ) (i j : ℕ) : ℝ :=
  ∫ x in (0 : ℝ)..L, γ x * hat N L i x * hatPrimitive N L j x

/-- Complex matrix of real entries on the `N + 1` nodes. -/
def ofEntries (N : ℕ) (T : ℕ → ℕ → ℝ) : Matrix (Fin (N + 1)) (Fin (N + 1)) ℂ :=
  fun i j => (T i j : ℂ)

/-- Mass matrix `M`. -/
def massMatrix (N : ℕ) (L : ℝ) : Matrix (Fin (N + 1)) (Fin (N + 1)) ℂ :=
  ofEntries N (massEntry N L)

/-- Stiffness matrix `K`. -/
def stiffnessMatrix (N : ℕ) (L : ℝ) : Matrix (Fin (N + 1)) (Fin (N + 1)) ℂ :=
  ofEntries N (stiffnessEntry N L)

/-- Galerkin matrix `G = -i (H - Hᵀ) / 2` of the shear form; the kernel row encloses
`λ M + b K + i a (H - Hᵀ) / 2 = λ M - (a G - b K)`. -/
def shearMatrix (γ : ℝ → ℝ) (N : ℕ) (L : ℝ) : Matrix (Fin (N + 1)) (Fin (N + 1)) ℂ :=
  fun i j => -Complex.I * (((shearEntry γ N L i j - shearEntry γ N L j i) / 2 : ℝ) : ℂ)

/-- Complex nodal vector `u₀ - i u₁` of two real phases. -/
def phasor (N : ℕ) (u₀ u₁ : ℕ → ℝ) : Fin (N + 1) → ℂ :=
  fun j => (u₀ j : ℂ) - Complex.I * (u₁ j : ℂ)

/-- Discrete shear form `∑ H i j (u₁ i u₀ j - u₀ i u₁ j)`. -/
def shearSum (γ : ℝ → ℝ) (N : ℕ) (L : ℝ) (u₀ u₁ : ℕ → ℝ) : ℝ :=
  ∑ i ∈ range (N + 1), ∑ j ∈ range (N + 1), shearEntry γ N L i j * (u₁ i * u₀ j - u₀ i * u₁ j)

/-- Assembled tridiagonal entries are symmetric. -/
theorem tridiagonal_symm (N : ℕ) (p q : ℝ) (i j : ℕ) :
    tridiagonal N p q i j = tridiagonal N p q j i := by
  unfold tridiagonal
  by_cases h : i = j
  · subst h; rfl
  · simp only [h, Ne.symm h, if_false, or_comm]

private theorem adjacent_count (N : ℕ) (F : ℕ → ℝ) :
    ∑ i ∈ range (N + 1), ((if 0 < i then 1 else 0) + (if i < N then 1 else 0)) * F i =
      ∑ e ∈ range N, (F (e + 1) + F e) := by
  simp only [add_mul, Finset.sum_add_distrib]
  rw [Finset.sum_range_succ' (fun i => (if 0 < i then (1 : ℝ) else 0) * F i),
    Finset.sum_range_succ (fun i => (if i < N then (1 : ℝ) else 0) * F i)]
  simp only [Nat.succ_pos, if_true, one_mul, lt_irrefl, if_false, zero_mul, add_zero]
  congr 1
  exact Finset.sum_congr rfl fun i hi => by rw [if_pos (Finset.mem_range.mp hi), one_mul]

private theorem shifted_count (N : ℕ) (G : ℕ → ℝ) :
    ∑ j ∈ range (N + 1), (if j + 1 ∈ range (N + 1) then G j else 0) = ∑ j ∈ range N, G j := by
  rw [Finset.sum_range_succ]
  simp only [Finset.mem_range, lt_irrefl, if_false, add_zero]
  exact Finset.sum_congr rfl fun j hj => if_pos (by have := Finset.mem_range.mp hj; omega)

/-- Quadratic form of an assembled tridiagonal matrix. -/
theorem tridiagonal_form (N : ℕ) (p q : ℝ) (u : ℕ → ℝ) :
    ∑ i ∈ range (N + 1), ∑ j ∈ range (N + 1), tridiagonal N p q i j * (u i * u j) =
      ∑ e ∈ range N, (p * u e ^ 2 + 2 * q * (u e * u (e + 1)) + p * u (e + 1) ^ 2) := by
  have split : ∀ i j, tridiagonal N p q i j * (u i * u j) =
      ((if i = j then p * (((if 0 < i then 1 else 0) + (if i < N then 1 else 0)) * (u i * u i))
        else 0) + (if i = j + 1 then q * (u (j + 1) * u j) else 0)) +
        (if j = i + 1 then q * (u i * u (i + 1)) else 0) := by
    intro i j
    unfold tridiagonal
    by_cases h1 : i = j
    · subst h1; simp; ring
    · by_cases h2 : i = j + 1
      · subst h2
        simp [show j ≠ j + 1 + 1 by omega]
      · by_cases h3 : j = i + 1
        · subst h3; simp [h2]
        · simp [h1, h2, h3]
  conv_lhs => simp only [split, Finset.sum_add_distrib]
  have diag : ∑ i ∈ range (N + 1), ∑ j ∈ range (N + 1),
      (if i = j then p * (((if 0 < i then 1 else 0) + (if i < N then 1 else 0)) * (u i * u i))
        else 0) = ∑ e ∈ range N, p * (u (e + 1) * u (e + 1) + u e * u e) := by
    rw [Finset.sum_congr rfl fun i hi => (Finset.sum_ite_eq (range (N + 1)) i _).trans (if_pos hi),
      ← Finset.mul_sum, adjacent_count, Finset.mul_sum]
  have lower : ∑ i ∈ range (N + 1), ∑ j ∈ range (N + 1),
      (if i = j + 1 then q * (u (j + 1) * u j) else 0) = ∑ e ∈ range N, q * (u (e + 1) * u e) := by
    rw [Finset.sum_comm,
      Finset.sum_congr rfl fun j _ => Finset.sum_ite_eq' (range (N + 1)) (j + 1) _,
      shifted_count]
  have upper : ∑ i ∈ range (N + 1), ∑ j ∈ range (N + 1),
      (if j = i + 1 then q * (u i * u (i + 1)) else 0) = ∑ e ∈ range N, q * (u e * u (e + 1)) := by
    rw [Finset.sum_congr rfl fun i _ => Finset.sum_ite_eq' (range (N + 1)) (i + 1) _, shifted_count]
  rw [diag, lower, upper, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun e _ => by ring

/-- The mass matrix gives the mass form. -/
theorem massEntry_form (N : ℕ) (L : ℝ) (u : ℕ → ℝ) :
    ∑ i ∈ range (N + 1), ∑ j ∈ range (N + 1), massEntry N L i j * (u i * u j) = massForm N L u := by
  rw [massEntry, tridiagonal_form, massForm]
  exact Finset.sum_congr rfl fun e _ => by ring

/-- The stiffness matrix gives the stiffness form. -/
theorem stiffnessEntry_form (N : ℕ) (L : ℝ) (u : ℕ → ℝ) :
    ∑ i ∈ range (N + 1), ∑ j ∈ range (N + 1), stiffnessEntry N L i j * (u i * u j) =
      stiffnessForm N L u := by
  rw [stiffnessEntry, tridiagonal_form, stiffnessForm]
  exact Finset.sum_congr rfl fun e _ => by ring

/-- `re (c* T c)` at a phasor, for a real matrix `T`. -/
theorem ofEntries_re (N : ℕ) (T : ℕ → ℕ → ℝ) (u₀ u₁ : ℕ → ℝ) :
    (star (phasor N u₀ u₁) ⬝ᵥ (ofEntries N T *ᵥ phasor N u₀ u₁)).re =
      ∑ i ∈ range (N + 1), ∑ j ∈ range (N + 1), T i j * (u₀ i * u₀ j) +
        ∑ i ∈ range (N + 1), ∑ j ∈ range (N + 1), T i j * (u₁ i * u₁ j) := by
  simp only [dotProduct, mulVec, Pi.star_apply, Finset.mul_sum, Complex.re_sum]
  rw [← Finset.sum_add_distrib]
  rw [← Fin.sum_univ_eq_sum_range (fun i => ∑ j ∈ range (N + 1), T i j * (u₀ i * u₀ j) +
    ∑ j ∈ range (N + 1), T i j * (u₁ i * u₁ j)) (N + 1)]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [← Finset.sum_add_distrib,
    ← Fin.sum_univ_eq_sum_range (fun j => T i j * (u₀ i * u₀ j) + T i j * (u₁ i * u₁ j)) (N + 1)]
  refine Finset.sum_congr rfl fun j _ => ?_
  simp only [phasor, ofEntries, Complex.star_def, map_sub, map_mul, Complex.conj_ofReal,
    Complex.conj_I, Complex.mul_re, Complex.mul_im, Complex.sub_re, Complex.sub_im,
    Complex.ofReal_re, Complex.ofReal_im, Complex.I_re, Complex.I_im, Complex.neg_re,
    Complex.neg_im]
  ring

/-- `re (c* M c) = ‖v₀‖² + ‖v₁‖²` in mass-form terms. -/
theorem massMatrix_re (N : ℕ) (L : ℝ) (u₀ u₁ : ℕ → ℝ) :
    (star (phasor N u₀ u₁) ⬝ᵥ (massMatrix N L *ᵥ phasor N u₀ u₁)).re =
      massForm N L u₀ + massForm N L u₁ := by
  rw [massMatrix, ofEntries_re, massEntry_form, massEntry_form]

/-- `re (c* K c) = ‖v₀'‖² + ‖v₁'‖²` in stiffness-form terms. -/
theorem stiffnessMatrix_re (N : ℕ) (L : ℝ) (u₀ u₁ : ℕ → ℝ) :
    (star (phasor N u₀ u₁) ⬝ᵥ (stiffnessMatrix N L *ᵥ phasor N u₀ u₁)).re =
      stiffnessForm N L u₀ + stiffnessForm N L u₁ := by
  rw [stiffnessMatrix, ofEntries_re, stiffnessEntry_form, stiffnessEntry_form]

/-- `re (c* G c)` is the discrete shear form: the antisymmetric part of `H` carries it all. -/
theorem shearMatrix_re (γ : ℝ → ℝ) (N : ℕ) (L : ℝ) (u₀ u₁ : ℕ → ℝ) :
    (star (phasor N u₀ u₁) ⬝ᵥ (shearMatrix γ N L *ᵥ phasor N u₀ u₁)).re = shearSum γ N L u₀ u₁ := by
  have entry : ∀ i j : ℕ, let H := shearEntry γ N L; (star ((u₀ i : ℂ) - Complex.I * (u₁ i : ℂ)) *
      (-Complex.I * (((H i j - H j i) / 2 : ℝ) : ℂ) * ((u₀ j : ℂ) - Complex.I * (u₁ j : ℂ)))).re =
      (H i j * (u₁ i * u₀ j - u₀ i * u₁ j) + H j i * (u₁ j * u₀ i - u₀ j * u₁ i)) / 2 := by
    intro i j
    simp only [Complex.star_def, map_sub, map_mul, Complex.conj_ofReal, Complex.conj_I,
      Complex.mul_re, Complex.mul_im, Complex.sub_re, Complex.sub_im, Complex.ofReal_re,
      Complex.ofReal_im, Complex.I_re, Complex.I_im, Complex.neg_re, Complex.neg_im]
    ring
  simp only [dotProduct, mulVec, Pi.star_apply, Finset.mul_sum, Complex.re_sum, shearMatrix, phasor]
  simp only [entry]
  set H := shearEntry γ N L
  rw [Fin.sum_univ_eq_sum_range (fun i => ∑ j : Fin (N + 1),
    (H i j * (u₁ i * u₀ j - u₀ i * u₁ j) + H j i * (u₁ j * u₀ i - u₀ j * u₁ i)) / 2) (N + 1)]
  rw [Finset.sum_congr rfl fun i _ => Fin.sum_univ_eq_sum_range (fun j =>
    (H i j * (u₁ i * u₀ j - u₀ i * u₁ j) + H j i * (u₁ j * u₀ i - u₀ j * u₁ i)) / 2) (N + 1)]
  simp only [add_div, Finset.sum_add_distrib]
  rw [Finset.sum_comm (f := fun i j => H j i * (u₁ j * u₀ i - u₀ j * u₁ i) / 2)]
  simp only [shearSum, ← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by ring

/-- A symmetric real matrix is Hermitian. -/
theorem ofEntries_isHermitian (N : ℕ) (T : ℕ → ℕ → ℝ) (hT : ∀ i j, T i j = T j i) :
    (ofEntries N T).IsHermitian := by
  refine Matrix.IsHermitian.ext fun i j => ?_
  simp only [ofEntries, Complex.star_def, Complex.conj_ofReal, hT j i]

/-- `M` is Hermitian. -/
theorem massMatrix_isHermitian (N : ℕ) (L : ℝ) : (massMatrix N L).IsHermitian :=
  ofEntries_isHermitian N _ (tridiagonal_symm N _ _)

/-- `K` is Hermitian. -/
theorem stiffnessMatrix_isHermitian (N : ℕ) (L : ℝ) : (stiffnessMatrix N L).IsHermitian :=
  ofEntries_isHermitian N _ (tridiagonal_symm N _ _)

/-- `G` is Hermitian: `H - Hᵀ` is real skew. -/
theorem shearMatrix_isHermitian (γ : ℝ → ℝ) (N : ℕ) (L : ℝ) : (shearMatrix γ N L).IsHermitian := by
  refine Matrix.IsHermitian.ext fun i j => ?_
  simp only [shearMatrix, star_mul', star_neg, Complex.star_def,
    Complex.conj_I, Complex.conj_ofReal]
  push_cast
  ring

/-- A finite sum of interval integrable functions, pointwise. -/
theorem integrable_sum {ι : Type*} (s : Finset ι) {f : ι → ℝ → ℝ} {a b : ℝ}
    (h : ∀ i ∈ s, IntervalIntegrable (f i) volume a b) :
    IntervalIntegrable (fun x => ∑ i ∈ s, f i x) volume a b := by
  have := IntervalIntegrable.sum s h
  rwa [Finset.sum_fn] at this

/-- Primitive of the interpolant from the surface. -/
theorem interpolant_primitive (N : ℕ) (L : ℝ) (u : ℕ → ℝ) (x : ℝ) :
    ∫ t in (0 : ℝ)..x, interpolant N L u t = ∑ j ∈ range (N + 1), u j * hatPrimitive N L j x := by
  unfold interpolant hatPrimitive
  rw [intervalIntegral.integral_finsetSum fun j _ =>
    (show Continuous fun t => u j * hat N L j t from
      continuous_const.mul (continuous_hat N L j)).intervalIntegrable _ _]
  exact Finset.sum_congr rfl fun j _ => intervalIntegral.integral_const_mul _ _

/-- The continuum shear form of two interpolants is the discrete shear form. -/
theorem shear_interpolant {γ : ℝ → ℝ} (N : ℕ) {L : ℝ} (hγ : IntervalIntegrable γ volume 0 L)
    (u₀ u₁ : ℕ → ℝ) :
    ∫ x in (0 : ℝ)..L, γ x * (interpolant N L u₁ x * (∫ t in (0 : ℝ)..x, interpolant N L u₀ t) -
      interpolant N L u₀ x * ∫ t in (0 : ℝ)..x, interpolant N L u₁ t) = shearSum γ N L u₀ u₁ := by
  have pointwise : ∀ x, γ x * (interpolant N L u₁ x * (∫ t in (0 : ℝ)..x, interpolant N L u₀ t) -
      interpolant N L u₀ x * ∫ t in (0 : ℝ)..x, interpolant N L u₁ t) =
      ∑ i ∈ range (N + 1), ∑ j ∈ range (N + 1),
        (u₁ i * u₀ j - u₀ i * u₁ j) * (γ x * hat N L i x * hatPrimitive N L j x) := by
    intro x
    rw [interpolant_primitive, interpolant_primitive]
    unfold interpolant
    rw [Finset.sum_mul_sum, Finset.sum_mul_sum, ← Finset.sum_sub_distrib, Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [← Finset.sum_sub_distrib, Finset.mul_sum]
    exact Finset.sum_congr rfl fun j _ => by ring
  have integrable : ∀ i j, IntervalIntegrable
      (fun x => γ x * hat N L i x * hatPrimitive N L j x) volume 0 L := fun i j => by
    have := hγ.mul_continuousOn (show Continuous fun x => hat N L i x * hatPrimitive N L j x from
      (continuous_hat N L i).mul (continuous_hatPrimitive N L j)).continuousOn
    simpa only [mul_assoc] using this
  simp only [pointwise]
  rw [intervalIntegral.integral_finsetSum fun i _ => integrable_sum (range (N + 1))
      fun j _ => (integrable i j).const_mul (u₁ i * u₀ j - u₀ i * u₁ j)]
  unfold shearSum
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [intervalIntegral.integral_finsetSum fun j _ => (integrable i j).const_mul _]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [intervalIntegral.integral_const_mul, shearEntry]
  ring
end

end Navier.Semantics.DriftGalerkin
