import Mathlib.Analysis.InnerProductSpace.Spectrum
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Chebyshev.RootsExtrema
import Mathlib.LinearAlgebra.Eigenspace.Minpoly
import Navier.HangingFaceFlux.RepairContract.FiniteComparison.TailCoupling.ConstrainedShell.ResidualGram

/-! A polynomial response for the shifted eliminated block in physical mass.
The error uses the coupling to the common gradient projector. -/

namespace Navier.HangingFaceFlux.RepairContract.FiniteComparison.TailCoupling.ConstrainedShell

noncomputable section

open Polynomial

/-- The normalization of the Chebyshev residual on the spectral interval `[a,b]`. -/
def chebyshevDenominator (n : ℕ) (a b : ℝ) : ℝ :=
  (Chebyshev.T ℝ n).eval ((a + b) / (b - a))

/-- The polynomial residual is one at zero and small on the coercive spectrum. -/
def chebyshevResidualPolynomial (n : ℕ) (a b : ℝ) : ℝ[X] :=
  C (chebyshevDenominator n a b)⁻¹ *
    (Chebyshev.T ℝ n).comp (C ((a + b) / (b - a)) - C (2 / (b - a)) * X)

/-- Divide the vanishing polynomial `1 - r` by `X` to obtain the inverse polynomial. -/
def chebyshevInversePolynomial (n : ℕ) (a b : ℝ) : ℝ[X] :=
  (1 - chebyshevResidualPolynomial n a b).divX

/-- Uniform inverse-energy error per unit of quotient mass. -/
def chebyshevBudget (n : ℕ) (θ β : ℝ) : ℝ :=
  β * (1 - β) / ((β - θ) * chebyshevDenominator n (β - θ) (1 - θ) ^ 2)

theorem chebyshevDenominator_pos (n : ℕ) {a b : ℝ} (ha : 0 < a) (hab : a < b) :
    0 < chebyshevDenominator n a b := by
  apply zero_lt_one.trans_le
  apply Chebyshev.one_le_eval_T_real
  rw [le_div_iff₀ (sub_pos.mpr hab)]
  linarith only [ha]

theorem chebyshevResidualPolynomial_eval (n : ℕ) (a b x : ℝ) :
    (chebyshevResidualPolynomial n a b).eval x =
      (Chebyshev.T ℝ n).eval ((a + b - 2 * x) / (b - a)) / chebyshevDenominator n a b := by
  have affine : (a + b) / (b - a) - 2 / (b - a) * x = (a + b - 2 * x) / (b - a) := by
    ring
  simp only [chebyshevResidualPolynomial, eval_mul, eval_C, eval_comp, eval_sub, eval_X, affine]
  simp only [div_eq_inv_mul]

theorem chebyshevResidualPolynomial_eval_zero (n : ℕ) {a b : ℝ}
    (ha : 0 < a) (hab : a < b) : (chebyshevResidualPolynomial n a b).eval 0 = 1 := by
  rw [chebyshevResidualPolynomial_eval, mul_zero, sub_zero, ← chebyshevDenominator,
    div_self (chebyshevDenominator_pos n ha hab).ne']

theorem X_mul_chebyshevInversePolynomial (n : ℕ) {a b : ℝ} (ha : 0 < a) (hab : a < b) :
    X * chebyshevInversePolynomial n a b = 1 - chebyshevResidualPolynomial n a b := by
  have h := divX_mul_X_add (1 - chebyshevResidualPolynomial n a b)
  rw [coeff_zero_eq_eval_zero, eval_sub, eval_one,
    chebyshevResidualPolynomial_eval_zero n ha hab, sub_self, map_zero, add_zero, mul_comm] at h
  exact h

theorem chebyshevInversePolynomial_natDegree_le (n : ℕ) (a b : ℝ) :
    (chebyshevInversePolynomial n a b).natDegree ≤ n - 1 := by
  rw [chebyshevInversePolynomial, natDegree_divX_eq_natDegree_tsub_one]
  apply Nat.sub_le_sub_right
  refine (natDegree_sub_le _ _).trans (max_le (by simp) ?_)
  unfold chebyshevResidualPolynomial
  refine (natDegree_C_mul_le _ _).trans (natDegree_comp_le.trans ?_)
  rw [Chebyshev.natDegree_T, Int.natAbs_natCast]
  have h : (C ((a + b) / (b - a)) - C (2 / (b - a)) * X).natDegree ≤ 1 := by
    refine (natDegree_sub_le _ _).trans (max_le (by simp) ?_)
    exact (natDegree_C_mul_le _ _).trans (by simp)
  simpa using Nat.mul_le_mul_left n h

theorem abs_chebyshevResidualPolynomial_eval_le (n : ℕ) {a b x : ℝ}
    (ha : 0 < a) (hab : a < b) (hx : x ∈ Set.Icc a b) :
    |(chebyshevResidualPolynomial n a b).eval x| ≤ 1 / chebyshevDenominator n a b := by
  have hden := chebyshevDenominator_pos n ha hab
  have harg : |(a + b - 2 * x) / (b - a)| ≤ 1 := by
    rw [abs_le, le_div_iff₀ (sub_pos.mpr hab), div_le_iff₀ (sub_pos.mpr hab)]
    exact ⟨by linarith only [hx.2], by linarith only [hx.1]⟩
  rw [chebyshevResidualPolynomial_eval, abs_div, abs_of_pos hden]
  exact div_le_div_of_nonneg_right (Chebyshev.abs_eval_T_real_le_one n harg) hden.le

/-- The variation of the unscaled load weight across the admitted spectrum.
After clearing the positive denominators the difference factors into nonnegative terms. -/
theorem contractionLoadWeight_le {θ β x : ℝ} (hθ : 0 ≤ θ) (hgap : θ < β)
    (hβ : β < 1) (hx : x ∈ Set.Icc (β - θ) (1 - θ)) :
    (x + θ) * (1 - x - θ) / x ≤ β * (1 - β) / (β - θ) := by
  have ha := sub_pos.mpr hgap
  have hx₀ := ha.trans_le hx.1
  have hθ₁ : 0 ≤ 1 - θ := by linarith only [hgap, hβ]
  have factor := mul_nonneg (sub_nonneg.mpr hx.1)
    (add_nonneg (mul_nonneg ha.le hx₀.le) (mul_nonneg hθ hθ₁))
  rw [div_le_div_iff₀ hx₀ ha]
  linarith only [show
    β * (1 - β) * x - (x + θ) * (1 - x - θ) * (β - θ) =
      (x - (β - θ)) * ((β - θ) * x + θ * (1 - θ)) by ring, factor]

/-- The polynomial whose joint load moments determine the retained score. -/
def chebyshevScorePolynomial (n : ℕ) (a b : ℝ) : ℝ[X] :=
  let q := chebyshevInversePolynomial n a b
  q + q - q * X * q

theorem chebyshevScorePolynomial_natDegree_le (n : ℕ) (a b : ℝ) :
    (chebyshevScorePolynomial n a b).natDegree ≤ 2 * (n - 1) + 1 := by
  let q := chebyshevInversePolynomial n a b
  have hq : q.natDegree ≤ n - 1 := chebyshevInversePolynomial_natDegree_le n a b
  have hsum := (natDegree_add_le q q).trans (max_le hq hq)
  have hprod : (q * X * q).natDegree ≤ 2 * (n - 1) + 1 := by
    have hx : (q * X).natDegree ≤ q.natDegree + 1 := by
      simpa using natDegree_mul_le (p := q) (q := X)
    exact natDegree_mul_le.trans (by omega)
  exact (natDegree_sub_le _ _).trans (max_le (hsum.trans (by omega)) hprod)

/-- The scalar quadratic factor that controls the inverse-energy remainder. -/
theorem chebyshev_weightedResidual_le (n : ℕ) {θ β x : ℝ} (hθ : 0 ≤ θ) (hgap : θ < β)
    (hβ : β < 1) (hx : x ∈ Set.Icc (β - θ) (1 - θ)) :
    (x + θ) * (1 - x - θ) *
      (chebyshevResidualPolynomial n (β - θ) (1 - θ)).eval x ^ 2 ≤
        chebyshevBudget n θ β * x := by
  let d := chebyshevDenominator n (β - θ) (1 - θ)
  let r := (chebyshevResidualPolynomial n (β - θ) (1 - θ)).eval x
  have ha := sub_pos.mpr hgap
  have hab : β - θ < 1 - θ := sub_lt_sub_right hβ θ
  have hx₀ := ha.trans_le hx.1
  have hd : 0 < d := chebyshevDenominator_pos n ha hab
  have hr : r ^ 2 ≤ (1 / d) ^ 2 := by
    rw [← sq_abs r]
    exact (sq_le_sq₀ (abs_nonneg r) (by positivity)).mpr
      (abs_chebyshevResidualPolynomial_eval_le n ha hab hx)
  have hw : 0 ≤ (x + θ) * (1 - x - θ) :=
    mul_nonneg (add_nonneg hx₀.le hθ) (by linarith only [hx.2])
  have hweight := (div_le_iff₀ hx₀).mp (contractionLoadWeight_le hθ hgap hβ hx)
  change (x + θ) * (1 - x - θ) * r ^ 2 ≤ chebyshevBudget n θ β * x
  calc
    _ ≤ (x + θ) * (1 - x - θ) * (1 / d) ^ 2 := mul_le_mul_of_nonneg_left hr hw
    _ ≤ (β * (1 - β) / (β - θ) * x) * (1 / d) ^ 2 :=
      mul_le_mul_of_nonneg_right hweight (sq_nonneg _)
    _ = _ := by
      unfold chebyshevBudget
      change _ = β * (1 - β) / ((β - θ) * d ^ 2) * x
      rw [div_mul_eq_div_div, div_pow]
      ring

-- Kernel reduction alone checks this witness. Avoid generating an unsafe recursive twin.
private noncomputable def chebyshevRationalPair (x : ℚ) (n : ℕ) : ℚ × ℚ :=
  Nat.rec (motive := fun _ => ℚ × ℚ) (1, x)
    (fun _ values => (values.2, 2 * x * values.2 - values.1)) n

private theorem chebyshevRationalPair_succ (x : ℚ) (n : ℕ) :
    chebyshevRationalPair x (n + 1) =
      ((chebyshevRationalPair x n).2, 2 * x * (chebyshevRationalPair x n).2 -
        (chebyshevRationalPair x n).1) := rfl

private theorem chebyshevRationalPair_cast (x : ℚ) (n : ℕ) :
    ((chebyshevRationalPair x n).1 : ℝ) = (Chebyshev.T ℝ n).eval (x : ℝ) ∧
    ((chebyshevRationalPair x n).2 : ℝ) = (Chebyshev.T ℝ ((n : ℤ) + 1)).eval (x : ℝ) := by
  induction n with
  | zero => simp [chebyshevRationalPair]
  | succ n ih =>
    constructor
    · simpa [chebyshevRationalPair_succ, Int.natCast_succ] using ih.2
    · rw [Int.natCast_succ, show (n : ℤ) + 1 + 1 = (n : ℤ) + 2 by omega, Chebyshev.T_add_two]
      simp [chebyshevRationalPair_succ, ih.1, ih.2]

theorem preferredChebyshevBudget_eq :
    chebyshevBudget 26 (27 / 100) (11 / 40) =
      319 / (8 * (Chebyshev.T ℝ 26).eval (147 / 145) ^ 2) := by
  have harg : ((11 / 40 - 27 / 100) + (1 - 27 / 100 : ℝ)) /
      ((1 - 27 / 100) - (11 / 40 - 27 / 100)) = 147 / 145 := by norm_num
  unfold chebyshevBudget chebyshevDenominator
  rw [harg]
  simp only [div_mul_eq_div_div]
  norm_num

/-- Strict rational validation of the degree-25 response budget. -/
theorem preferredChebyshevBudget_lt :
    chebyshevBudget 26 (27 / 100) (11 / 40) < (143 / 5000 : ℝ) := by
  have hExact : (319 / 8 : ℚ) / (chebyshevRationalPair (147 / 145) 26).1 ^ 2 < 143 / 5000 := by
    decide +kernel
  have hReal := Rat.cast_lt (K := ℝ).mpr hExact
  push_cast at hReal
  rw [(chebyshevRationalPair_cast (147 / 145) 26).1] at hReal
  push_cast at hReal
  rw [preferredChebyshevBudget_eq, div_mul_eq_div_div]
  exact hReal

theorem chebyshevBudget_nonneg (n : ℕ) {θ β : ℝ} (hθ : 0 ≤ θ) (hgap : θ < β)
    (hβ : β < 1) : 0 ≤ chebyshevBudget n θ β :=
  div_nonneg (mul_nonneg (hθ.trans hgap.le) (sub_nonneg.mpr hβ.le))
    (mul_nonneg (sub_nonneg.mpr hgap.le) (sq_nonneg _))

section Spectral

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
  [FiniteDimensional ℝ H]

private theorem eigenbasis_aeval_coordinate {K : H →ₗ[ℝ] H} (hK : K.IsSymmetric)
    (p : ℝ[X]) (u : H) (i : Fin (Module.finrank ℝ H)) :
    (hK.eigenvectorBasis rfl).repr (p.aeval K u) i =
      p.eval (hK.eigenvalues rfl i) * (hK.eigenvectorBasis rfl).repr u i := by
  let e := hK.eigenvectorBasis rfl
  let eigenvalue := hK.eigenvalues rfl
  change e.repr (p.aeval K u) i = p.eval (eigenvalue i) * e.repr u i
  have hp (j : Fin (Module.finrank ℝ H)) : p.aeval K (e j) = p.eval (eigenvalue j) • e j :=
    Module.End.aeval_apply_of_hasEigenvector (hK.hasEigenvector_eigenvectorBasis rfl j)
  conv_lhs => rw [← e.sum_repr u, map_sum, e.repr_apply_apply, inner_sum]
  simp_rw [map_smul, hp]
  rw [Finset.sum_eq_single i]
  · simp [real_inner_smul_right, mul_comm]
  · intro j _ hji
    simp [real_inner_smul_right, e.inner_eq_zero hji.symm]
  · simp

private theorem eigenbasis_inner_eq_sum {K : H →ₗ[ℝ] H} (hK : K.IsSymmetric) (u w : H) :
    inner ℝ u w =
      ∑ i, (hK.eigenvectorBasis rfl).repr u i * (hK.eigenvectorBasis rfl).repr w i := by
  let e := hK.eigenvectorBasis rfl
  change inner ℝ u w = ∑ i, e.repr u i * e.repr w i
  simp_rw [e.repr_apply_apply]
  rw [← e.sum_inner_mul_inner u w]
  exact Finset.sum_congr rfl fun i _ => by rw [real_inner_comm (e i) u]

private theorem eigenbasis_aeval_isSymmetric {K : H →ₗ[ℝ] H} (hK : K.IsSymmetric) (p : ℝ[X]) :
    (p.aeval K).IsSymmetric := by
  intro u w
  rw [eigenbasis_inner_eq_sum hK (p.aeval K u) w, eigenbasis_inner_eq_sum hK u (p.aeval K w)]
  simp only [eigenbasis_aeval_coordinate]
  exact Finset.sum_congr rfl fun i _ => by ring

/-- A quadratic bound in the eliminated eigenbasis. Both factors in the load
weight are evaluated on the same eigenvalue as the Chebyshev residual. -/
private theorem chebyshev_contractionForm_le (n : ℕ) (K : H →ₗ[ℝ] H)
    (hK : K.IsSymmetric) {θ β : ℝ} (hθ : 0 ≤ θ) (hgap : θ < β) (hβ : β < 1)
    (hlower : ∀ u, (β - θ) * ‖u‖ ^ 2 ≤ inner ℝ (K u) u)
    (hupper : ∀ u, inner ℝ (K u) u ≤ (1 - θ) * ‖u‖ ^ 2) (w : H) :
    let r := chebyshevResidualPolynomial n (β - θ) (1 - θ)
    let z := r.aeval K w
    inner ℝ (K z + θ • z) z - ‖K z + θ • z‖ ^ 2 ≤
      chebyshevBudget n θ β * inner ℝ (K w) w := by
  let r := chebyshevResidualPolynomial n (β - θ) (1 - θ)
  let z := r.aeval K w
  let e := hK.eigenvectorBasis rfl
  let eigenvalue := hK.eigenvalues rfl
  have hdiag (u : H) (i : Fin (Module.finrank ℝ H)) : e.repr (K u) i = eigenvalue i * e.repr u i :=
    hK.eigenvectorBasis_apply_self_apply rfl u i
  have hshift (u : H) (i : Fin (Module.finrank ℝ H)) :
      e.repr (K u + θ • u) i = (eigenvalue i + θ) * e.repr u i := by
    rw [e.repr_apply_apply, inner_add_right, real_inner_smul_right, ← e.repr_apply_apply,
      ← e.repr_apply_apply, hdiag, add_mul]
  have hspec (i : Fin (Module.finrank ℝ H)) : eigenvalue i ∈ Set.Icc (β - θ) (1 - θ) := by
    have henergy : inner ℝ (K (e i)) (e i) = eigenvalue i := by
      change inner ℝ (K (hK.eigenvectorBasis rfl i)) (e i) = eigenvalue i
      rw [hK.apply_eigenvectorBasis, real_inner_smul_left, real_inner_self_eq_norm_sq, e.norm_eq_one]
      simp only [one_pow, mul_one]
      rfl
    exact ⟨by simpa [henergy] using hlower (e i), by simpa [henergy] using hupper (e i)⟩
  change inner ℝ (K z + θ • z) z - ‖K z + θ • z‖ ^ 2 ≤
    chebyshevBudget n θ β * inner ℝ (K w) w
  rw [← real_inner_self_eq_norm_sq, eigenbasis_inner_eq_sum hK (K z + θ • z) z,
    eigenbasis_inner_eq_sum hK (K z + θ • z) (K z + θ • z),
    eigenbasis_inner_eq_sum hK (K w) w, ← Finset.sum_sub_distrib, Finset.mul_sum]
  refine Finset.sum_le_sum (fun i _ => ?_)
  change e.repr (K z + θ • z) i * e.repr z i -
    e.repr (K z + θ • z) i * e.repr (K z + θ • z) i ≤
      chebyshevBudget n θ β * (e.repr (K w) i * e.repr w i)
  have hz : e.repr z i = r.eval (eigenvalue i) * e.repr w i := eigenbasis_aeval_coordinate hK r w i
  rw [hshift, hz, hdiag]
  calc
    _ = ((eigenvalue i + θ) * (1 - eigenvalue i - θ) * (r.eval (eigenvalue i)) ^ 2) * (e.repr w i) ^ 2 := by ring
    _ ≤ (chebyshevBudget n θ β * eigenvalue i) * (e.repr w i) ^ 2 :=
      mul_le_mul_of_nonneg_right (chebyshev_weightedResidual_le n hθ hgap hβ (hspec i)) (sq_nonneg _)
    _ = _ := by ring

/-- Bound the polynomial residual in inverse energy using the adjoint load
inequality against the contraction defect of the eliminated block. -/
theorem chebyshevResponsePenalty_le_of_contraction
    {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℝ F]
    (n : ℕ) (K : H →ₗ[ℝ] H) (hK : K.IsSymmetric)
    {θ β : ℝ} (hθ : 0 ≤ θ) (hgap : θ < β) (hβ : β < 1)
    (hlower : ∀ u, (β - θ) * ‖u‖ ^ 2 ≤ inner ℝ (K u) u)
    (hupper : ∀ u, inner ℝ (K u) u ≤ (1 - θ) * ‖u‖ ^ 2)
    (adjointLoad : H → F) (hload : ∀ u, ‖adjointLoad u‖ ^ 2 ≤
      inner ℝ (K u + θ • u) u - ‖K u + θ • u‖ ^ 2)
    (v : F) (b : H) (hpair : ∀ u, inner ℝ b u = inner ℝ v (adjointLoad u)) {w : H}
    (hsolve : K w = (chebyshevResidualPolynomial n (β - θ) (1 - θ)).aeval K b) :
    0 ≤ inner ℝ (K w) w ∧ inner ℝ (K w) w ≤ chebyshevBudget n θ β * ‖v‖ ^ 2 := by
  let r := chebyshevResidualPolynomial n (β - θ) (1 - θ)
  let e := inner ℝ (K w) w
  let c := chebyshevBudget n θ β
  have he : 0 ≤ e := (mul_nonneg (sub_nonneg.mpr hgap.le) (sq_nonneg _)).trans (hlower w)
  have henergy : ‖adjointLoad (r.aeval K w)‖ ^ 2 ≤ c * e :=
    (hload _).trans (chebyshev_contractionForm_le n K hK hθ hgap hβ hlower hupper w)
  have hsymm := eigenbasis_aeval_isSymmetric hK r b w
  have hdual : e ≤ ‖v‖ * ‖adjointLoad (r.aeval K w)‖ := by
    dsimp only [e]
    rw [hsolve, hsymm, hpair]
    exact real_inner_le_norm _ _
  have hsquare : e ^ 2 ≤ (c * ‖v‖ ^ 2) * e := by
    calc
      _ ≤ (‖v‖ * ‖adjointLoad (r.aeval K w)‖) ^ 2 := (sq_le_sq₀ he (by positivity)).mpr hdual
      _ = ‖v‖ ^ 2 * ‖adjointLoad (r.aeval K w)‖ ^ 2 := by rw [mul_pow]
      _ ≤ ‖v‖ ^ 2 * (c * e) := mul_le_mul_of_nonneg_left henergy (sq_nonneg _)
      _ = _ := by ring
  refine ⟨he, ?_⟩
  change e ≤ c * ‖v‖ ^ 2
  rcases he.eq_or_lt with hzero | hpos
  · rw [← hzero]
    exact mul_nonneg (chebyshevBudget_nonneg n hθ hgap hβ) (sq_nonneg _)
  · exact le_of_mul_le_mul_right (by simpa only [pow_two] using hsquare) hpos

end Spectral

section Projection

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
variable (U G : Submodule ℝ E) [U.HasOrthogonalProjection] [G.HasOrthogonalProjection]

/-- The adjoint of the mixed load restricted to mass-orthogonal representatives. -/
def orthogonalProjectionLoadAdjoint : U →ₗ[ℝ] Uᗮ :=
  Uᗮ.orthogonalProjectionOnto.toLinearMap.comp (G.starProjection.toLinearMap.comp U.subtype)

theorem orthogonalProjectionLoadAdjoint_pair (θ : ℝ) (v : Uᗮ) (u : U) :
    inner ℝ (shiftedProjectionLoad U G θ (v : E)) u =
      inner ℝ v (orthogonalProjectionLoadAdjoint U G u) := by
  have horth : inner ℝ (u : E) (v : E) = 0 :=
    (U.mem_orthogonal (v : E)).mp v.property (u : E) u.property
  rw [shiftedProjectionLoad_pair, shiftedProjectionCross, horth, mul_zero, sub_zero]
  change inner ℝ (G.starProjection (u : E)) (v : E) =
    inner ℝ (v : E) (Uᗮ.starProjection (G.starProjection (u : E)))
  rw [← Uᗮ.inner_starProjection_left_eq_right, Uᗮ.starProjection_eq_self_iff.mpr v.property,
    real_inner_comm]

/-- The full complementary load Gram equals the contraction defect of the eliminated block.
Restricting to fewer retained directions can only decrease that Gram. -/
theorem orthogonalProjectionLoadAdjoint_norm_sq (θ : ℝ) (u : U) :
    ‖orthogonalProjectionLoadAdjoint U G u‖ ^ 2 =
      inner ℝ (shiftedProjectionBlock U G θ u + θ • u) u -
        ‖shiftedProjectionBlock U G θ u + θ • u‖ ^ 2 := by
  have hunshift : shiftedProjectionBlock U G θ u + θ • u =
      U.orthogonalProjectionOnto (G.starProjection (u : E)) := by
    change U.orthogonalProjectionOnto (G.starProjection (u : E)) - θ • u + θ • u = _
    exact sub_add_cancel _ _
  rw [hunshift, U.inner_orthogonalProjectionOnto_eq_of_mem_right,
    ← inner_projection_projection G, real_inner_self_eq_norm_sq]
  change ‖Uᗮ.starProjection (G.starProjection (u : E))‖ ^ 2 =
    ‖G.starProjection (u : E)‖ ^ 2 - ‖U.starProjection (G.starProjection (u : E))‖ ^ 2
  linarith only [U.norm_sq_eq_add_norm_sq_starProjection (G.starProjection (u : E))]

theorem shiftedProjectionBlock_isSymmetric (θ : ℝ) : (shiftedProjectionBlock U G θ).IsSymmetric := by
  intro u w
  rw [real_inner_comm (shiftedProjectionBlock U G θ w) u,
    shiftedProjectionBlock_inner, shiftedProjectionBlock_inner,
    shiftedProjectionCross, shiftedProjectionCross, G.inner_starProjection_left_eq_right,
    real_inner_comm (G.starProjection (w : E)) (u : E), real_inner_comm (w : E) (u : E)]

theorem shiftedProjectionBlock_spectral_bounds {θ β : ℝ}
    (hlocal : ∀ u : U, β * ‖u‖ ^ 2 ≤ ‖G.starProjection (u : E)‖ ^ 2) (u : U) :
    (β - θ) * ‖u‖ ^ 2 ≤ inner ℝ (shiftedProjectionBlock U G θ u) u ∧
      inner ℝ (shiftedProjectionBlock U G θ u) u ≤ (1 - θ) * ‖u‖ ^ 2 := by
  have hproj : ‖G.starProjection (u : E)‖ ^ 2 ≤ ‖u‖ ^ 2 := norm_sq_projection_le G (u : E)
  rw [shiftedProjectionBlock_energy, shiftedProjectionForm]
  change (β - θ) * ‖u‖ ^ 2 ≤ ‖G.starProjection (u : E)‖ ^ 2 - θ * ‖u‖ ^ 2 ∧
    ‖G.starProjection (u : E)‖ ^ 2 - θ * ‖u‖ ^ 2 ≤ (1 - θ) * ‖u‖ ^ 2
  exact ⟨by linarith only [hlocal u], by linarith only [hproj]⟩

/-- Evaluate the inverse polynomial on the actual shifted block and apply it to the
registered mixed load. The map accepts fields in the physical mass space. -/
def chebyshevProjectionResponse (θ β : ℝ) (n : ℕ) : E →ₗ[ℝ] U :=
  ((chebyshevInversePolynomial n (β - θ) (1 - θ)).aeval (shiftedProjectionBlock U G θ)).comp
    (shiftedProjectionLoad U G θ)

theorem chebyshevProjectionResponse_residual (n : ℕ) {θ β : ℝ} (hgap : θ < β) (hβ : β < 1)
    (v : E) :
    shiftedProjectionLoad U G θ (v - (chebyshevProjectionResponse U G θ β n v : E)) =
      (chebyshevResidualPolynomial n (β - θ) (1 - θ)).aeval (shiftedProjectionBlock U G θ)
        (shiftedProjectionLoad U G θ v) := by
  let K := shiftedProjectionBlock U G θ
  let b := shiftedProjectionLoad U G θ v
  let Y := chebyshevProjectionResponse U G θ β n
  let r := chebyshevResidualPolynomial n (β - θ) (1 - θ)
  have hcorrected := shiftedProjectionLoad_correctedComplement U G θ
    (LinearMap.id : E →ₗ[ℝ] E) Y v
  have hresponse : K (Y v) = b - r.aeval K b := by
    have hpoly := X_mul_chebyshevInversePolynomial n (sub_pos.mpr hgap) (sub_lt_sub_right hβ θ)
    have h := congrArg (fun p : ℝ[X] => p.aeval K b) hpoly
    change K ((chebyshevInversePolynomial n (β - θ) (1 - θ)).aeval K b) = b - r.aeval K b
    simpa only [map_mul, map_sub, map_one, aeval_X, Module.End.mul_apply, LinearMap.sub_apply,
      Module.End.one_apply] using h
  change shiftedProjectionLoad U G θ (v - (Y v : E)) = b - K (Y v) at hcorrected
  change shiftedProjectionLoad U G θ (v - (Y v : E)) = r.aeval K b
  rw [hcorrected, hresponse, sub_sub_cancel]

variable [FiniteDimensional ℝ U]

/-- Exact square completion for the polynomial response and its inverse-energy error.
Each direction uses the mass of its uncorrected mass-orthogonal representative. -/
theorem chebyshevProjectionResponse_remainder (n : ℕ) {θ β : ℝ}
    (hθ : 0 ≤ θ) (hgap : θ < β) (hβ : β < 1)
    (hlocal : ∀ u : U, β * ‖u‖ ^ 2 ≤ ‖G.starProjection (u : E)‖ ^ 2)
    (v : E) (orth : v ∈ Uᗮ) :
    let K := shiftedProjectionBlock U G θ
    let V := v - (chebyshevProjectionResponse U G θ β n v : E)
    ∃ w : U,
      K w = (chebyshevResidualPolynomial n (β - θ) (1 - θ)).aeval K
        (shiftedProjectionLoad U G θ v) ∧
      0 ≤ inner ℝ (K w) w ∧
      inner ℝ (K w) w ≤ chebyshevBudget n θ β * ‖v‖ ^ 2 ∧
      ∀ u : U, shiftedProjectionForm G θ ((u : E) + V) =
        shiftedProjectionForm G θ V - inner ℝ (K w) w +
          shiftedProjectionForm G θ ((u + w : U) : E) := by
  let K := shiftedProjectionBlock U G θ
  let V := v - (chebyshevProjectionResponse U G θ β n v : E)
  have hlower (u : U) : (β - θ) * ‖u‖ ^ 2 ≤ inner ℝ (K u) u :=
    (shiftedProjectionBlock_spectral_bounds U G hlocal u).1
  have hupper (u : U) : inner ℝ (K u) u ≤ (1 - θ) * ‖u‖ ^ 2 :=
    (shiftedProjectionBlock_spectral_bounds U G hlocal u).2
  have hsurj : Function.Surjective K := by
    apply LinearMap.surjective_of_injective
    apply LinearMap.ker_eq_bot.mp
    refine LinearMap.ker_eq_bot'.mpr (fun u hu => ?_)
    have h := hlower u
    rw [hu, inner_zero_left] at h
    by_contra hne
    exact (not_le_of_gt (mul_pos (sub_pos.mpr hgap) (pow_pos (norm_pos_iff.mpr hne) 2))) h
  obtain ⟨w, hsolve⟩ := hsurj (shiftedProjectionLoad U G θ V)
  have hresidual := hsolve.trans (chebyshevProjectionResponse_residual U G n hgap hβ v)
  obtain ⟨hpos, hle⟩ := chebyshevResponsePenalty_le_of_contraction n K
    (shiftedProjectionBlock_isSymmetric U G θ) hθ hgap hβ hlower hupper
    (orthogonalProjectionLoadAdjoint U G) (fun u => (orthogonalProjectionLoadAdjoint_norm_sq U G θ u).le)
    (⟨v, orth⟩ : Uᗮ) (shiftedProjectionLoad U G θ v)
    (orthogonalProjectionLoadAdjoint_pair U G θ ⟨v, orth⟩) hresidual
  refine ⟨w, hresidual, hpos, hle, fun u => ?_⟩
  let g := G.orthogonalProjectionOnto V
  have hsolveGrad := hsolve.trans (shiftedProjectionLoad_eq_feasible_add_residual U G θ V g)
  have hzero : G.orthogonalProjectionOnto V - g = 0 := sub_self _
  have hz : gradientResidual G V (g : E) = 0 := sub_self _
  have hv := shiftedProjectionForm_eq_feasible_add_residual_sq G θ (v := V) g.property
  rw [hz, norm_zero, zero_pow (by decide : (2 : ℕ) ≠ 0), add_zero] at hv
  have h := shiftedProjectionForm_eq_scalarResidualSchur_add U G θ V g w hsolveGrad u
  simpa only [hzero, norm_zero, zero_pow (by decide : (2 : ℕ) ≠ 0), add_zero, ← hv] using h

/-- The shifted Schur infimum equals the retained score minus the inverse-energy Gram. -/
theorem chebyshevProjectionSchur_eq_with_remainder (n : ℕ) {θ β : ℝ}
    (hθ : 0 ≤ θ) (hgap : θ < β) (hβ : β < 1)
    (hlocal : ∀ u : U, β * ‖u‖ ^ 2 ≤ ‖G.starProjection (u : E)‖ ^ 2)
    (v : E) (orth : v ∈ Uᗮ) :
    let K := shiftedProjectionBlock U G θ
    let V := v - (chebyshevProjectionResponse U G θ β n v : E)
    ∃ w : U,
      K w = (chebyshevResidualPolynomial n (β - θ) (1 - θ)).aeval K
        (shiftedProjectionLoad U G θ v) ∧
      0 ≤ inner ℝ (K w) w ∧
      inner ℝ (K w) w ≤ chebyshevBudget n θ β * ‖v‖ ^ 2 ∧
      (⨅ u : U, shiftedProjectionForm G θ ((u : E) + v)) =
        shiftedProjectionForm G θ V - inner ℝ (K w) w := by
  obtain ⟨w, hsolve, hnonneg, hbudget, hsquare⟩ :=
    chebyshevProjectionResponse_remainder U G n hθ hgap hβ hlocal v orth
  let K := shiftedProjectionBlock U G θ
  let y := chebyshevProjectionResponse U G θ β n v
  let V := v - (y : E)
  let S := shiftedProjectionForm G θ V - inner ℝ (K w) w
  have hshift (u : U) : ((u + y : U) : E) + V = (u : E) + v := by
    rw [Submodule.coe_add]
    dsimp only [V]
    abel
  have hmin (u : U) : S ≤ shiftedProjectionForm G θ ((u : E) + v) := by
    rw [← hshift u, hsquare]
    apply le_add_of_nonneg_right
    rw [← shiftedProjectionBlock_energy U G θ]
    exact (mul_nonneg (sub_nonneg.mpr hgap.le) (sq_nonneg _)).trans
      (shiftedProjectionBlock_spectral_bounds U G hlocal (u + y + w)).1
  refine ⟨w, hsolve, hnonneg, hbudget, le_antisymm ?_ (le_ciInf hmin)⟩
  have attain : shiftedProjectionForm G θ ((-y - w : U) + (v : E)) = S := by
    rw [← hshift (-y - w), hsquare, show -y - w + y + w = 0 by abel]
    change S + shiftedProjectionForm G θ (0 : E) = S
    simp [shiftedProjectionForm]
  refine (ciInf_le ⟨S, ?_⟩ (-y - w)).trans_eq attain
  rintro _ ⟨u, rfl⟩
  exact hmin u

/-- Express the corrected retained form using the same shifted block and mixed load. -/
theorem chebyshevProjectionScore_eq_polynomial (n : ℕ) (θ β : ℝ) (v : E) :
    let K := shiftedProjectionBlock U G θ
    let b := shiftedProjectionLoad U G θ v
    let h := chebyshevScorePolynomial n (β - θ) (1 - θ)
    let V := v - (chebyshevProjectionResponse U G θ β n v : E)
    shiftedProjectionForm G θ V = shiftedProjectionForm G θ v - inner ℝ b (h.aeval K b) := by
  let K := shiftedProjectionBlock U G θ
  let b := shiftedProjectionLoad U G θ v
  let q := chebyshevInversePolynomial n (β - θ) (1 - θ)
  let y := chebyshevProjectionResponse U G θ β n v
  have henergy : shiftedProjectionForm G θ (-(y : E)) = inner ℝ (K y) y := by
    rw [shiftedProjectionForm, map_neg, norm_neg, norm_neg, ← shiftedProjectionForm]
    exact (shiftedProjectionBlock_energy U G θ y).symm
  have hcross : shiftedProjectionCross G θ (-(y : E)) v = -inner ℝ b y := by
    dsimp only [b]
    rw [shiftedProjectionLoad_pair, shiftedProjectionCross, shiftedProjectionCross,
      map_neg, inner_neg_left, inner_neg_left]
    ring
  have hpoly :
      (chebyshevScorePolynomial n (β - θ) (1 - θ)).aeval K b = y + y - q.aeval K (K y) := by
    unfold chebyshevScorePolynomial
    change (q + q - q * X * q).aeval K b = _
    simp only [map_add, map_sub, map_mul, aeval_X, LinearMap.add_apply, LinearMap.sub_apply,
      Module.End.mul_apply]
    rfl
  have hpair : inner ℝ b (q.aeval K (K y)) = inner ℝ (K y) y := by
    rw [← eigenbasis_aeval_isSymmetric (shiftedProjectionBlock_isSymmetric U G θ) q b (K y)]
    exact real_inner_comm (K y) y
  change shiftedProjectionForm G θ (v - (y : E)) = _
  rw [show v - (y : E) = -(y : E) + v by abel, shiftedProjectionForm_add,
    henergy, hcross, hpoly, inner_sub_right, inner_add_right, hpair]
  ring

/-- For the degree-25 inverse polynomial there are fifty-two joint load moments.
Each pairing evaluates the whole retained direction before taking the moment. -/
theorem preferredChebyshevProjectionScore_eq_jointMoments (v : E) :
    let K := shiftedProjectionBlock U G (27 / 100)
    let b := shiftedProjectionLoad U G (27 / 100) v
    let h := chebyshevScorePolynomial 26 (1 / 200) (73 / 100)
    let V := v - (chebyshevProjectionResponse U G (27 / 100) (11 / 40) 26 v : E)
    shiftedProjectionForm G (27 / 100) V = shiftedProjectionForm G (27 / 100) v -
      ∑ j ∈ Finset.range 52, h.coeff j * inner ℝ b ((K ^ j) b) := by
  let K := shiftedProjectionBlock U G (27 / 100)
  let b := shiftedProjectionLoad U G (27 / 100) v
  let h := chebyshevScorePolynomial 26 (1 / 200) (73 / 100)
  let V := v - (chebyshevProjectionResponse U G (27 / 100) (11 / 40) 26 v : E)
  have hdegree : h.natDegree < 52 :=
    (chebyshevScorePolynomial_natDegree_le 26 (1 / 200) (73 / 100)).trans_lt (by decide)
  have hscore := chebyshevProjectionScore_eq_polynomial U G 26 (27 / 100) (11 / 40) v
  have hnorm : chebyshevScorePolynomial 26 (11 / 40 - 27 / 100) (1 - 27 / 100) = h := by
    dsimp only [h]
    congr 1 <;> norm_num
  dsimp only at hscore
  rw [hnorm] at hscore
  change shiftedProjectionForm G (27 / 100) V = shiftedProjectionForm G (27 / 100) v -
    ∑ j ∈ Finset.range 52, h.coeff j * inner ℝ b ((K ^ j) b)
  rw [hscore]
  congr 1
  change inner ℝ b (h.aeval K b) = _
  rw [aeval_eq_sum_range' hdegree, LinearMap.sum_apply, inner_sum]
  simp only [LinearMap.smul_apply, real_inner_smul_right]

/-- Every eliminated correction is bounded by the retained score minus the
uniform inverse-approximation budget, measured in physical quotient mass. -/
theorem chebyshevProjectionScore_sub_budget_le (n : ℕ) {θ β : ℝ}
    (hθ : 0 ≤ θ) (hgap : θ < β) (hβ : β < 1)
    (hlocal : ∀ u : U, β * ‖u‖ ^ 2 ≤ ‖G.starProjection (u : E)‖ ^ 2)
    (v : E) (orth : v ∈ Uᗮ) (u : U) :
    let V := v - (chebyshevProjectionResponse U G θ β n v : E)
    shiftedProjectionForm G θ V - chebyshevBudget n θ β * ‖v‖ ^ 2 ≤
      shiftedProjectionForm G θ ((u : E) + V) := by
  obtain ⟨w, _, _, hle, hsquare⟩ := chebyshevProjectionResponse_remainder U G n hθ hgap hβ hlocal v orth
  dsimp only
  rw [hsquare u]
  have hpos : 0 ≤ shiftedProjectionForm G θ ((u + w : U) : E) := by
    rw [← shiftedProjectionBlock_energy U G θ]
    exact (mul_nonneg (sub_nonneg.mpr hgap.le) (sq_nonneg _)).trans
      (shiftedProjectionBlock_spectral_bounds U G hlocal (u + w)).1
  linarith only [hpos, hle]

/-- The preferred degree-25 inverse response pays at most `143 / 5000`
per unit of quotient mass in any retained direction. -/
theorem preferredChebyshevProjectionScore_sub_budget_le
    (hlocal : ∀ u : U, (11 / 40 : ℝ) * ‖u‖ ^ 2 ≤ ‖G.starProjection (u : E)‖ ^ 2)
    (v : E) (orth : v ∈ Uᗮ) (u : U) :
    let V := v - (chebyshevProjectionResponse U G (27 / 100) (11 / 40) 26 v : E)
    shiftedProjectionForm G (27 / 100) V - (143 / 5000 : ℝ) * ‖v‖ ^ 2 ≤
      shiftedProjectionForm G (27 / 100) ((u : E) + V) := by
  have h := chebyshevProjectionScore_sub_budget_le U G 26
    (by norm_num : (0 : ℝ) ≤ 27 / 100) (by norm_num) (by norm_num) hlocal v orth u
  have hbudget := mul_le_mul_of_nonneg_right preferredChebyshevBudget_lt.le (sq_nonneg ‖v‖)
  exact (sub_le_sub_left hbudget _).trans h

/-- A bound on every mass-normalized retained score gives the physical floor
for this split after paying the preferred Chebyshev remainder. -/
theorem preferredChebyshevFloor_of_retained {C : Type*} [AddCommGroup C] [Module ℝ C]
    (W : Submodule ℝ E) [W.HasOrthogonalProjection] (hGW : G ≤ W) {S : Submodule ℝ E}
    (R : C →ₗ[ℝ] E) (cover : S ≤ U ⊔ R.range)
    (hlocal : ∀ u : U, (11 / 40 : ℝ) * ‖u‖ ^ 2 ≤ ‖G.starProjection (u : E)‖ ^ 2) :
    let M := massOrthogonalComplement U R
    let Y := (chebyshevProjectionResponse U G (27 / 100) (11 / 40) 26).comp M
    (∀ q, -(1 / 100 : ℝ) * ‖M q‖ ^ 2 ≤
      shiftedProjectionForm G (27 / 100) (correctedComplement U M Y q)) →
    ∀ s ∈ S, (1157 / 5000 : ℝ) * ‖s‖ ^ 2 ≤ ‖W.starProjection s‖ ^ 2 := by
  dsimp only
  intro hretained s hs
  let M := massOrthogonalComplement U R
  let Y := (chebyshevProjectionResponse U G (27 / 100) (11 / 40) 26).comp M
  have hbound (u : E) (hu : u ∈ U) (q : C) :
      -(193 / 5000 : ℝ) * ‖M q‖ ^ 2 ≤
        shiftedProjectionForm G (27 / 100) (u + correctedComplement U M Y q) := by
    have hpenalty := preferredChebyshevProjectionScore_sub_budget_le U G hlocal
      (M q) (massOrthogonalComplement_mem U R q) ⟨u, hu⟩
    change shiftedProjectionForm G (27 / 100) (correctedComplement U M Y q) -
      (143 / 5000 : ℝ) * ‖M q‖ ^ 2 ≤
        shiftedProjectionForm G (27 / 100) (u + correctedComplement U M Y q) at hpenalty
    calc
      _ = -(1 / 100 : ℝ) * ‖M q‖ ^ 2 - (143 / 5000 : ℝ) * ‖M q‖ ^ 2 := by ring
      _ ≤ _ := (sub_le_sub_right (hretained q) _).trans hpenalty
  have hfloor := floor_of_quotient_deficit G W hGW R Y cover
    (by norm_num : 0 ≤ (193 / 5000 : ℝ)) hbound hs
  convert hfloor using 1
  norm_num

end Projection

end

end Navier.HangingFaceFlux.RepairContract.FiniteComparison.TailCoupling.ConstrainedShell
