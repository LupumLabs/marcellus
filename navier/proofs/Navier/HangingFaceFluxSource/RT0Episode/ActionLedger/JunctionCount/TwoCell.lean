import Navier.HangingFaceFluxSource.RT0Episode.ActionLedger.JunctionCount.Degree
import Mathlib.Algebra.Polynomial.Roots
import Mathlib.Tactic.ComputeDegree

/-! # Two cells: the stop residual is a binary cubic in the masses

For two cells with numerators `Sᵢ = [[pᵢ, qᵢ], [qᵢ, rᵢ]]` and affine masses, `A = S₁ m₂ + S₂ m₁`
and `P = m₁ m₂`. Mass derivatives are constants: `βᵢ = ∂_y mᵢ`, `δᵢ = D_w mᵢ`. At any slope `w`,
with `σᵢ = vᵀ Sᵢ v` and `τᵢ = uᵀ Sᵢ v`, the residual numerator is the binary cubic
`c₀ m₁³ + c₁ m₁² m₂ + c₂ m₁ m₂² + c₃ m₂³` whose coefficients `twoCellCoeff` depend on the cell
data and `w` only (`twoCell_num`). For affine masses this is the polynomial `J` of the degree
count at `n = 2` (`twoCell_residualPoly`). Unless all coefficients vanish, its zeros with
`m₂ > 0` have mass ratio `m₁/m₂` in a set of at most three values (`twoCell_lines`, a statement in
mass coordinates). In the state plane a ratio `λ` cuts out the zero set of the affine function
`m₁ - λ m₂`: a line when that function is nonconstant, the empty set when it is a nonzero constant
(the ratio is not attained), the whole plane when it vanishes identically. In the last case the
mass ratio is constant on the slab, the metric is a one-cell metric, and this count does not
apply.
-/

namespace Navier.HangingFaceFluxSource.RT0Episode.ActionLedger.JunctionCount

section Algebra

variable {R : Type*} [CommRing R]

/-- The cubic coefficients from `σᵢ = vᵀSᵢv`, `τᵢ = uᵀSᵢv`, `βᵢ = ∂_y mᵢ`, `δᵢ = D_w mᵢ`. -/
def twoCellCoeff (σ₁ σ₂ τ₁ τ₂ β₁ β₂ δ₁ δ₂ : R) : Fin 4 → R :=
  ![σ₂ * (τ₂ * δ₂ - σ₂ * β₂), 2 * σ₁ * τ₂ * δ₂ - σ₂ * τ₁ * δ₂ - σ₁ * σ₂ * β₂,
    2 * σ₂ * τ₁ * δ₁ - σ₁ * τ₂ * δ₁ - σ₁ * σ₂ * β₁, σ₁ * (τ₁ * δ₁ - σ₁ * β₁)]

/-- The binary cubic `c₀ m₁³ + c₁ m₁² m₂ + c₂ m₁ m₂² + c₃ m₂³`. -/
def binaryCubic (c : Fin 4 → R) (m₁ m₂ : R) : R :=
  c 0 * m₁ ^ 3 + c 1 * m₁ ^ 2 * m₂ + c 2 * m₁ * m₂ ^ 2 + c 3 * m₂ ^ 3

/-- **N4.** The two-cell residual numerator at slope `w` is a binary cubic in `(m₁, m₂)` with
coefficients depending on `Sᵢ`, `βᵢ`, `δᵢ` and `w` only. -/
theorem twoCell_num (p₁ q₁ r₁ p₂ q₂ r₂ m₁ m₂ β₁ β₂ δ₁ δ₂ w : R) :
    residualNum (p₁ * m₂ + p₂ * m₁) (q₁ * m₂ + q₂ * m₁) (r₁ * m₂ + r₂ * m₁) (m₁ * m₂)
        (p₁ * β₂ + p₂ * β₁) (q₁ * β₂ + q₂ * β₁) (r₁ * β₂ + r₂ * β₁) (β₁ * m₂ + m₁ * β₂)
        (p₁ * δ₂ + p₂ * δ₁) (q₁ * δ₂ + q₂ * δ₁) (r₁ * δ₂ + r₂ * δ₁) (δ₁ * m₂ + m₁ * δ₂) w =
      binaryCubic (twoCellCoeff (quad p₁ q₁ r₁ w) (quad p₂ q₂ r₂ w) (cross p₁ q₁ r₁ w)
        (cross p₂ q₂ r₂ w) β₁ β₂ δ₁ δ₂) m₁ m₂ := by
  simp only [residualNum, binaryCubic, twoCellCoeff, quad, cross, Matrix.cons_val_zero,
    Matrix.cons_val_one, Matrix.cons_val_two, Matrix.cons_val_three, Matrix.head_cons,
    Matrix.tail_cons]
  ring

end Algebra

section Poly

open MvPolynomial

variable {R : Type*} [CommRing R]

/-- **N4.** For affine masses `mᵢ = αᵢ + γᵢ s + βᵢ y` the residual polynomial `J` of two cells
is the binary cubic in `(m₁, m₂)` with `βᵢ = ∂_y mᵢ` and `δᵢ = γᵢ + w βᵢ = D_w mᵢ`. -/
theorem twoCell_residualPoly (S₁₁ S₁₂ S₂₂ α γ β : Fin 2 → R) :
    residualPoly (fun i => C (α i) + C (γ i) * X 0 + C (β i) * X 1) S₁₁ S₁₂ S₂₂ =
      binaryCubic (twoCellCoeff (quad (C (S₁₁ 0)) (C (S₁₂ 0)) (C (S₂₂ 0)) (X 2))
        (quad (C (S₁₁ 1)) (C (S₁₂ 1)) (C (S₂₂ 1)) (X 2))
        (cross (C (S₁₁ 0)) (C (S₁₂ 0)) (C (S₂₂ 0)) (X 2))
        (cross (C (S₁₁ 1)) (C (S₁₂ 1)) (C (S₂₂ 1)) (X 2))
        (C (β 0)) (C (β 1)) (C (γ 0) + X 2 * C (β 0)) (C (γ 1) + X 2 * C (β 1)))
        (C (α 0) + C (γ 0) * X 0 + C (β 0) * X 1) (C (α 1) + C (γ 1) * X 0 + C (β 1) * X 1) := by
  set m : Fin 2 → MvPolynomial (Fin 3) R := fun i => C (α i) + C (γ i) * X 0 + C (β i) * X 1
    with hm
  have e0 : (Finset.univ.erase (0 : Fin 2)) = {1} := by decide
  have e1 : (Finset.univ.erase (1 : Fin 2)) = {0} := by decide
  have hE : ∀ S : Fin 2 → R, entry m S = C (S 0) * m 1 + C (S 1) * m 0 := fun S => by
    simp [entry, Fin.sum_univ_two, e0, e1]
  have hP : massProduct m = m 0 * m 1 := by simp [massProduct, Fin.prod_univ_two]
  have hy : ∀ i, pderiv 1 (m i) = C (β i) := fun i => by simp [m, pderiv_X]
  have hs : ∀ i, pderiv 0 (m i) = C (γ i) := fun i => by simp [m, pderiv_X]
  have hEy : ∀ S : Fin 2 → R, pderiv 1 (entry m S) = C (S 0) * C (β 1) + C (S 1) * C (β 0) :=
    fun S => by simp [hE, hy]
  have hEt : ∀ S : Fin 2 → R, transport (entry m S) =
      C (S 0) * (C (γ 1) + X 2 * C (β 1)) + C (S 1) * (C (γ 0) + X 2 * C (β 0)) := fun S => by
    simp only [transport, hE, map_add, Derivation.leibniz, hy, hs, pderiv_C, smul_eq_mul]
    ring
  have hPy : pderiv 1 (massProduct m) = C (β 0) * m 1 + m 0 * C (β 1) := by
    simp only [hP, Derivation.leibniz, hy, smul_eq_mul]
    ring
  have hPt : transport (massProduct m) =
      (C (γ 0) + X 2 * C (β 0)) * m 1 + m 0 * (C (γ 1) + X 2 * C (β 1)) := by
    simp only [transport, hP, Derivation.leibniz, hy, hs, smul_eq_mul]
    ring
  rw [residualPoly, hEy, hEy, hEy, hPy, hEt, hEt, hEt, hPt, hE, hE, hE, hP]
  simp only [hm]
  exact twoCell_num _ _ _ _ _ _ _ _ _ _ _ _ _

end Poly

section Ratio

open Polynomial

/-- `c₀ X³ + c₁ X² + c₂ X + c₃`: the cubic in the ratio `m₁/m₂`. -/
noncomputable def ratioCubic (c : Fin 4 → ℝ) : ℝ[X] :=
  C (c 0) * X ^ 3 + C (c 1) * X ^ 2 + C (c 2) * X + C (c 3)

theorem ratioCubic_natDegree (c : Fin 4 → ℝ) : (ratioCubic c).natDegree ≤ 3 := by
  unfold ratioCubic
  compute_degree

theorem ratioCubic_ne_zero {c : Fin 4 → ℝ} (hc : c ≠ 0) : ratioCubic c ≠ 0 := by
  intro h
  apply hc
  have h0 := congrArg (coeff · 3) h
  have h1 := congrArg (coeff · 2) h
  have h2 := congrArg (coeff · 1) h
  have h3 := congrArg (coeff · 0) h
  simp [ratioCubic, coeff_X, coeff_C, coeff_X_pow] at h0 h1 h2 h3
  funext i
  fin_cases i <;> simp [h0, h1, h2, h3]

/-- On the slab a zero of the cubic gives a root of the ratio cubic. -/
theorem binaryCubic_eq_zero {c : Fin 4 → ℝ} {m₁ m₂ : ℝ} (hm₂ : 0 < m₂)
    (h : binaryCubic c m₁ m₂ = 0) : (ratioCubic c).IsRoot (m₁ / m₂) := by
  have e : binaryCubic c m₁ m₂ = m₂ ^ 3 * (ratioCubic c).eval (m₁ / m₂) := by
    simp only [binaryCubic, ratioCubic, eval_add, eval_mul, eval_C, eval_pow, eval_X]
    field_simp
  rw [e] at h
  exact (mul_eq_zero.1 h).resolve_left (pow_ne_zero 3 hm₂.ne')

/-- **N4.** Unless all four coefficients vanish, the zeros of the cubic with `m₂ > 0` have
`m₁ = l m₂` for `l` in a set of at most three ratios (lines in mass coordinates). -/
theorem twoCell_lines {c : Fin 4 → ℝ} (hc : c ≠ 0) :
    ∃ Λ : Finset ℝ, Λ.card ≤ 3 ∧
      ∀ m₁ m₂ : ℝ, 0 < m₂ → binaryCubic c m₁ m₂ = 0 → ∃ l ∈ Λ, m₁ = l * m₂ := by
  classical
  refine ⟨(ratioCubic c).roots.toFinset, ?_, fun m₁ m₂ hm₂ h => ⟨m₁ / m₂, ?_, ?_⟩⟩
  · exact (Multiset.toFinset_card_le _).trans ((card_roots' _).trans (ratioCubic_natDegree c))
  · rw [Multiset.mem_toFinset, mem_roots (ratioCubic_ne_zero hc)]
    exact binaryCubic_eq_zero hm₂ h
  · field_simp

end Ratio

end Navier.HangingFaceFluxSource.RT0Episode.ActionLedger.JunctionCount
