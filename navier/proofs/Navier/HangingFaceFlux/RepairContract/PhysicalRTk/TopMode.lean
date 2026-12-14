import Navier.HangingFaceFlux.RepairContract.PhysicalRTk.Legendre
import Navier.HangingFaceFlux.RepairContract.PhysicalRTk.Dimensions

/-! Top transverse modes, for every order `k`.
`topMode_load_zero` is the strip statement over ℝ: `P_{k+1}(1-2x)` does no work against `∂ₓ` of
any `Σ_{a ≤ k+1} xᵃ vₐ(y)`. In the padded coefficient model of `Dimensions.lean`,
`increment_one_kernel_ne` places the field `(P_{k+1}(1-2x), 0)` on `C0`, zero on the fine squares,
in `V_k`, outside `nativeKernel five k`, and in the zero-work space of every six-rectangle
`Q_{k+1,k+1}` test matrix. Work is the monomial moment formula `pairEntry`. -/

namespace Navier.HangingFaceFlux.RepairContract.PhysicalRTk

open Polynomial
open Navier.Semantics.FreeSurfacePolynomial (moment)

noncomputable section

/-- The top-mode profile `P_{k+1}(1-2x)` as a real function. -/
def topModeProfile (k : ℕ) (x : ℝ) : ℝ := ((legendre (k + 1)).map (algebraMap ℚ ℝ)).eval x

/-- Zero work of the top mode against `v(x,y) = Σ_{a ≤ k+1} xᵃ vₐ(y)` on any strip `[c,d]` of `C0`:
`∫_c^d ∫_0^1 P_{k+1}(1-2x) ∂ₓv dx dy = 0`. The `vₐ` are arbitrary, so the strips may carry
independent `y` pieces. -/
theorem topMode_load_zero (k : ℕ) (v : Fin (k + 2) → ℝ → ℝ) (c d : ℝ) :
    ∫ y in c..d, ∫ x in (0 : ℝ)..1,
      topModeProfile k x * ∑ a : Fin (k + 2), (a.val : ℝ) * x ^ (a.val - 1) * v a y = 0 := by
  have inner (y : ℝ) : ∫ x in (0 : ℝ)..1,
      topModeProfile k x * ∑ a : Fin (k + 2), (a.val : ℝ) * x ^ (a.val - 1) * v a y = 0 := by
    have hcont (a : Fin (k + 2)) : Continuous fun x : ℝ =>
        ((a.val : ℝ) * v a y) * (topModeProfile k x * x ^ (a.val - 1)) := by
      unfold topModeProfile
      fun_prop
    have hrw : (fun x : ℝ => topModeProfile k x *
        ∑ a : Fin (k + 2), (a.val : ℝ) * x ^ (a.val - 1) * v a y) =
        fun x => ∑ a : Fin (k + 2), ((a.val : ℝ) * v a y) * (topModeProfile k x * x ^ (a.val - 1)) := by
      funext x
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro a _
      ring
    rw [hrw, intervalIntegral.integral_finsetSum (fun a _ => (hcont a).intervalIntegrable _ _)]
    apply Finset.sum_eq_zero
    intro a _
    rw [intervalIntegral.integral_const_mul]
    by_cases ha : a.val = 0
    · rw [ha]
      simp
    · rw [show (∫ x in (0 : ℝ)..1, topModeProfile k x * x ^ (a.val - 1)) = 0 from
        shiftedLegendre_orthogonal_real (k + 1) (a.val - 1) (by omega), mul_zero]
  simp_rw [inner]
  simp

/-- Univariate facts of the profile `P_{k+1}(1-2x)`: degree `k+1`, nonzero derivative, value `1`
at `x = 0`. -/
theorem topMode_not_kernel (k : ℕ) :
    (legendre (k + 1)).natDegree = k + 1 ∧ derivative (legendre (k + 1)) ≠ 0 ∧
      (legendre (k + 1)).eval 0 = 1 := by
  refine ⟨natDegree_legendre _, ?_, ?_⟩
  · rw [Ne, derivative_eq_zero, natDegree_legendre]
    omega
  · rw [← coeff_zero_eq_eval_zero, legendre, coeff_map, coeff_shiftedLegendre]
    simp

/-- Against "the common scalar kernel of the two component projections is only the constants",
for every `k`: `P_{k+1}` is nonconstant, and for every `RT_k` monomial one of the two
one-dimensional moment factors of its pairing with `∇(P_{k+1}(1-2x) P_{k+1}(1-2y))` vanishes.
The product rule for tensor pairings on the cell is not stated here. -/
theorem component_kernel_not_constants (k : ℕ) :
    (legendre (k + 1)).natDegree ≠ 0 ∧
      (∀ a b : ℕ, b ≤ k →
        moment (derivative (legendre (k + 1)) * X ^ a) * moment (legendre (k + 1) * X ^ b) = 0) ∧
      (∀ a b : ℕ, a ≤ k →
        moment (legendre (k + 1) * X ^ a) * moment (derivative (legendre (k + 1)) * X ^ b) = 0) := by
  refine ⟨by rw [natDegree_legendre]; omega, ?_, ?_⟩
  · intro a b hb
    rw [shiftedLegendre_orthogonal (k + 1) (X ^ b) (by rw [natDegree_X_pow]; omega), mul_zero]
  · intro a b ha
    rw [shiftedLegendre_orthogonal (k + 1) (X ^ a) (by rw [natDegree_X_pow]; omega), zero_mul]

end

section Patch

open Matrix

/-- Padded index of the coarse coefficient `(C0, first component, xᵃ y⁰)`. -/
def topIndex (k : ℕ) (a : Fin (k + 2)) : Fin (fieldSize five.rects.length k) :=
  ⟨a.val * (k + 2), by
    have ha := a.isLt
    change a.val * (k + 2) < 5 * 2 * (k + 2) * (k + 2)
    nlinarith⟩

theorem decodeField_topIndex (k : ℕ) (a : Fin (k + 2)) :
    decodeField k (topIndex k a).val = (0, 0, a.val, 0) := by
  have ha := a.isLt
  have h1 : a.val * (k + 2) / (2 * (k + 2) * (k + 2)) = 0 := Nat.div_eq_of_lt (by nlinarith)
  have h2 : a.val * (k + 2) / ((k + 2) * (k + 2)) = 0 := Nat.div_eq_of_lt (by nlinarith)
  simp only [decodeField, topIndex, h1, h2, Nat.zero_mod, Nat.mul_div_cancel _ (by omega : 0 < k + 2),
    Nat.mod_eq_of_lt ha, Nat.mul_mod_left]

/-- The padded top mode: `(P_{k+1}(1-2x), 0)` on `C0`, zero on the four fine squares. -/
def topModeField (k : ℕ) : Fin (fieldSize five.rects.length k) → ℚ :=
  ∑ a : Fin (k + 2), legendreCoeff (k + 1) a • Pi.single (topIndex k a) 1

theorem mulVec_topModeField {ρ : Type*} (k : ℕ) (C : Matrix ρ (Fin (fieldSize five.rects.length k)) ℚ)
    (i : ρ) : (C *ᵥ topModeField k) i = ∑ a, legendreCoeff (k + 1) a * C i (topIndex k a) := by
  classical
  simp only [topModeField, mulVec, dotProduct, Finset.sum_apply, Pi.smul_apply, smul_eq_mul,
    Finset.mul_sum]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro a _
  rw [Finset.sum_eq_single (topIndex k a)]
  · simp only [Pi.single_eq_same, mul_one]
    ring
  · intro j _ hj
    rw [Pi.single_eq_of_ne hj]
    ring
  · simp

private theorem padRows_cases {m k : ℕ} {row : Row} (h : row ∈ padRows m k) :
    (∃ r a, row = Row.pad r 0 a (k + 1)) ∨ ∃ r b, row = Row.pad r 1 (k + 1) b := by
  simp only [padRows, List.mem_flatMap, List.mem_append, List.mem_map, List.mem_range] at h
  obtain ⟨r, _, ⟨a, _, rfl⟩ | ⟨b, _, rfl⟩⟩ := h
  · exact Or.inl ⟨r, a, rfl⟩
  · exact Or.inr ⟨r, b, rfl⟩

/-- The padded top mode lies in `rtSpace five k`: its padding coordinates vanish. -/
theorem topModeField_mem_rtSpace (k : ℕ) : topModeField k ∈ rtSpace five k := by
  rw [LinearMap.mem_ker, Matrix.mulVecLin_apply]
  funext i
  rw [mulVec_topModeField, Pi.zero_apply]
  apply Finset.sum_eq_zero
  intro a _
  have hrow := padRows_cases (List.get_mem (padRows five.rects.length k) i)
  simp only [rowMatrix, decodeField_topIndex]
  rcases hrow with ⟨r, a', hr⟩ | ⟨r, b, hr⟩ <;> rw [hr] <;> simp [Row.entry]

private theorem pair_top_sum (k ρ e d : ℕ) (he : e < k + 2) :
    ∑ a : Fin (k + 2), legendreCoeff (k + 1) a * pairEntry 0 0 a.val 0 ρ e d = 0 := by
  simp only [pairEntry, zero_add, Finset.sum_range_one, Nat.choose_self, Nat.cast_one, pow_zero,
    Nat.sub_self, one_mul, if_true, Nat.cast_zero]
  by_cases hρ : owner ρ = 0
  · simp only [hρ, if_true]
    rcases Nat.eq_zero_or_pos e with he0 | hepos
    · simp [he0]
    · obtain ⟨e', rfl⟩ : ∃ e', e = e' + 1 := ⟨e - 1, by omega⟩
      simp only [show 1 ≤ e' + 1 by omega, if_true]
      have horth := shiftedLegendre_orthogonal (k + 1) (X ^ e') (by rw [natDegree_X_pow]; omega)
      rw [legendre_eq_dense, Navier.FreeSurface.PiecewisePolynomial.dense_weighted_moment] at horth
      have hsum : ∑ a : Fin (k + 2), legendreCoeff (k + 1) a *
          (six.hy ρ * ((e' + 1 : ℕ) : ℚ) / (((a.val : ℚ) + ((e' + 1 : ℕ) : ℚ)) * ((d : ℚ) + 1))) =
          six.hy ρ * ((e' + 1 : ℕ) : ℚ) / ((d : ℚ) + 1) *
            ∑ a : Fin (k + 2), legendreCoeff (k + 1) a / ((a.val : ℚ) + e' + 1) := by
        rw [Finset.mul_sum]
        apply Finset.sum_congr rfl
        intro a _
        push_cast
        have h1 : ((a.val : ℚ) + (e' + 1)) ≠ 0 := by positivity
        have h2 : ((d : ℚ) + 1) ≠ 0 := by positivity
        field_simp
        ring
      rw [hsum, horth, mul_zero]
  · simp [hρ]

/-- Zero work of the top mode against every broken `Q_{k+1,k+1}` monomial on the six
rectangles, for every `k`. Each entry is `0` or a multiple of `∫₀¹ P_{k+1}(1-2x) x^{e-1} dx`
with `e ≤ k+1`. -/
theorem topModeField_pair_zero (k : ℕ) : pairMatrix k (k + 1) *ᵥ topModeField k = 0 := by
  funext s
  rw [mulVec_topModeField, Pi.zero_apply]
  simp only [pairMatrix, decodeField_topIndex, decodeScalar]
  exact pair_top_sum k _ _ _ (Nat.mod_lt _ (by omega))

/-- The padded top mode is not in `nativeKernel five k`, for every `k`: its west exterior normal
row `Row.normal 0 .west 0` has value `P_{k+1}(1-2·0) = 1`. -/
theorem topModeField_not_native (k : ℕ) : topModeField k ∉ nativeKernel five k := by
  intro h
  rw [nativeKernel, padded, ker_fromRows] at h
  have h2 := (Submodule.mem_inf.mp h).2
  rw [LinearMap.mem_ker, Matrix.mulVecLin_apply] at h2
  have hmem : Row.normal 0 .west 0 ∈ nativeRows five k := by
    unfold nativeRows
    apply List.mem_append_right
    simp only [normalRows, List.mem_flatMap, List.mem_map, List.mem_range]
    exact ⟨(0, .west), by simp [five], 0, by omega, rfl⟩
  obtain ⟨i, hi⟩ := List.mem_iff_get.mp hmem
  have hz := congrFun h2 i
  rw [mulVec_topModeField, Pi.zero_apply] at hz
  simp only [rowMatrix, decodeField_topIndex, hi, Row.entry] at hz
  rw [Finset.sum_eq_single (0 : Fin (k + 2))] at hz
  · simp [legendreCoeff] at hz
  · intro a _ ha
    have : a.val ≠ 0 := fun h0 => ha (Fin.ext h0)
    simp [this]
  · simp

/-- Against "ker P_B|V_k = Z_k already at increment s = 1", for every `k`, in the coefficient
model: the padded top mode is outside `nativeKernel five k` and lies in the zero-work space
`invisible k (k+1) n T` of every test matrix `T` of six-rectangle `Q_{k+1,k+1}` coefficients,
in particular of a basis of `T_{k+1}`. -/
theorem increment_one_kernel_ne (k : ℕ) :
    topModeField k ∉ nativeKernel five k ∧
      ∀ (n : ℕ) (T : Matrix (Fin n) (Fin (scalarSize 6 (k + 1))) ℚ),
        topModeField k ∈ invisible k (k + 1) n T := by
  refine ⟨topModeField_not_native k, fun n T => ?_⟩
  rw [invisible, ker_fromRows, Submodule.mem_inf]
  refine ⟨topModeField_mem_rtSpace k, ?_⟩
  rw [LinearMap.mem_ker, Matrix.mulVecLin_apply, ← Matrix.mulVec_mulVec, topModeField_pair_zero,
    Matrix.mulVec_zero]

end Patch

end Navier.HangingFaceFlux.RepairContract.PhysicalRTk
