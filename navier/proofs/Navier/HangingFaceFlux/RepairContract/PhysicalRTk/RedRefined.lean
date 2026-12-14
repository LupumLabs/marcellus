import Navier.HangingFaceFlux.RepairContract.PhysicalRTk.Dimensions
import Navier.HangingFaceFlux.RepairContract.PhysicalRTk.Interval

/-! Red refinement and the coarse mass projection at `k = 0`. `mass` uses the monomial moment
formula `h_x h_y / ((a+a'+1)(b+b'+1))` for the `L²` product of `XᵃYᵇ` and `Xᵃ'Yᵇ'` on one cell;
its bridge to the `TargetGap` field type is not stated. In this form the field `ξ = (0, y)` on
`C0` has native squared distance `1/3` on the five cells and `133/426` on the six rectangles. -/

namespace Navier.HangingFaceFlux.RepairContract.PhysicalRTk

open Matrix Polynomial

/-- Moment formula for the `L²` product of two padded coefficients. -/
def massEntry (M : Mesh) (k i j : ℕ) : ℚ :=
  match decodeField k i, decodeField k j with
  | (r, c, a, b), (r', c', a', b') =>
      if r = r' ∧ c = c' then M.hx r * M.hy r / ((a + a' + 1 : ℚ) * (b + b' + 1)) else 0

def massMatrix (M : Mesh) (k : ℕ) :
    Matrix (Fin (fieldSize M.rects.length k)) (Fin (fieldSize M.rects.length k)) ℚ :=
  fun i j => massEntry M k i.val j.val

/-- The bilinear form of `massEntry` on padded coefficients. -/
def mass (M : Mesh) (k : ℕ) (u v : Fin (fieldSize M.rects.length k) → ℚ) : ℚ :=
  u ⬝ᵥ (massMatrix M k *ᵥ v)

/-- `ξ = (0, y)` on `C0`, zero on the fine squares, in five-cell coordinates. -/
def xiFive : Fin (fieldSize five.rects.length 0) → ℚ := sparse _ [(5, 1)]

/-- The same field on `R00, R01`: `y = s/2` and `y = (1+s)/2`. -/
def xiSix : Fin (fieldSize six.rects.length 0) → ℚ := sparse _ [(5, 1 / 2), (12, 1 / 2), (13, 1 / 2)]

private theorem mass_expand {M : Mesh} {k : ℕ} (u v w : Fin (fieldSize M.rects.length k) → ℚ)
    (s t : ℚ) :
    mass M k (u - (s • v + t • w)) (u - (s • v + t • w)) =
      mass M k u u - s * mass M k u v - t * mass M k u w - s * mass M k v u - t * mass M k w u +
        s * s * mass M k v v + s * t * mass M k v w + t * s * mass M k w v +
        t * t * mass M k w w := by
  simp only [mass, mulVec_sub, mulVec_add, mulVec_smul, sub_dotProduct, add_dotProduct,
    smul_dotProduct, dotProduct_sub, dotProduct_add, dotProduct_smul, smul_eq_mul]
  ring

set_option maxRecDepth 100000 in
private theorem six_numbers :
    mass six 0 xiSix xiSix = 1 / 3 ∧
      mass six 0 xiSix (six0Kernel 0) = -1 / 8 ∧ mass six 0 xiSix (six0Kernel 1) = -1 / 8 ∧
      mass six 0 (six0Kernel 0) xiSix = -1 / 8 ∧ mass six 0 (six0Kernel 1) xiSix = -1 / 8 ∧
      mass six 0 (six0Kernel 0) (six0Kernel 0) = 3 / 4 ∧
      mass six 0 (six0Kernel 0) (six0Kernel 1) = 2 / 3 ∧
      mass six 0 (six0Kernel 1) (six0Kernel 0) = 2 / 3 ∧
      mass six 0 (six0Kernel 1) (six0Kernel 1) = 5 / 4 := by
  decide +kernel

set_option maxRecDepth 100000 in
private theorem five_numbers :
    mass five 0 xiFive xiFive = 1 / 3 ∧ mass five 0 xiFive (native0Kernel 0) = 0 ∧
      mass five 0 (native0Kernel 0) xiFive = 0 ∧ mass five 0 (native0Kernel 0) (native0Kernel 0) = 2 / 3 := by
  decide +kernel

/-- Kills "a red-refined six-rectangle numerator has the same native optimum as the intact coarse
cell": for `ξ = (0, y)` on `C0` at `k = 0`, the five-cell native squared minimum is `1/3` and the
red-refined one is `133/426`, attained at `-(21/142) n₁ - (3/142) n₂`. -/
theorem red_refined_optimum_lt :
    IsLeast {q | ∃ ν ∈ nativeKernel five 0, q = mass five 0 (xiFive - ν) (xiFive - ν)} (1 / 3) ∧
      IsLeast {q | ∃ ν ∈ nativeKernel six 0, q = mass six 0 (xiSix - ν) (xiSix - ν)} (133 / 426) ∧
      mass six 0 xiSix xiSix = 1 / 3 ∧ (133 / 426 : ℚ) < 1 / 3 := by
  obtain ⟨f0, f1, f2, f3⟩ := five_numbers
  obtain ⟨s0, s1, s2, s3, s4, s5, s6, s7, s8⟩ := six_numbers
  have span5 : Submodule.span ℚ (Set.range native0Kernel) = nativeKernel five 0 :=
    span_eq_ker_of_family _ native0Kernel native0_kernel native0Free native0_free dimZ_zero
  have span6 : Submodule.span ℚ (Set.range six0Kernel) = nativeKernel six 0 :=
    span_eq_ker_of_family _ six0Kernel six0_kernel six0Free six0_free dimSix_zero
  refine ⟨⟨⟨0, Submodule.zero_mem _, by rw [sub_zero, f0]⟩, ?_⟩,
    ⟨⟨(-21 / 142 : ℚ) • six0Kernel 0 + (-3 / 142 : ℚ) • six0Kernel 1, ?_, ?_⟩, ?_⟩, s0, by norm_num⟩
  · rintro q ⟨ν, hν, rfl⟩
    rw [← span5] at hν
    obtain ⟨c, rfl⟩ := Submodule.mem_span_range_iff_exists_fun ℚ |>.mp hν
    have h := mass_expand (M := five) (k := 0) xiFive (native0Kernel 0) (native0Kernel 0) (c 0) 0
    rw [zero_smul, add_zero] at h
    rw [Fin.sum_univ_one, h, f0, f1, f2, f3]
    nlinarith [sq_nonneg (c 0)]
  · have h0 := six0_kernel 0
    have h1 := six0_kernel 1
    refine Submodule.add_mem _ (Submodule.smul_mem _ _ ?_) (Submodule.smul_mem _ _ ?_)
    · exact h0
    · exact h1
  · rw [mass_expand, s0, s1, s2, s3, s4, s5, s6, s7, s8]
    norm_num
  · rintro q ⟨ν, hν, rfl⟩
    rw [← span6] at hν
    obtain ⟨c, rfl⟩ := Submodule.mem_span_range_iff_exists_fun ℚ |>.mp hν
    rw [Fin.sum_univ_two, mass_expand, s0, s1, s2, s3, s4, s5, s6, s7, s8]
    nlinarith [sq_nonneg (c 0 + 21 / 142 + 8 / 9 * (c 1 + 3 / 142)), sq_nonneg (c 1 + 3 / 142)]

set_option maxRecDepth 100000 in
/-- Against "cellwise mass projection commutes with restriction to the half faces", at `k = 0`:
the residual `(y - 1/2, 0)` is `mass`-orthogonal to the four `RT_0(C0)` monomials (indices `0, 2`
for `1, x` and `4, 5` for `1, y`), the orthogonality conditions of the projection `(1/2, 0)`;
`y - 1/4` has zero integral on `[0, 1/2]`; and `(1/2 - 1/4)²` integrates to `1/32` there. -/
theorem mass_projection_not_commute_half :
    (∀ e ∈ ([0, 2, 4, 5] : List ℕ),
      mass five 0 (sparse _ [(1, 1), (0, -1 / 2)]) (sparse _ [(e, 1)]) = 0) ∧
      integral 0 (1 / 2) (X - C (1 / 4)) = 0 ∧
      integral 0 (1 / 2) (C (((1 : ℚ) / 2 - 1 / 4) ^ 2)) = 1 / 32 := by
  refine ⟨by decide +kernel, ?_, ?_⟩
  · simp only [integral, Navier.Semantics.FreeSurfacePolynomialDenotation.forwardRat_sub,
      Navier.Semantics.FreeSurfacePolynomialDenotation.forwardRat_C, ← monomial_one_one_eq_X,
      Navier.Semantics.FreeSurfacePolynomialDenotation.forwardRat_monomial, eval_sub,
      eval_monomial]
    norm_num
  · simp only [integral, Navier.Semantics.FreeSurfacePolynomialDenotation.forwardRat_C,
      eval_monomial]
    norm_num

end Navier.HangingFaceFlux.RepairContract.PhysicalRTk
