import Mhd.Bridges.HallLayer.CellReadout

/-! Midpoint defects and restart jumps in the full cell mass norm. -/

noncomputable section

namespace Mhd.LayerCertificate.Moments.Inexact

open Mhd.HallLayer.Propagation Finset

variable {N : ℕ} {ε : ℝ}

/-- The physical norm of a cell array, without centering its mean. -/
def mass (ε : ℝ) (f : Fin N → ℂ) : ℝ :=
  √(ε * ∑ i, ‖f i‖ ^ 2)

theorem mass_nonneg (ε : ℝ) (f : Fin N → ℂ) : 0 ≤ mass ε f :=
  Real.sqrt_nonneg _

@[simp] theorem mass_zero (ε : ℝ) : mass (N := N) ε 0 = 0 := by
  simp [mass]

theorem mass_sq (width : 0 < ε) (f : Fin N → ℂ) :
    mass ε f ^ 2 = ε * ∑ i, ‖f i‖ ^ 2 :=
  Real.sq_sqrt (by positivity)

theorem mass_triangle (width : 0 < ε) (f g h : Fin N → ℂ) :
    mass ε (f - h) ≤ mass ε (g - h) + mass ε (f - g) := by
  let v (a : Fin N → ℂ) : EuclideanSpace ℂ (Fin N) := WithLp.toLp 2 a
  have eq (a b : Fin N → ℂ) : mass ε (a - b) = √ε * ‖v a - v b‖ := by
    rw [mass, Real.sqrt_mul width.le, EuclideanSpace.norm_eq]
    rfl
  rw [eq, eq, eq, add_comm, ← mul_add]
  exact mul_le_mul_of_nonneg_left (norm_sub_le_norm_sub_add_norm_sub _ _ _) (Real.sqrt_nonneg _)

variable (width : 0 < ε) (A : zeroMean N →ₗ[ℂ] zeroMean N)

theorem mass_values (z : zeroMean N) (m : ℂ) :
    mass ε (values width z m) = √(‖z‖ ^ 2 + ε * N * ‖m‖ ^ 2) := by
  simpa [mass, values] using congrArg Real.sqrt (values_mass width z 0 m)

theorem mass_sub (x y : zeroMean N) (p q : ℂ) :
    mass ε (values width y q - values width x p) =
      √(‖y - x‖ ^ 2 + ε * N * ‖q - p‖ ^ 2) := by
  rw [← mass_values width]
  congr 1
  funext i
  rw [Pi.sub_apply, values, values, values, map_sub, add_sub_add_comm]

def residual (A : zeroMean N →ₗ[ℂ] zeroMean N) (d : ℝ) (x y : zeroMean N) : zeroMean N :=
  y - x - (Complex.I * (d : ℂ)) • A ((2 : ℂ)⁻¹ • (y + x))

/-- Residual of the undivided equation, also defined for zero increments. -/
def defect (width : 0 < ε) (A : zeroMean N →ₗ[ℂ] zeroMean N) (d : ℝ)
    (x y : zeroMean N) (p q : ℂ) : ℝ :=
  mass ε (values width (residual A d x y) (q - p))

theorem defect_eq (d : ℝ) (x y : zeroMean N) (p q : ℂ) :
    defect width A d x y p q = mass ε (fun i ↦ values width y q i - values width x p i -
      (Complex.I * (d : ℂ)) * (massFrame N width).density i.val (A ((2 : ℂ)⁻¹ • (y + x)))) := by
  unfold defect
  congr 1
  funext i
  simp only [residual, values, map_sub, map_smul, smul_eq_mul]
  abel

theorem defect_sq (d : ℝ) (x y : zeroMean N) (p q : ℂ) :
    defect width A d x y p q ^ 2 = ‖residual A d x y‖ ^ 2 + ε * N * ‖q - p‖ ^ 2 := by
  rw [defect, mass_values, Real.sq_sqrt (by positivity)]

private theorem pair_le {a b c x y z w : ℝ} (hw : 0 ≤ w) (ha : 0 ≤ a) (hx : 0 ≤ x)
    (hab : a ≤ b + c) (hxy : x ≤ y + z) :
    √(a ^ 2 + w * x ^ 2) ≤ √(b ^ 2 + w * y ^ 2) + √(c ^ 2 + w * z ^ 2) := by
  have t := norm_add_le (⟨b, √w * y⟩ : ℂ) ⟨c, √w * z⟩
  simp only [Complex.norm_eq_sqrt_sq_add_sq, Complex.add_re, Complex.add_im,
    ← mul_add, mul_pow, Real.sq_sqrt hw] at t
  exact (Real.sqrt_le_sqrt (add_le_add (pow_le_pow_left₀ ha hab 2)
    (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hx hxy 2) hw))).trans t

variable {A} {d : ℕ → ℝ} {w : ℕ → zeroMean N}

/-- The mean increment enters in quadrature with the projected residual. -/
theorem step_le (hA : LinearMap.IsSymmetric (𝕜 := ℂ) (E := ↥(zeroMean N)) A)
    (hw : Schedule A d w) (j : ℕ)
    (x y : zeroMean N) (p q m : ℂ) :
    mass ε (values width y q - values width (w (j + 1)) m) ≤
      mass ε (values width x p - values width (w j) m) + defect width A (d j) x y p q := by
  rw [mass_sub, mass_sub, defect, mass_values]
  refine pair_le (by positivity) (norm_nonneg _) (norm_nonneg _) ?_
    (by rw [add_comm]; exact norm_sub_le_norm_sub_add_norm_sub _ _ _)
  apply step_bound (d := d j) hA
  rw [sub_sub_sub_comm, hw j, sub_add_sub_comm, smul_sub, map_sub, smul_sub, residual]
  abel

/-- The input x j may differ from the stored state z j. Each such jump is
charged before the step, including when its only change is a constant. -/
theorem prefix_le (hA : LinearMap.IsSymmetric (𝕜 := ℂ) (E := ↥(zeroMean N)) A)
    (hw : Schedule A d w) (m : ℂ)
    (z x : ℕ → zeroMean N) (q p : ℕ → ℂ) (n : ℕ) :
    mass ε (values width (z n) (q n) - values width (w n) m) ≤
      mass ε (values width (z 0) (q 0) - values width (w 0) m) +
      ∑ j ∈ range n, (mass ε (values width (x j) (p j) - values width (z j) (q j)) +
        defect width A (d j) (x j) (z (j + 1)) (p j) (q (j + 1))) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [sum_range_succ, ← add_assoc, ← add_assoc]
    exact (step_le width hA hw n _ _ _ _ _).trans
      (add_le_add ((mass_triangle width _ _ _).trans (add_le_add ih le_rfl)) le_rfl)

end Mhd.LayerCertificate.Moments.Inexact
