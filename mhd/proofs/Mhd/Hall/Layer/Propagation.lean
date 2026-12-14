import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.InnerProductSpace.Symmetric

/-!
# Stability of Hall evolution in a common mass norm

The generator is orthogonal to the state in the real inner product. For midpoint evolution the
corresponding test vector is the sum of the two endpoint states.
-/

namespace Mhd.HallLayer.Propagation

open scoped InnerProductSpace

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]

/-- Continuous evolution at signed guide strength `g`. -/
def Flow (A : E →ₗ[ℂ] E) (g : ℝ) (u : ℝ → E) : Prop :=
  ∀ t, HasDerivAt u ((Complex.I * (g : ℂ)) • A (u t)) t

/-- Each signed midpoint increment includes the guide strength. -/
def Schedule (A : E →ₗ[ℂ] E) (d : ℕ → ℝ) (u : ℕ → E) : Prop :=
  ∀ n, u (n + 1) - u n = (Complex.I * (d n : ℂ)) • A ((2 : ℂ)⁻¹ • (u (n + 1) + u n))

/-- Midpoint evolution with signed guide strength times step size `d`. -/
def Steps (A : E →ₗ[ℂ] E) (d : ℝ) (u : ℕ → E) : Prop :=
  Schedule A (fun _ ↦ d) u

attribute [local instance] InnerProductSpace.complexToReal

variable {A : E →ₗ[ℂ] E} {g d T C : ℝ}

private theorem generator_orthogonal (hA : A.IsSymmetric) (g : ℝ) (x : E) :
    ⟪x, (Complex.I * (g : ℂ)) • A x⟫_ℝ = 0 := by
  change (⟪x, (Complex.I * (g : ℂ)) • A x⟫_ℂ).re = 0
  have him : (⟪x, A x⟫_ℂ).im = 0 := hA.im_inner_self_apply x
  simp [inner_smul_right, Complex.mul_re, Complex.mul_im, him]

theorem Flow.norm_eq {u : ℝ → E} (hu : Flow A g u) (hA : A.IsSymmetric) (t : ℝ) :
    ‖u t‖ = ‖u 0‖ := by
  have h (s : ℝ) : HasDerivAt (fun x ↦ ‖u x‖ ^ 2) 0 s := by
    simpa only [generator_orthogonal hA, mul_zero] using (hu s).norm_sq
  exact (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
    (is_const_of_deriv_eq_zero (fun x ↦ (h x).differentiableAt) (fun x ↦ (h x).deriv) t 0)

/-- A bounded residual accumulates at most linearly in elapsed time. -/
theorem flow_bound {z r : ℝ → E} (hA : A.IsSymmetric)
    (hz : ∀ t, HasDerivAt z ((Complex.I * (g : ℂ)) • A (z t) + r t) t)
    (hr : ∀ t, ‖r t‖ ≤ C) (hT : 0 ≤ T) :
    ‖z T‖ ≤ ‖z 0‖ + T * C := by
  refine le_of_forall_pos_le_add fun ε hε ↦ ?_
  -- Smooth the norm at zero before applying the mean value theorem.
  let f (t : ℝ) := Real.sqrt (‖z t‖ ^ 2 + ε ^ 2)
  have hle (t : ℝ) : ‖z t‖ ≤ f t := Real.le_sqrt_of_sq_le (le_add_of_nonneg_right (sq_nonneg _))
  have hf (t : ℝ) : HasDerivAt f (2 * ⟪z t, r t⟫_ℝ / (2 * f t)) t := by
    have h := (hz t).norm_sq
    rw [inner_add_right, generator_orthogonal hA, zero_add] at h
    exact (h.add_const (ε ^ 2)).sqrt (by dsimp; positivity)
  have hbound (t : ℝ) : deriv f t ≤ C := by
    rw [(hf t).deriv, div_le_iff₀ (by unfold f; positivity)]
    have hp := mul_le_mul (hle t) (hr t) (norm_nonneg _) ((norm_nonneg _).trans (hle t))
    linarith [real_inner_le_norm (z t) (r t)]
  have h0 : f 0 ≤ ‖z 0‖ + ε :=
    Real.sqrt_le_iff.mpr ⟨by positivity, by nlinarith [norm_nonneg (z 0)]⟩
  have h := image_sub_le_mul_sub_of_deriv_le (fun t ↦ (hf t).differentiableAt) hbound hT
  linarith [hle T]

theorem midpoint_orthogonal (hA : A.IsSymmetric) (d : ℝ) (x : E) :
    ⟪x, (Complex.I * (d : ℂ)) • A ((2 : ℂ)⁻¹ • x)⟫_ℝ = 0 := by
  rw [map_smul, smul_smul, mul_assoc]
  simpa only [div_eq_mul_inv, Complex.ofReal_mul, Complex.ofReal_inv, Complex.ofReal_ofNat]
    using generator_orthogonal hA (d / 2) x

theorem Schedule.norm_eq {u : ℕ → E} {d : ℕ → ℝ} (hu : Schedule A d u)
    (hA : A.IsSymmetric) (n : ℕ) :
    ‖u n‖ = ‖u 0‖ := by
  induction n with
  | zero => rfl
  | succ n ih =>
    refine Eq.trans ((real_inner_add_sub_eq_zero_iff _ _).mp ?_) ih
    rw [hu n, midpoint_orthogonal hA]

theorem Steps.norm_eq {u : ℕ → E} (hu : Steps A d u) (hA : A.IsSymmetric) (n : ℕ) :
    ‖u n‖ = ‖u 0‖ :=
  Schedule.norm_eq hu hA n

theorem step_bound {x y r : E} (hA : A.IsSymmetric)
    (h : y - x = (Complex.I * (d : ℂ)) • A ((2 : ℂ)⁻¹ • (y + x)) + r) :
    ‖y‖ ≤ ‖x‖ + ‖r‖ := by
  have he : (‖y‖ - ‖x‖) * (‖y‖ + ‖x‖) = ⟪y + x, r⟫_ℝ := by
    calc
      _ = ⟪y + x, y - x⟫_ℝ := by
        rw [inner_add_left, inner_sub_right, inner_sub_right, real_inner_comm x y,
          real_inner_self_eq_norm_sq, real_inner_self_eq_norm_sq]
        ring
      _ = _ := by rw [h, inner_add_right, midpoint_orthogonal hA, zero_add]
  rcases (norm_nonneg y).eq_or_lt with hy | hy
  · exact hy ▸ add_nonneg (norm_nonneg _) (norm_nonneg _)
  apply sub_le_iff_le_add'.mp
  apply le_of_mul_le_mul_right _ (add_pos_of_pos_of_nonneg hy (norm_nonneg x))
  rw [he, mul_comm ‖r‖]
  exact (real_inner_le_norm _ _).trans (mul_le_mul_of_nonneg_right (norm_add_le _ _) (norm_nonneg _))

/-- Only steps before `n` contribute to the endpoint error. -/
theorem steps_sum_bound {z r : ℕ → E} {d : ℕ → ℝ} {n : ℕ} (hA : A.IsSymmetric)
    (hz : ∀ j < n, z (j + 1) - z j =
      (Complex.I * (d j : ℂ)) • A ((2 : ℂ)⁻¹ • (z (j + 1) + z j)) + r j) :
    ‖z n‖ ≤ ‖z 0‖ + ∑ j ∈ Finset.range n, ‖r j‖ := by
  rw [← sub_le_iff_le_add', ← Finset.sum_range_sub (fun j ↦ ‖z j‖)]
  exact Finset.sum_le_sum fun j hj ↦
    sub_le_iff_le_add'.mpr (step_bound hA (hz j (Finset.mem_range.mp hj)))

/-- A defect per unit increment is charged against total absolute time. -/
theorem schedule_bound {z r : ℕ → E} {d : ℕ → ℝ} (hA : A.IsSymmetric)
    (hz : ∀ j, z (j + 1) - z j =
      (Complex.I * (d j : ℂ)) • A ((2 : ℂ)⁻¹ • (z (j + 1) + z j)) + r j)
    (hr : ∀ j, ‖r j‖ ≤ |d j| * C) (n : ℕ) :
    ‖z n‖ ≤ ‖z 0‖ + (∑ j ∈ Finset.range n, |d j|) * C := by
  rw [Finset.sum_mul]
  exact (steps_sum_bound (n := n) hA fun j _ ↦ hz j).trans
    (add_le_add le_rfl (Finset.sum_le_sum fun j _ ↦ hr j))

/-- Each midpoint step contributes at most the norm of its residual. -/
theorem steps_bound {z r : ℕ → E} (hA : A.IsSymmetric)
    (hz : ∀ n, z (n + 1) - z n =
      (Complex.I * (d : ℂ)) • A ((2 : ℂ)⁻¹ • (z (n + 1) + z n)) + r n)
    (hr : ∀ n, ‖r n‖ ≤ C) (m : ℕ) :
    ‖z m‖ ≤ ‖z 0‖ + m * C := by
  refine (steps_sum_bound (d := fun _ ↦ d) (n := m) hA fun j _ ↦ hz j).trans ?_
  simpa using add_le_add (le_refl ‖z 0‖) (Finset.sum_le_sum (s := Finset.range m) fun j _ ↦ hr j)

end Mhd.HallLayer.Propagation
