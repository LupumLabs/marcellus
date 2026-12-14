import Mathlib.Analysis.InnerProductSpace.Projection.Reflection
import Navier.HangingFaceFlux.RepairContract.FiniteComparison.TailCoupling.EventualRefutation

/-! Conditional recovery from a projected weak lift. The finite native inclusions and ambient
weak membership imply quotient membership. A local pairing and two tail bounds control recovery
once the finite and model projectors are identified. -/

namespace Navier.HangingFaceFlux.RepairContract.FiniteComparison.TailCoupling

noncomputable section

open Submodule

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- A projected ambient weak field already satisfies finite native orthogonality. -/
theorem projected_weak_mem_native_quotient
    {V N Z : Submodule ℝ E} [V.HasOrthogonalProjection]
    (hNV : N ≤ V) (hNZ : N ≤ Z) {w : E} (hw : w ∈ Zᗮ) :
    V.starProjection w ∈ V ⊓ Nᗮ := by
  refine ⟨V.starProjection_apply_mem w, (N.mem_orthogonal _).mpr ?_⟩
  intro n hn
  rw [← V.inner_starProjection_left_eq_right,
    V.starProjection_eq_self_iff.mpr (hNV hn)]
  exact (Z.mem_orthogonal _).mp hw n (hNZ hn)

private theorem projection_square_pairing (V : Submodule ℝ E) [V.HasOrthogonalProjection]
    (x : E) : ‖V.starProjection x‖ ^ 2 = inner ℝ (V.starProjection x) x := by
  rw [← real_inner_self_eq_norm_sq, inner_projection_projection]

/-- Two real projection pairings give the full ambient squared error. -/
theorem projection_difference_square_pairing (V W : Submodule ℝ E)
    [V.HasOrthogonalProjection] [W.HasOrthogonalProjection] (w : E) :
    ‖V.starProjection w - W.starProjection w‖ ^ 2 =
      inner ℝ (V.starProjection w - W.starProjection w) (w - (2 : ℝ) • W.starProjection w) := by
  rw [norm_sub_sq_real, inner_sub_left, inner_sub_right, inner_sub_right]
  simp only [real_inner_smul_right, real_inner_self_eq_norm_sq,
    ← projection_square_pairing V w, ← projection_square_pairing W w]
  ring

/-- The difference of two orthogonal projections is a contraction. -/
theorem projection_difference_norm_le (V W : Submodule ℝ E)
    [V.HasOrthogonalProjection] [W.HasOrthogonalProjection] (x : E) :
    ‖V.starProjection x - W.starProjection x‖ ≤ ‖x‖ := by
  let a := V.starProjection (x - W.starProjection x)
  let b := W.starProjection x - V.starProjection (W.starProjection x)
  have ha : a ∈ V := V.starProjection_apply_mem _
  have hb : b ∈ Vᗮ := V.sub_starProjection_mem_orthogonal _
  have hab := (V.mem_orthogonal b).mp hb a ha
  have hsplit : V.starProjection x - W.starProjection x = a - b := by
    simp only [a, b, map_sub]
    abel
  have h1 : ‖a‖ ^ 2 ≤ ‖x - W.starProjection x‖ ^ 2 :=
    pow_le_pow_left₀ (norm_nonneg _) (V.norm_starProjection_apply_le _) _
  have h2 : ‖b‖ ^ 2 ≤ ‖W.starProjection x‖ ^ 2 := by
    change ‖W.starProjection x - V.starProjection (W.starProjection x)‖ ^ 2 ≤ _
    rw [← Submodule.starProjection_orthogonal_val]
    exact pow_le_pow_left₀ (norm_nonneg _) (Vᗮ.norm_starProjection_apply_le _) _
  apply (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
  have hw := W.norm_sq_eq_add_norm_sq_starProjection x
  rw [Submodule.starProjection_orthogonal_val] at hw
  rw [hsplit, norm_sub_sq_real, hab, mul_zero, sub_zero, hw]
  exact (add_le_add h1 h2).trans_eq (add_comm _ _)

/-- A local pairing and the two discarded tails bound the full projection error. -/
theorem projection_difference_square_le_of_local_pairing (V W : Submodule ℝ E)
    [V.HasOrthogonalProjection] [W.HasOrthogonalProjection] (w g b : E) {ε : ℝ}
    (hlocal : inner ℝ (V.starProjection g - W.starProjection g) b ≤ ε) :
    ‖V.starProjection w - W.starProjection w‖ ^ 2 ≤
      ε + ‖w - g‖ * ‖w - (2 : ℝ) • W.starProjection w‖ +
        ‖g‖ * ‖w - (2 : ℝ) • W.starProjection w - b‖ := by
  let D := V.starProjection - W.starProjection
  let a := w - (2 : ℝ) • W.starProjection w
  have hsplit : inner ℝ (D w) a =
      inner ℝ (D (w - g)) a + inner ℝ (D g) (a - b) + inner ℝ (D g) b := by
    simp only [map_sub, inner_sub_left, inner_sub_right]
    ring
  rw [projection_difference_square_pairing]
  change inner ℝ (D w) a ≤ ε + ‖w - g‖ * ‖a‖ + ‖g‖ * ‖a - b‖
  rw [hsplit]
  have hfirst := (real_inner_le_norm (D (w - g)) a).trans <|
    mul_le_mul_of_nonneg_right (projection_difference_norm_le V W (w - g)) (norm_nonneg a)
  have hsecond := (real_inner_le_norm (D g) (a - b)).trans <|
    mul_le_mul_of_nonneg_right (projection_difference_norm_le V W g) (norm_nonneg (a - b))
  change inner ℝ (D g) b ≤ ε at hlocal
  linarith [hfirst, hsecond, hlocal]

private theorem dyadic_ratio_lt {a : ℝ} {b p q : ℕ} (ha : a < (2 : ℝ) ^ b)
    (hscale : b + p + 28 ≤ q) : a * (2 : ℝ) ^ p / (2 : ℝ) ^ q < 1 / (2 : ℝ) ^ 28 := by
  apply (div_lt_div_iff₀ (by positivity) (by positivity)).2
  calc
    _ < (2 : ℝ) ^ b * (2 : ℝ) ^ p * (2 : ℝ) ^ 28 := by gcongr
    _ = (2 : ℝ) ^ (b + p + 28) := by rw [pow_add, pow_add]
    _ ≤ _ := by
      rw [one_mul]
      exact pow_le_pow_right₀ (by norm_num) hscale

/-- For `R = 2^154`, the box-kernel estimate bounds the pairing of two fields of norm at most
four at every degree in the evaluated range. -/
theorem corner_weak_lift_box_margin {k : ℝ} (hk : (2 : ℝ) ^ 500 ≤ k) :
    16 * (164 * (2 : ℝ) ^ 539 / k ^ 2 + 55 * (2 : ℝ) ^ 462 / k) < 1 / (2 : ℝ) ^ 27 := by
  have hpos : 0 < (2 : ℝ) ^ 500 := by positivity
  have hsq : ((2 : ℝ) ^ 500) ^ 2 ≤ k ^ 2 := pow_le_pow_left₀ hpos.le hk _
  calc
    _ ≤ 16 * (164 * (2 : ℝ) ^ 539 / ((2 : ℝ) ^ 500) ^ 2 +
              55 * (2 : ℝ) ^ 462 / (2 : ℝ) ^ 500) := by
      gcongr
    _ = (16 * 164 : ℝ) * (2 : ℝ) ^ 539 / (2 : ℝ) ^ 1000 +
        (16 * 55 : ℝ) * (2 : ℝ) ^ 462 / (2 : ℝ) ^ 500 := by
      rw [mul_add, ← mul_div_assoc, ← mul_div_assoc, ← pow_mul, mul_assoc, mul_assoc]
    _ < 1 / (2 : ℝ) ^ 28 + 1 / (2 : ℝ) ^ 28 :=
      add_lt_add (dyadic_ratio_lt (b := 12) (by norm_num) (by decide))
        (dyadic_ratio_lt (b := 10) (by norm_num) (by decide))
    _ = _ := by norm_num

private theorem reversed_reflection_norm (V : Submodule ℝ E) [V.HasOrthogonalProjection]
    (w : E) : ‖w - (2 : ℝ) • V.starProjection w‖ = ‖w‖ := by
  rw [norm_sub_rev w ((2 : ℝ) • V.starProjection w)]
  simpa only [Submodule.reflection_apply, two_nsmul, two_smul] using V.reflection.norm_map w

/-- The two truncated tests control the sharp error direction without a finite native solve. -/
theorem corner_projected_weak_error (V W : Submodule ℝ E)
    [V.HasOrthogonalProjection] [W.HasOrthogonalProjection] {w g b : E}
    (hw : ‖w‖ ≤ 4) (hg : ‖g‖ ≤ 4)
    (htail : ‖w - g‖ ≤ 1 / (2 : ℝ) ^ 30)
    (hreflected : ‖w - (2 : ℝ) • W.starProjection w - b‖ ≤ 1 / (2 : ℝ) ^ 30)
    (hlocal : inner ℝ (V.starProjection g - W.starProjection g) b ≤ 1 / (2 : ℝ) ^ 27) :
    ‖V.starProjection w - W.starProjection w‖ ≤ 1 / 4096 := by
  apply (sq_le_sq₀ (norm_nonneg _) (by norm_num)).mp
  calc
    _ ≤ 1 / (2 : ℝ) ^ 27 + ‖w - g‖ * ‖w - (2 : ℝ) • W.starProjection w‖ +
          ‖g‖ * ‖w - (2 : ℝ) • W.starProjection w - b‖ :=
      projection_difference_square_le_of_local_pairing V W w g b hlocal
    _ ≤ 1 / (2 : ℝ) ^ 27 + (1 / (2 : ℝ) ^ 30) * 4 + 4 * (1 / (2 : ℝ) ^ 30) := by
      rw [reversed_reflection_norm]
      gcongr
    _ ≤ _ := by norm_num

/-- A full-quotient violation from the native weak lift and the evaluated pair of norm errors.
The finite comparison stream may use a conforming representation on the physical domain. -/
theorem full_quotient_refutes_two_point_one_of_weak_lift
    (finite model native ambientStream finiteWeak : Submodule ℝ E)
    [finite.HasOrthogonalProjection] [model.HasOrthogonalProjection] [finiteWeak.HasOrthogonalProjection]
    (hnative : native ≤ finite) (hnativeStream : native ≤ ambientStream) {w z v : E}
    (hweak : w ∈ ambientStreamᗮ) (hunit : ‖model.starProjection w‖ = 1) (hv : v ∈ finiteWeakᗮ)
    (hmodel : ‖model.starProjection w - z‖ ≤ 19 / 40)
    (hfield : ‖finite.starProjection w - model.starProjection w‖ ≤ 1 / 4096)
    (hstream : ‖v - z‖ ≤ 1 / 4096) :
    ∃ u ∈ finite ⊓ nativeᗮ, (21 / 10 : ℝ) * ‖finiteWeak.starProjection u‖ < ‖u‖ :=
  ⟨finite.starProjection w, projected_weak_mem_native_quotient hnative hnativeStream hweak,
    factor_two_point_one_fails_of_recovery_error finiteWeak hunit hv hmodel hfield hstream⟩

end
end Navier.HangingFaceFlux.RepairContract.FiniteComparison.TailCoupling
