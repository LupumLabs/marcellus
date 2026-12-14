import Max.Hypotheses.Electrostatics.KernelJetsControl

/-! # Singular directions cubic

For an interior height, the meridians and latitude have six crossings. The tangent
differential detects all other zeros, including the regular points of
the latitude where the vertical coordinate vector is not tangent.
-/

namespace Max.Hypotheses.Electrostatics.SpherePolynomial.RepresentedKernel.Cubic

set_option autoImplicit false
noncomputable section

open JetControl
open scoped RealInnerProductSpace

def f (c : ℝ) : Ambient → ℝ := xy * (coord 2 - fun _ => c)

theorem f_mem (c : ℝ) : f c ∈ space Ambient 3 :=
  mul_mem xy_mem ((space Ambient 1).sub_mem (coord_mem 2) (const_mem _))

theorem f_apply (c : ℝ) (u : Ambient) : f c u = u 0 * u 1 * (u 2 - c) := rfl

theorem f_ne_zero {c : ℝ} (hc : |c| ≤ 1 / 4) : restrict (f_mem c) ≠ 0 := by
  let u : Ambient := WithLp.toLp 2 ![2 / 3, 2 / 3, 1 / 3]
  have hu : ‖u‖ = 1 := by
    apply (sq_eq_sq₀ (norm_nonneg _) zero_le_one).mp
    norm_num [EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_three, u, Matrix.cons_val_two]
  intro h
  have hz : f c u = 0 := congrFun (congrArg Subtype.val h) ⟨u, hu⟩
  norm_num [f_apply, u, Matrix.cons_val_two] at hz
  linarith [(abs_le.mp hc).2]

theorem sphere_eq (u : UnitNode Ambient) :
    u.val 0 ^ 2 + u.val 1 ^ 2 + u.val 2 ^ 2 = 1 := by
  simpa only [Fin.sum_univ_three, u.property, one_pow] using
    (EuclideanSpace.real_norm_sq_eq u.val).symm

theorem d_coord (i : Fin 3) (u v : Ambient) :
    fderiv ℝ (coord i) u v = v i := by
  change fderiv ℝ (⇑(EuclideanSpace.proj i : Ambient →L[ℝ] ℝ)) u v = _
  rw [ContinuousLinearMap.fderiv]
  rfl

theorem d_xy_mul {F : Ambient → ℝ} {n : ℕ} (hF : F ∈ space Ambient n) (u v : Ambient) :
    fderiv ℝ (xy * F) u v =
      u 0 * u 1 * fderiv ℝ F u v + F u * (u 0 * v 1 + u 1 * v 0) := by
  rw [fderiv_mul (Rotation.differentiable xy_mem _) (Rotation.differentiable hF _),
    xy, fderiv_mul (Rotation.differentiable (coord_mem 0) _)
      (Rotation.differentiable (coord_mem 1) _)]
  simp only [add_apply, smul_apply, d_coord, smul_eq_mul]
  rfl

theorem d_f (c : ℝ) (u v : Ambient) :
    fderiv ℝ (f c) u v = u 0 * u 1 * v 2 + (u 2 - c) * (u 0 * v 1 + u 1 * v 0) := by
  rw [f, d_xy_mul ((space Ambient 1).sub_mem (coord_mem 2) (const_mem _)),
    fderiv_sub (Rotation.differentiable (coord_mem 2) _) (differentiableAt_const _)]
  simp only [d_coord, fderiv_const_apply, sub_zero]
  rfl

/-- The two poles or a meridian crossing at height c. -/
def Singular (c : ℝ) (u : UnitNode Ambient) : Prop :=
  (u.val 0 = 0 ∧ u.val 1 = 0 ∧ (u.val 2 = 1 ∨ u.val 2 = -1)) ∨
    (u.val 0 * u.val 1 = 0 ∧ u.val 2 = c)

/-- The unit sphere equation determines the nonzero horizontal coordinate. -/
theorem singular_iff (u : UnitNode Ambient) :
    Singular (1 / 4) u ↔
      (u.val 0 = 0 ∧ u.val 1 = 0 ∧ (u.val 2 = 1 ∨ u.val 2 = -1)) ∨
      (u.val 2 = 1 / 4 ∧
        ((u.val 0 = 0 ∧ (u.val 1 = Real.sqrt 15 / 4 ∨ u.val 1 = -(Real.sqrt 15 / 4))) ∨
         (u.val 1 = 0 ∧ (u.val 0 = Real.sqrt 15 / 4 ∨ u.val 0 = -(Real.sqrt 15 / 4))))) := by
  apply or_congr_right
  constructor
  · rintro ⟨hxy, hz⟩
    refine ⟨hz, ?_⟩
    have h := sphere_eq u
    have hs : (Real.sqrt 15 / 4) ^ 2 = 15 / 16 := by
      rw [div_pow, Real.sq_sqrt (by norm_num)]
      norm_num
    rw [hz] at h
    rcases mul_eq_zero.mp hxy with hx | hy
    · refine Or.inl ⟨hx, sq_eq_sq_iff_eq_or_eq_neg.mp ?_⟩
      rw [hx] at h
      linarith
    · refine Or.inr ⟨hy, sq_eq_sq_iff_eq_or_eq_neg.mp ?_⟩
      rw [hy] at h
      linarith
  · rintro ⟨hz, ⟨hx, _⟩ | ⟨hy, _⟩⟩
    · exact ⟨by rw [hx, zero_mul], hz⟩
    · exact ⟨by rw [hy, mul_zero], hz⟩

/-- Away from zeros of the extra factor, only the poles are singular. -/
theorem pole_of_factor_ne {F : Ambient → ℝ} {n : ℕ} (hF : F ∈ space Ambient n)
    (u : UnitNode Ambient) (ne : F u.val ≠ 0) (hf : (xy * F) u.val = 0)
    (dh : ∀ v : Tangent u, fderiv ℝ (xy * F) u.val v.val = 0) :
    u.val 0 = 0 ∧ u.val 1 = 0 ∧ (u.val 2 = 1 ∨ u.val 2 = -1) := by
  have hxy : u.val 0 * u.val 1 = 0 := (mul_eq_zero.mp hf).resolve_right ne
  have axis (i : Fin 3) (hi : u.val i = 0) :
      u.val 0 * (EuclideanSpace.single i (1 : ℝ) 1) +
        u.val 1 * (EuclideanSpace.single i (1 : ℝ) 0) = 0 := by
    let v : Tangent u := ⟨EuclideanSpace.single i 1, by
      apply Submodule.mem_orthogonal_singleton_iff_inner_left.mpr
      simp [EuclideanSpace.inner_single_left, hi]⟩
    have hd := dh v
    rw [d_xy_mul hF, hxy, zero_mul, zero_add] at hd
    exact (mul_eq_zero.mp hd).resolve_left ne
  have h₀₁ : u.val 0 = 0 ∧ u.val 1 = 0 := by
    rcases mul_eq_zero.mp hxy with h | h
    · exact ⟨h, by simpa [PiLp.single_apply] using axis 0 h⟩
    · exact ⟨by simpa [PiLp.single_apply] using axis 1 h, h⟩
  obtain ⟨h₀, h₁⟩ := h₀₁
  refine ⟨h₀, h₁, ?_⟩
  apply sq_eq_sq_iff_eq_or_eq_neg.mp
  simpa [h₀, h₁] using sphere_eq u

private theorem singular_of_deriv {c : ℝ} (u : UnitNode Ambient) (hf : f c u.val = 0)
    (dh : ∀ v : Tangent u, fderiv ℝ (f c) u.val v.val = 0) : Singular c u := by
  have hxy : u.val 0 * u.val 1 = 0 := by
    by_contra h
    have hz : u.val 2 = c := sub_eq_zero.mp ((mul_eq_zero.mp hf).resolve_left h)
    let v : Tangent u := ⟨EuclideanSpace.single 2 1 - u.val 2 • u.val, by
      apply Submodule.mem_orthogonal_singleton_iff_inner_left.mpr
      simp [inner_sub_left, EuclideanSpace.inner_single_left, real_inner_smul_left,
        u.property]⟩
    have hd := dh v
    rw [d_f, hz, sub_self, zero_mul, add_zero] at hd
    have h₂ := (mul_eq_zero.mp hd).resolve_left h
    simp [v] at h₂
    have hx : u.val 0 = 0 := by nlinarith [sphere_eq u, sq_nonneg (u.val 1)]
    exact h (by rw [hx, zero_mul])
  by_cases hz : u.val 2 = c
  · exact Or.inr ⟨hxy, hz⟩
  exact Or.inl (pole_of_factor_ne ((space Ambient 1).sub_mem (coord_mem 2) (const_mem c))
    u (sub_ne_zero.mpr hz) hf dh)

/-- Exact classification for the intrinsic first jet, with no grid assumption. -/
theorem jet_iff (c : ℝ) {ι : Type*} (y : ι → UnitNode Ambient) (i : ι) :
    firstJet y 3 (restrict (f_mem c)) i = 0 ↔ Singular c (y i) := by
  constructor
  · intro h
    refine singular_of_deriv _ (congrArg Prod.fst h) fun v => ?_
    rw [← (firstJet_restrict y (f_mem c) i v).2, h]
    rfl
  · intro h
    refine Prod.ext ?_ (LinearMap.ext fun v => ?_)
    · change f c (y i).val = 0
      rw [f_apply]
      rcases h with ⟨h₀, _, _⟩ | ⟨hxy, _⟩
      · simp [h₀]
      · rw [hxy, zero_mul]
    · rw [(firstJet_restrict y (f_mem c) i v).2, d_f]
      change _ = (0 : ℝ)
      rcases h with ⟨h₀, h₁, _⟩ | ⟨hxy, hz⟩
      · simp [h₀, h₁]
      · rw [hxy, hz, sub_self, zero_mul, zero_mul, add_zero]

end
end Max.Hypotheses.Electrostatics.SpherePolynomial.RepresentedKernel.Cubic
