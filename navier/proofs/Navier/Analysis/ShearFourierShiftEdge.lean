import Navier.Analysis.ShearFourierSpace

/-!
# Mean-free Leray projection and Kolmogorov shifts

At streamwise frequency zero the transport by the basic flow vanishes.
The derivative of 12 sin z contributes two equal coefficients of 6.
We project at the receiving frequency in each time direction. The
incoming fields are understood to be solenoidal for the duality identity.
-/

namespace Navier.Shear.Nonlinear.Fourier

open scoped InnerProductSpace

set_option autoImplicit false
noncomputable section

/-- Delete the mean and remove the longitudinal component at every other mode. -/
def proj (k : K) : Vec →ₗ[ℝ] Vec :=
  if k = 0 then 0 else
    LinearMap.restrictScalars ℝ ({
      toFun x := x - (⟪freq k, x⟫_ℂ / (d k : ℂ)) • freq k
      map_add' x y := by rw [inner_add_right, add_div, add_smul, add_sub_add_comm]
      map_smul' c x := by
        simp only [inner_smul_right, RingHom.id_apply, smul_sub, smul_smul, mul_div_assoc]
    } : Vec →ₗ[ℂ] Vec)

@[simp] theorem proj_zero : proj 0 = 0 := by simp [proj]

theorem proj_apply {k : K} (hk : k ≠ 0) (x : Vec) :
    proj k x = x - (⟪freq k, x⟫_ℂ / (d k : ℂ)) • freq k := by
  rw [proj, if_neg hk]
  rfl

theorem freq_proj (k : K) (x : Vec) : ⟪freq k, proj k x⟫_ℂ = 0 := by
  by_cases hk : k = 0
  · simp [hk]
  have hd : (d k : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (zero_lt_one.trans_le (d_ge hk)).ne'
  have he : ⟪freq k, freq k⟫_ℂ = (d k : ℂ) := by
    rw [inner_self_eq_norm_sq_to_K, freq_norm, ← RCLike.ofReal_pow, Real.sq_sqrt (d_nonneg k)]
    rfl
  rw [proj_apply hk, inner_sub_right, inner_smul_right, he, div_mul_cancel₀ _ hd, sub_self]

theorem proj_eq_self {k : K} (hk : k ≠ 0) {x : Vec} (hx : ⟪freq k, x⟫_ℂ = 0) :
    proj k x = x := by simp [proj_apply hk, hx]

@[simp] theorem proj_proj (k : K) (x : Vec) : proj k (proj k x) = proj k x := by
  by_cases hk : k = 0
  · simp [hk]
  exact proj_eq_self hk (freq_proj k x)

theorem proj_inner (k : K) (x y : Vec) : ⟪proj k x, y⟫_ℂ = ⟪x, proj k y⟫_ℂ := by
  by_cases hk : k = 0
  · simp [hk]
  rw [proj_apply hk, proj_apply hk, inner_sub_left, inner_sub_right, inner_smul_left,
    inner_smul_right, map_div₀, inner_conj_symm, Complex.conj_ofReal]
  ring

theorem proj_le (k : K) (x : Vec) : ‖proj k x‖ ≤ ‖x‖ := by
  by_cases hx : ‖proj k x‖ = 0
  · rw [hx]; exact norm_nonneg _
  apply le_of_mul_le_mul_right _ (lt_of_le_of_ne (norm_nonneg _) (Ne.symm hx))
  rw [← sq, norm_sq_eq_re_inner (𝕜 := ℂ), proj_inner k x, proj_proj]
  exact re_inner_le_norm _ _

private def transfer (i j : Fin 3) : Vec →ₗ[ℝ] Vec where
  toFun x := EuclideanSpace.single i (x j)
  map_add' x y := PiLp.single_add _ _
  map_smul' c x := by
    ext a
    by_cases ha : a = i <;> simp [ha]

/-- One of the two neighboring inputs. For the adjoint, exchange the
streamwise and vertical roles before projecting at the output. -/
def edge (back : Bool) (k : K) : Vec →ₗ[ℝ] Vec :=
  (proj k).comp ((-6 : ℝ) • if back then transfer 2 0 else transfer 0 2)

private theorem edge_false_single (k : K) (x : Vec) :
    edge false k x = proj k ((-6 : ℝ) • EuclideanSpace.single 0 (x 2)) := rfl

private theorem edge_true_single (k : K) (x : Vec) :
    edge true k x = proj k ((-6 : ℝ) • EuclideanSpace.single 2 (x 0)) := rfl

theorem edge_false (k : K) (x : Vec) :
    edge false k x = proj k ((-6 : ℝ) • !₂[x 2, 0, 0]) := by
  rw [edge_false_single]
  congr 2
  ext i
  fin_cases i <;> simp

theorem edge_true (k : K) (x : Vec) :
    edge true k x = proj k ((-6 : ℝ) • !₂[0, 0, x 0]) := by
  rw [edge_true_single]
  congr 2
  ext i
  fin_cases i <;> simp

theorem edge_le (back : Bool) (k : K) (x : Vec) : ‖edge back k x‖ ≤ 6 * ‖x‖ := by
  cases back
  · rw [edge_false_single]
    refine (proj_le _ _).trans ?_
    rw [norm_smul, PiLp.norm_single]
    norm_num
    exact PiLp.norm_apply_le _ _
  · rw [edge_true_single]
    refine (proj_le _ _).trans ?_
    rw [norm_smul, PiLp.norm_single]
    norm_num
    exact PiLp.norm_apply_le _ _

@[simp] theorem proj_edge (back : Bool) (k : K) (x : Vec) :
    proj k (edge back k x) = edge back k x := by
  cases back <;> simp only [edge_false, edge_true, proj_proj]

/-- The streak has no vertical component, and the projected vertical
vector has no streak. Thus a second edge always vanishes. -/
@[simp] theorem edge_edge (back : Bool) (k j : K) (x : Vec) :
    edge back k (edge back j x) = 0 := by
  have hz (i : Fin 3) : (EuclideanSpace.single i 0 : Vec) = 0 := by ext a; simp
  by_cases hj : j = 0
  · cases back <;> simp [hj, edge_false_single, edge_true_single, hz]
  cases back
  · have h : ⟪freq j, EuclideanSpace.single 0 (x 2)⟫_ℂ = 0 := by
      simp [EuclideanSpace.inner_single_right, freq]
    simp [edge_false_single, map_smul, proj_eq_self hj h, hz]
  · simp [edge_true_single, proj_apply hj, freq, hz]

theorem edge_inner {k j : K} {x y : Vec} (hx : proj j x = x) (hy : proj k y = y) :
    ⟪edge false k x, y⟫_ℂ = ⟪x, edge true j y⟫_ℂ := by
  rw [edge_false_single, edge_true_single, proj_inner, hy, ← proj_inner, hx]
  rw [inner_smul_left_eq_smul, inner_smul_right_eq_smul, EuclideanSpace.inner_single_left,
    EuclideanSpace.inner_single_right, mul_comm]

end
end Navier.Shear.Nonlinear.Fourier

/-- info: 'Navier.Shear.Nonlinear.Fourier.freq_proj' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Shear.Nonlinear.Fourier.freq_proj

/-- info: 'Navier.Shear.Nonlinear.Fourier.proj_proj' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Shear.Nonlinear.Fourier.proj_proj

/-- info: 'Navier.Shear.Nonlinear.Fourier.proj_inner' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Shear.Nonlinear.Fourier.proj_inner

/-- info: 'Navier.Shear.Nonlinear.Fourier.proj_le' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Shear.Nonlinear.Fourier.proj_le

/-- info: 'Navier.Shear.Nonlinear.Fourier.edge_le' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Shear.Nonlinear.Fourier.edge_le

/-- info: 'Navier.Shear.Nonlinear.Fourier.proj_edge' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Shear.Nonlinear.Fourier.proj_edge

/-- info: 'Navier.Shear.Nonlinear.Fourier.edge_edge' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Shear.Nonlinear.Fourier.edge_edge

/-- info: 'Navier.Shear.Nonlinear.Fourier.edge_inner' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Shear.Nonlinear.Fourier.edge_inner
