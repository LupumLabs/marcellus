import Max.Hypotheses.Electrostatics.KernelCount

/-! # Infinitesimal rotations of spherical polynomials

Differentiate the three coordinate plane rotations. A fixed finite quadrature
integrates every rotated polynomial of a given degree, so differentiating
the quadrature gives skew-adjointness without interchanging limits and integrals.
-/

namespace Max.Hypotheses.Electrostatics.SpherePolynomial.RepresentedKernel.Rotation

set_option autoImplicit false
noncomputable section

open Module MeasureTheory
open scoped RealInnerProductSpace

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
  [FiniteDimensional ℝ V] {m n : ℕ} {f g : V → ℝ}

theorem differentiable (hf : f ∈ space V n) : Differentiable ℝ f := by
  refine Submodule.pow_induction_on_left' (affine V)
    (C := fun _ g _ => Differentiable ℝ g) ?_ ?_ ?_ hf
  · intro r
    exact differentiable_const _
  · exact fun _ _ _ _ _ ha hb => ha.add hb
  · intro a ha _ _ _ hb
    obtain ⟨d, l, hl⟩ := mem_affine.mp ha
    rw [show a = fun y => d + l y from funext hl]
    exact ((differentiable_const _).add l.toContinuousLinearMap.differentiable).mul hb

private def smooth (V : Type*) [NormedAddCommGroup V] [NormedSpace ℝ V] :
    Submodule ℝ (V → ℝ) where
  carrier := {f | Differentiable ℝ f}
  zero_mem' := differentiable_const _
  add_mem' := by intro f g hf hg; exact Differentiable.add hf hg
  smul_mem' := by intro r f hf; exact Differentiable.const_smul hf r

private def directional (A : Module.End ℝ V) : smooth V →ₗ[ℝ] (V → ℝ) where
  toFun f x := fderiv ℝ f.val x (A x)
  map_add' f g := by
    ext x
    simp only [Submodule.coe_add, fderiv_add (f.property x) (g.property x),
      add_apply, Pi.add_apply]
  map_smul' r f := by
    ext x
    simp only [Submodule.coe_smul_of_tower, fderiv_const_smul (f.property x),
      smul_apply, Pi.smul_apply, RingHom.id_apply]

variable (dim : finrank ℝ V = 3) (i : Fin 3)

def basis : OrthonormalBasis (Fin 3) ℝ V :=
  (stdOrthonormalBasis ℝ V).reindex (finCongr dim)

def velocity : Module.End ℝ V :=
  (innerₗ V (basis dim i)).smulRight (basis dim (i+1)) -
    (innerₗ V (basis dim (i+1))).smulRight (basis dim i)

theorem velocity_apply (x : V) :
    velocity dim i x =
      ⟪basis dim i, x⟫ • basis dim (i+1) - ⟪basis dim (i+1), x⟫ • basis dim i := rfl

/-- Linear extension to all functions. Only the restriction to differentiable
functions is used, where the extension is uniquely specified. -/
def X : Module.End ℝ (V → ℝ) :=
  (directional (velocity dim i)).exists_extend.choose

theorem apply (hf : f ∈ space V n) (x : V) :
    X dim i f x = fderiv ℝ f x (velocity dim i x) := by
  exact congrFun (LinearMap.congr_fun (directional (velocity dim i)).exists_extend.choose_spec
    (⟨f, differentiable hf⟩ : smooth V)) x

theorem mul (hf : f ∈ space V n) (hg : g ∈ space V m) :
    X dim i (f * g) = X dim i f * g + f * X dim i g := by
  ext x
  simp only [apply dim i (mul_mem hf hg), Pi.add_apply, Pi.mul_apply, apply dim i hf,
    apply dim i hg, fderiv_mul (differentiable hf x) (differentiable hg x),
    add_apply, smul_apply, smul_eq_mul]
  ring

theorem affine_apply (d : ℝ) (l : V →ₗ[ℝ] ℝ) :
    X dim i (fun x => d + l x) = ⇑(l.comp (velocity dim i)) := by
  have h : (fun x => d + l x) ∈ space V 1 := by
    rw [space_one]
    exact ⟨d, l, fun _ => rfl⟩
  ext x
  rw [apply dim i h, fderiv_const_add]
  change fderiv ℝ (⇑l.toContinuousLinearMap) x _ = _
  rw [ContinuousLinearMap.fderiv]
  rfl

theorem constant (c : ℝ) : X dim i (fun _ => c) = 0 := by
  simpa using! affine_apply dim i c (0 : V →ₗ[ℝ] ℝ)

theorem mem (hf : f ∈ space V n) : X dim i f ∈ space V n := by
  refine Submodule.pow_induction_on_left' (affine V)
    (C := fun k g _ => X dim i g ∈ space V k) ?_ ?_ ?_ hf
  · intro r
    change X dim i (fun _ => r) ∈ _
    rw [constant]
    exact Submodule.zero_mem _
  · intro a b _ _ _ ha hb
    rw [map_add]
    exact Submodule.add_mem _ ha hb
  · intro a ha j b hb ih
    have ha' : a ∈ space V 1 := by rwa [space_one]
    rw [mul dim i ha' (show b ∈ space V j from hb), Nat.succ_eq_add_one, add_comm]
    refine Submodule.add_mem _ (mul_mem (f := X dim i a) (m := 1) ?_
      (show b ∈ space V j from hb)) (mul_mem ha' ih)
    obtain ⟨d, l, hl⟩ := mem_affine.mp ha
    rw [show a = fun y => d + l y from funext hl, affine_apply, space_one]
    exact ⟨0, l.comp (velocity dim i), by simp⟩

private def plane : Module.End ℝ V :=
  (innerₗ V (basis dim i)).smulRight (basis dim i) +
    (innerₗ V (basis dim (i+1))).smulRight (basis dim (i+1))

private theorem plane_norm (x : V) (t : ℝ) :
    ‖x + (Real.cos t - 1) • plane dim i x + Real.sin t • velocity dim i x‖ = ‖x‖ := by
  let u := basis dim i
  let v := basis dim (i+1)
  have hu : ⟪u, u⟫ = 1 := by
    rw [real_inner_self_eq_norm_sq, (basis dim).orthonormal.1, one_pow]
  have hv : ⟪v, v⟫ = 1 := by
    rw [real_inner_self_eq_norm_sq, (basis dim).orthonormal.1, one_pow]
  have huv : ⟪u, v⟫ = 0 := (basis dim).orthonormal.inner_eq_zero (by fin_cases i <;> decide)
  have hpl : plane dim i x = ⟪u, x⟫ • u + ⟪v, x⟫ • v := rfl
  have hvel : velocity dim i x = ⟪u, x⟫ • v - ⟪v, x⟫ • u := rfl
  apply (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
  rw [← real_inner_self_eq_norm_sq, ← real_inner_self_eq_norm_sq, hpl, hvel]
  simp only [inner_add_left, inner_add_right, inner_sub_left, inner_sub_right,
    real_inner_smul_left, real_inner_smul_right, real_inner_comm u x, real_inner_comm v x,
    real_inner_comm u v, hu, hv, huv]
  linear_combination (⟪u, x⟫ ^ 2 + ⟪v, x⟫ ^ 2) * Real.sin_sq_add_cos_sq t

def turn (t : ℝ) : V ≃ₗᵢ[ℝ] V :=
  let R : V →ₗᵢ[ℝ] V :=
    ⟨LinearMap.id + (Real.cos t - 1) • plane dim i + Real.sin t • velocity dim i,
      fun x => plane_norm dim i x t⟩
  R.toLinearIsometryEquiv rfl

theorem turn_zero (x : V) : turn dim i 0 x = x := by
  change x + (Real.cos 0 - 1) • plane dim i x + Real.sin 0 • velocity dim i x = _
  simp

theorem turn_deriv (x : V) :
    HasDerivAt (fun t => turn dim i t x) (velocity dim i x) 0 := by
  change HasDerivAt (fun t =>
    x + (Real.cos t - 1) • plane dim i x + Real.sin t • velocity dim i x) _ _
  simpa using! ((hasDerivAt_const (0 : ℝ) x).add
    (((Real.hasDerivAt_cos 0).sub_const 1).smul_const (plane dim i x))).add
      ((Real.hasDerivAt_sin 0).smul_const (velocity dim i x))

theorem hasDerivAt (hf : f ∈ space V n) (x : V) :
    HasDerivAt (fun t => f (turn dim i t x)) (X dim i f x) 0 := by
  rw [apply dim i hf]
  simpa only [Function.comp_def, turn_zero] using
    (differentiable hf (turn dim i 0 x)).hasFDerivAt.comp_hasDerivAt 0 (turn_deriv dim i x)

theorem congr_sphere (hf : f ∈ space V n) (hg : g ∈ space V m)
    (h : ∀ x, ‖x‖ = 1 → f x = g x) (x : V) (hx : ‖x‖ = 1) :
    X dim i f x = X dim i g x := by
  have eq : (fun t => f (turn dim i t x)) = fun t => g (turn dim i t x) :=
    funext fun t => h _ (by simp [hx])
  have d := hasDerivAt dim i hf x
  rw [eq] at d
  exact d.unique (hasDerivAt dim i hg x)

omit [FiniteDimensional ℝ V] in
private theorem rotated_mem (T : V ≃ₗᵢ[ℝ] V) (hf : f ∈ space V n) :
    (f ∘ T) ∈ space V n := by
  refine Submodule.pow_induction_on_left' (affine V)
    (C := fun k g _ => (g ∘ T) ∈ space V k) ?_ ?_ ?_ hf
  · intro r
    exact const_mem r
  · exact fun _ _ _ _ _ ha hb => (space V _).add_mem ha hb
  · intro a ha _ _ _ hb
    rw [Nat.succ_eq_add_one, add_comm]
    refine mul_mem (f := a ∘ T) ?_ hb
    obtain ⟨c, l, h⟩ := mem_affine.mp ha
    rw [space_one]
    exact ⟨c, l.comp T.toLinearEquiv.toLinearMap, fun x => h (T x)⟩

variable [MeasurableSpace V] [BorelSpace V]

theorem skew (hf : f ∈ space V n) (hg : g ∈ space V m) :
    Band.pair (X dim i f) g = -Band.pair f (X dim i g) := by
  obtain ⟨k, _, p, _, _, _, _, w, _, _, rule⟩ := exists_area_quadrature (basis dim) 0 (n+m)
  have eq : (fun t => ∑ j, w j * (f * g) (turn dim i t (p j))) =
      fun _ => Band.pair f g := by
    ext t
    exact (rule _ (rotated_mem (turn dim i t) (mul_mem hf hg))).trans
      (area_invariant (turn dim i t) _ (continuous_of_mem (mul_mem hf hg))).symm
  have hd := HasDerivAt.fun_sum (u := Finset.univ)
    (fun j _ => (hasDerivAt dim i (mul_mem hf hg) (p j)).const_mul (w j))
  rw [eq] at hd
  have zero := hd.unique (hasDerivAt_const (0 : ℝ) (Band.pair f g))
  rw [mul dim i hf hg] at zero
  simp only [Pi.add_apply, mul_add, Finset.sum_add_distrib] at zero
  rw [rule _ (mul_mem (mem dim i hf) hg), rule _ (mul_mem hf (mem dim i hg))] at zero
  exact eq_neg_of_add_eq_zero_left zero

theorem layer (hf : HarmonicLayer n f) : HarmonicLayer n (X dim i f) := by
  cases n with
  | zero => exact mem dim i (show f ∈ space V 0 from hf)
  | succ n =>
    change Band.Layer n f at hf
    refine ⟨mem dim i hf.1, fun g hg => ?_⟩
    rw [skew dim i hf.1 hg, hf.2 _ (mem dim i hg), neg_zero]

end
end Max.Hypotheses.Electrostatics.SpherePolynomial.RepresentedKernel.Rotation
