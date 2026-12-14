import Max.Hypotheses.Electrostatics.KernelRotationCasimir

/-! # Zonal harmonics through degree four -/

namespace Max.Hypotheses.Electrostatics.SpherePolynomial.RepresentedKernel

set_option autoImplicit false
noncomputable section

open Module MeasureTheory Rotation
open scoped RealInnerProductSpace

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
  [FiniteDimensional ℝ V] (dim : finrank ℝ V = 3)
  {n : ℕ} {f : V → ℝ}

def Rotation.laplacian : Module.End ℝ (V → ℝ) :=
  ∑ i, (X dim i).comp (X dim i)

theorem Rotation.laplacian_apply (f : V → ℝ) (x : V) :
    laplacian dim f x = ∑ i, X dim i (X dim i f) x := by
  simp [laplacian, LinearMap.sum_apply, Finset.sum_apply]

section
variable [MeasurableSpace V] [BorelSpace V]

/-- The top eigenvalue singles out the top layer even for ambient representatives. -/
theorem Rotation.layer_of_eigen (hf : f ∈ space V (n+1))
    (eig : ∀ x, ‖x‖ = 1 → laplacian dim f x = -(n+1 : ℝ)*(n+2)*f x) :
    Band.Layer n f := by
  refine ⟨hf, fun g hg => ?_⟩
  obtain ⟨k, _, p, _, hp, _, _, w, _, _, rule⟩ := exists_area_quadrature (basis dim) 0 (n+1+n)
  have pair {a b : V → ℝ} (ha : a ∈ space V (n+1)) (hb : b ∈ space V n) :
      Band.pair a b = ∑ j, w j * (a (p j) * b (p j)) :=
    (rule _ (mul_mem ha hb)).symm
  obtain ⟨h, hh, e⟩ := decompose dim hg
  have hm (i : Fin (n+1)) : h i ∈ space V n := mono (by omega) (hh i).mem
  have orth (i : Fin (n+1)) : Band.pair f (h i) = 0 := by
    have eq : -(n+1 : ℝ)*(n+2)*Band.pair f (h i) =
        -(i.val : ℝ)*(i.val+1)*Band.pair f (h i) := by
      calc
        _ = ∑ j, Band.pair (X dim j (X dim j f)) (h i) := by
          simp only [pair hf (hm i), pair (mem dim _ (mem dim _ hf)) (hm i)]
          rw [Finset.sum_comm, Finset.mul_sum]
          refine Finset.sum_congr rfl fun j _ => ?_
          rw [← Finset.mul_sum, ← Finset.sum_mul, ← laplacian_apply, eig _ (hp j)]
          ring
        _ = ∑ j, Band.pair f (X dim j (X dim j (h i))) := by
          simp only [skew dim _ (mem dim _ hf) (hm i), skew dim _ hf (mem dim _ (hm i)), neg_neg]
        _ = _ := by
          simp only [pair hf (hm i), pair hf (mem dim _ (mem dim _ (hm i)))]
          rw [Finset.sum_comm, Finset.mul_sum]
          refine Finset.sum_congr rfl fun j _ => ?_
          rw [← Finset.mul_sum, ← Finset.mul_sum, eigen dim (hh i) _ (hp j)]
          ring
    have lt : (i.val : ℝ) < n+1 := by exact_mod_cast i.isLt
    have ne : -(n+1 : ℝ)*(n+2) ≠ -(i.val : ℝ)*(i.val+1) := by
      nlinarith [mul_pos (sub_pos.mpr lt) (show 0 < (n:ℝ)+i.val+2 by positivity)]
    exact (mul_eq_zero.mp (by rw [sub_mul, eq, sub_self] :
      (-(n+1 : ℝ)*(n+2) - -(i.val : ℝ)*(i.val+1))*Band.pair f (h i) = 0)).resolve_left
      (sub_ne_zero.mpr ne)
  simp only [pair hf (hm _)] at orth
  rw [pair hf hg, ← e]
  simp only [Finset.sum_apply, Finset.mul_sum]
  rw [Finset.sum_comm]
  exact Finset.sum_eq_zero fun i _ => orth i

end

namespace Latitude

private theorem act (i : Fin 3) (l : V →ₗ[ℝ] ℝ) :
    X dim i l = ⇑(l.comp (velocity dim i)) := by
  simpa only [zero_add] using affine_apply dim i 0 l

private theorem linear (l : V →ₗ[ℝ] ℝ) (x : V) :
    laplacian dim l x = -2 * l x := by
  have h (i : Fin 3) : velocity dim i (velocity dim i x) =
      -(⟪basis dim (i+1), x⟫ • basis dim (i+1)) - ⟪basis dim i, x⟫ • basis dim i := by
    have ne : i ≠ i+1 := by fin_cases i <;> decide
    simp only [velocity_apply, inner_sub_right, real_inner_smul_right,
      (basis dim).orthonormal.inner_eq_zero ne, (basis dim).orthonormal.inner_eq_zero ne.symm,
      real_inner_self_eq_norm_sq, (basis dim).orthonormal.1, one_pow, mul_one, mul_zero,
      sub_zero, zero_sub, neg_smul]
  simp only [laplacian_apply, act, LinearMap.comp_apply, h, Fin.sum_univ_three,
    show (0 : Fin 3)+1 = 1 from rfl, show (1 : Fin 3)+1 = 2 from rfl,
    show (2 : Fin 3)+1 = 0 from rfl, map_sub, map_neg, map_smul, smul_eq_mul]
  have hx := congrArg l ((basis dim).sum_repr x)
  simp only [Fin.sum_univ_three, map_add, map_smul, smul_eq_mul, (basis dim).repr_apply_apply] at hx
  linear_combination -2 * hx

private theorem coords (a : V) (ha : ‖a‖ = 1) :
    ⟪basis dim 0,a⟫^2 + ⟪basis dim 1,a⟫^2 + ⟪basis dim 2,a⟫^2 = 1 := by
  simpa only [LinearIsometryEquiv.norm_map, ha, one_pow, Fin.sum_univ_three,
    (basis dim).repr_apply_apply, Real.norm_eq_abs, sq_abs] using
    (EuclideanSpace.norm_sq_eq ((basis dim).repr a)).symm

private theorem gradient (a : UnitNode V) (x : V) (hx : ‖x‖ = 1) :
    ∑ i, X dim i (innerₗ V a.val) x ^ 2 = 1 - (innerₗ V a.val x)^2 := by
  have eq := congrArg (innerₗ V a.val) ((basis dim).sum_repr x)
  simp only [Fin.sum_univ_three, map_add, map_smul, smul_eq_mul, (basis dim).repr_apply_apply] at eq
  rw [← eq]
  simp only [Fin.sum_univ_three, act, LinearMap.comp_apply, velocity_apply,
    show (0 : Fin 3)+1 = 1 from rfl, show (1 : Fin 3)+1 = 2 from rfl,
    show (2 : Fin 3)+1 = 0 from rfl, map_sub, map_smul, smul_eq_mul,
    innerₗ_apply_apply, real_inner_comm _ a.val]
  linear_combination
    (⟪basis dim 0,x⟫^2 + ⟪basis dim 1,x⟫^2 + ⟪basis dim 2,x⟫^2) *
      coords dim a.val a.property + coords dim x hx

omit [FiniteDimensional ℝ V] in
private theorem mem_linear (l : V →ₗ[ℝ] ℝ) : ⇑l ∈ space V 1 := by
  rw [space_one]
  exact ⟨0, l, by simp⟩

private theorem derivative (i : Fin 3) (l : V →ₗ[ℝ] ℝ) (k : ℕ) :
    X dim i (⇑l ^ (k+1)) = ((k : ℝ)+1) • (⇑l ^ k * X dim i l) := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [pow_succ _ (k+1), Rotation.mul dim i (pow_mem (mem_linear l) _) (mem_linear l), ih]
    ext x
    simp only [Pi.add_apply, Pi.mul_apply, Pi.pow_apply, Pi.smul_apply, smul_eq_mul,
      Nat.cast_succ, pow_succ]
    ring

/-- The spherical Laplacian of a power of the height. -/
theorem laplacian_pow (a : UnitNode V) (k : ℕ) (x : V) (hx : ‖x‖ = 1) :
    let l := innerₗ V a.val
    laplacian dim (⇑l ^ (k+2)) x =
      ((k:ℝ)+2)*((k:ℝ)+1)*(l x)^k - ((k:ℝ)+2)*((k:ℝ)+3)*(l x)^(k+2) := by
  let l := innerₗ V a.val
  calc
    _ = ((k:ℝ)+2)*((k:ℝ)+1)*(l x)^k * (∑ i, X dim i l x ^ 2) +
        ((k:ℝ)+2)*(l x)^(k+1) * laplacian dim l x := by
      rw [laplacian_apply, laplacian_apply, Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [derivative dim i l (k+1), map_smul, Rotation.mul dim i (pow_mem (mem_linear l) _)
        (mem dim i (mem_linear l)), derivative]
      simp only [Pi.add_apply, Pi.mul_apply, Pi.pow_apply, Pi.smul_apply, smul_eq_mul,
        Nat.cast_succ]
      ring
    _ = _ := by
      rw [linear, gradient dim a x hx]
      dsimp only [l]
      ring


private theorem laplacian_const (c : ℝ) (x : V) :
    laplacian dim (fun _ => c) x = 0 := by
  simp [laplacian_apply, Rotation.constant]

variable [MeasurableSpace V] [BorelSpace V] (a : UnitNode V)

include dim

theorem one : Band.Layer 0 (fun x => ⟪a.val, x⟫) := by
  refine layer_of_eigen dim (mem_linear (innerₗ V a.val)) fun x _ => ?_
  simpa using! linear dim (innerₗ V a.val) x

theorem two : Band.Layer 1 (fun x => 3*⟪a.val,x⟫^2-1) := by
  let l := innerₗ V a.val
  change Band.Layer 1 ((3 : ℝ) • (⇑l ^ 2) - fun _ => (1 : ℝ))
  refine layer_of_eigen dim (Submodule.sub_mem _
    (Submodule.smul_mem _ _ (pow_mem (mem_linear l) 2)) (const_mem 1)) fun x hx => ?_
  simp only [map_sub, map_smul, Pi.sub_apply, Pi.smul_apply, Pi.pow_apply, smul_eq_mul,
    laplacian_const, l]
  rw [laplacian_pow dim a 0 x hx]
  norm_num
  ring

theorem three : Band.Layer 2 (fun x => 5*⟪a.val,x⟫^3-3*⟪a.val,x⟫) := by
  let l := innerₗ V a.val
  change Band.Layer 2 ((5 : ℝ) • (⇑l ^ 3) - (3 : ℝ) • ⇑l)
  refine layer_of_eigen dim (Submodule.sub_mem _
    (Submodule.smul_mem _ _ (pow_mem (mem_linear l) 3))
    (Submodule.smul_mem _ _ (mono (by decide) (mem_linear l)))) fun x hx => ?_
  simp only [map_sub, map_smul, Pi.sub_apply, Pi.smul_apply, Pi.pow_apply, smul_eq_mul,
    linear, l]
  rw [laplacian_pow dim a 1 x hx]
  norm_num
  ring

theorem four : Band.Layer 3 (fun x => 35*⟪a.val,x⟫^4-30*⟪a.val,x⟫^2+3) := by
  let l := innerₗ V a.val
  change Band.Layer 3 ((35 : ℝ) • (⇑l ^ 4) - (30 : ℝ) • (⇑l ^ 2) + fun _ => (3 : ℝ))
  refine layer_of_eigen dim (Submodule.add_mem _ (Submodule.sub_mem _
    (Submodule.smul_mem _ _ (pow_mem (mem_linear l) 4))
    (Submodule.smul_mem _ _ (mono (by decide) (pow_mem (mem_linear l) 2))))
    (const_mem 3)) fun x hx => ?_
  simp only [map_add, map_sub, map_smul, Pi.add_apply, Pi.sub_apply, Pi.smul_apply,
    Pi.pow_apply, smul_eq_mul, laplacian_const, l]
  rw [laplacian_pow dim a 0 x hx, laplacian_pow dim a 2 x hx]
  norm_num
  ring

end Latitude
end
end Max.Hypotheses.Electrostatics.SpherePolynomial.RepresentedKernel
