import Max.Hypotheses.PolyMax.Spatial.Extension
import Max.Hypotheses.Electrostatics.KernelLatitudeLayers

/-! # Null powers are spherical harmonic layers

The real height Laplacian formula continues as a polynomial identity
in a complex parameter. At a null direction its trace term disappears.
-/

namespace Max.Hypotheses.PolyMax.Spatial.Exterior

open Electrostatics SpherePolynomial RepresentedKernel Finset Polynomial
open scoped RealInnerProductSpace

set_option autoImplicit false
noncomputable section

theorem dimension : Module.finrank ℝ Space = 3 := by simp [Space]

private def extend (F : (Space → ℝ) →ₗ[ℝ] ℝ) : (Space → ℂ) →ₗ[ℂ] ℂ where
  toFun f := ⟨F (fun x => (f x).re), F (fun x => (f x).im)⟩
  map_add' f g := by
    have re : (fun x => ((f + g) x).re) = (fun x => (f x).re) + (fun x => (g x).re) := rfl
    have im : (fun x => ((f + g) x).im) = (fun x => (f x).im) + (fun x => (g x).im) := rfl
    simp only [re, im, map_add]; rfl
  map_smul' z f := by
    have re : (fun x => ((z • f) x).re) =
        z.re • (fun x => (f x).re) - z.im • (fun x => (f x).im) := rfl
    have im : (fun x => ((z • f) x).im) =
        z.re • (fun x => (f x).im) + z.im • (fun x => (f x).re) := rfl
    simp only [re, im, map_add, map_sub, map_smul]; rfl

private theorem continue_power (F : (Space → ℝ) →ₗ[ℝ] ℝ) (n : ℕ) (z : NullDirection)
    (P : ℂ[X]) (eq : ∀ t : ℝ,
      F (fun x => ⟪z.u + t • z.v, x⟫ ^ n) = (P.eval (t : ℂ) : ℂ)) :
    extend F (fun x => z.coord x ^ n) = P.eval Complex.I := by
  let f (j : ℕ) (x : Space) : ℂ :=
    (⟪z.u, x⟫ : ℂ) ^ j * (⟪z.v, x⟫ : ℂ) ^ (n-j) * n.choose j
  let Q : ℂ[X] := ∑ j ∈ range (n+1), X ^ (n-j) * C (extend F (f j))
  have eval (t : ℂ) : Q.eval t =
      extend F (fun x => ((⟪z.u, x⟫ : ℂ) + t * (⟪z.v, x⟫ : ℂ)) ^ n) := by
    have bin : (fun x => ((⟪z.u, x⟫ : ℂ) + t * (⟪z.v, x⟫ : ℂ)) ^ n) =
        ∑ j ∈ range (n+1), t ^ (n-j) • f j := by
      ext x : 1
      rw [add_pow, Finset.sum_apply]
      apply sum_congr rfl
      intro j _
      simp only [f, Pi.smul_apply, smul_eq_mul, mul_pow]
      ring
    simp only [bin, Q, eval_finsetSum, eval_mul, eval_pow, eval_X, eval_C, map_sum, map_smul,
      smul_eq_mul]
  have same : Q = P := by
    apply eq_of_infinite_eval_eq
    refine (Set.infinite_range_of_injective Complex.ofReal_injective).mono ?_
    rintro _ ⟨t, rfl⟩
    change Q.eval _ = P.eval _
    rw [eval, ← eq]
    have real (g : Space → ℝ) : extend F (fun x => (g x : ℂ)) = (F g : ℂ) := by
      apply Complex.ext <;> simp [extend]
      exact map_zero F
    rw [← real]
    simp [inner_add_left, real_inner_smul_left]
  exact (eval Complex.I).symm.trans (by rw [same])

private def test (n : ℕ) (x : Space) : (Space → ℝ) →ₗ[ℝ] ℝ :=
  (LinearMap.proj x).comp (Rotation.laplacian dimension) +
    (((n : ℝ)+1) * (n+2)) • LinearMap.proj x

private theorem test_linear (x : Space) (hx : ‖x‖ = 1) (v : Space) :
    test 0 x (fun y => ⟪v, y⟫) = 0 := by
  by_cases h : v = 0
  · rw [show (fun y => ⟪v, y⟫) = 0 by ext; simp [h], map_zero]
  let a : UnitNode Space := ⟨NormedSpace.normalize v, NormedSpace.norm_normalize h⟩
  have he : (fun y => ⟪v, y⟫) = ‖v‖ • (fun y => ⟪a.val,y⟫) := by
    ext y
    rw [Pi.smul_apply, smul_eq_mul, ← real_inner_smul_left, show ‖v‖ • a.val = v from
      NormedSpace.norm_smul_normalize _]
  rw [he, map_smul]
  have e := Rotation.eigen dimension (n := 1) (Latitude.one dimension a) x hx
  simp [test, Rotation.laplacian_apply, e, h]
  ring

private theorem test_power (x : Space) (hx : ‖x‖ = 1) (v : Space) (k : ℕ) :
    test (k+1) x (fun y => ⟪v, y⟫ ^ (k+2)) =
      ((k:ℝ)+2) * (k+1) * ‖v‖ ^ 2 * ⟪v, x⟫ ^ k := by
  by_cases h : v = 0
  · rw [show (fun y => ⟪v, y⟫ ^ (k+2)) = 0 by ext; simp [h], map_zero]
    simp [h]
  let a : UnitNode Space := ⟨NormedSpace.normalize v, NormedSpace.norm_normalize h⟩
  have he (y) : ⟪v, y⟫ = ‖v‖ * ⟪a.val,y⟫ := by
    rw [← real_inner_smul_left, show ‖v‖ • a.val = v from NormedSpace.norm_smul_normalize _]
  have eq : (fun y => ⟪v, y⟫ ^ (k+2)) = ‖v‖ ^ (k+2) • (⇑(innerₗ Space a.val) ^ (k+2)) := by
    ext y
    rw [he]
    simp [mul_pow]
  rw [eq, map_smul, he]
  simp only [test, LinearMap.add_apply, LinearMap.comp_apply, LinearMap.proj_apply,
    LinearMap.smul_apply, Latitude.laplacian_pow dimension a k x hx, smul_eq_mul, Pi.pow_apply,
    innerₗ_apply_apply, Nat.cast_succ, mul_pow]
  ring

private theorem null_test (n : ℕ) (x : Space) (hx : ‖x‖ = 1) (z : NullDirection) :
    extend (test n x) (fun y => z.coord y ^ (n+1)) = 0 := by
  cases n with
  | zero =>
    refine (continue_power _ _ _ 0 (fun t => ?_)).trans eval_zero
    simpa using congrArg Complex.ofReal (test_linear x hx (z.u + t • z.v))
  | succ k =>
    let P : ℂ[X] := C (((k:ℂ)+2) * (k+1) * (‖z.u‖ : ℂ)^2) * (1 + X ^ 2) *
      (C (⟪z.u,x⟫ : ℂ) + X * C (⟪z.v,x⟫ : ℂ)) ^ k
    refine (continue_power _ _ _ P (fun t => ?_)).trans ?_
    · rw [test_power x hx, norm_add_sq_real, real_inner_smul_right, z.orthogonal, norm_smul,
        Real.norm_eq_abs, mul_pow, sq_abs, z.equal_norm, inner_add_left, real_inner_smul_left]
      simp only [P, eval_mul, eval_add, eval_C, eval_X, eval_pow, eval_one, z.equal_norm]
      push_cast
      ring
    simp [P, Complex.I_sq]

private theorem null_mem (z : NullDirection) (k : ℕ) :
    (fun x => (z.coord x ^ k).re) ∈ space Space k ∧
    (fun x => (z.coord x ^ k).im) ∈ space Space k := by
  induction k with
  | zero =>
    simpa using And.intro (const_mem (V := Space) (n := 0) 1)
      (const_mem (V := Space) (n := 0) 0)
  | succ k ih =>
    have lin (u : Space) : (fun x => ⟪u,x⟫) ∈ space Space 1 := by
      rw [space_one]
      exact ⟨0, innerₗ Space u, by simp⟩
    have re (x) : (z.coord x).re = ⟪z.u,x⟫ := by simp [z.coord_apply]
    have im (x) : (z.coord x).im = ⟪z.v,x⟫ := by simp [z.coord_apply]
    simp only [pow_succ, Complex.mul_re, Complex.mul_im, re, im]
    exact ⟨(space _ _).sub_mem (mul_mem ih.1 (lin _)) (mul_mem ih.2 (lin _)),
      (space _ _).add_mem (mul_mem ih.1 (lin _)) (mul_mem ih.2 (lin _))⟩

theorem null_layer (z : NullDirection) (n : ℕ) :
    Band.Layer n (fun x => (z.coord x ^ (n+1)).re) ∧
    Band.Layer n (fun x => (z.coord x ^ (n+1)).im) := by
  refine ⟨Rotation.layer_of_eigen dimension (null_mem z _).1 (fun x hx => ?_),
    Rotation.layer_of_eigen dimension (null_mem z _).2 (fun x hx => ?_)⟩
  · have h := congrArg Complex.re (null_test n x hx z)
    simp only [extend, test, LinearMap.coe_mk, AddHom.coe_mk, LinearMap.add_apply,
      LinearMap.comp_apply, LinearMap.proj_apply, LinearMap.smul_apply, smul_eq_mul,
      Complex.zero_re] at h
    linear_combination h
  · have h := congrArg Complex.im (null_test n x hx z)
    simp only [extend, test, LinearMap.coe_mk, AddHom.coe_mk, LinearMap.add_apply,
      LinearMap.comp_apply, LinearMap.proj_apply, LinearMap.smul_apply, smul_eq_mul,
      Complex.zero_im] at h
    linear_combination h

end
end Max.Hypotheses.PolyMax.Spatial.Exterior
