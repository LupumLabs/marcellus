import Max.Hypotheses.Electrostatics.KernelSphereEnergySpace
import Max.Hypotheses.Electrostatics.KernelRotationCasimir

/-! # Bounded rotation generators on spherical restrictions -/

namespace Max.Hypotheses.Electrostatics.SpherePolynomial.RepresentedKernel.SphereEnergy

set_option autoImplicit false
noncomputable section

open MeasureTheory Module Finset

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
  [FiniteDimensional ℝ V] [MeasurableSpace V] [BorelSpace V]
  {n d L : ℕ} (dim : finrank ℝ V = 3)

omit [FiniteDimensional ℝ V] [MeasurableSpace V] [BorelSpace V] in
private theorem representative (u : restrictions V n) :
    ∃ f, ∃ hf : f ∈ space V n, restrict hf = u := by
  obtain ⟨_, f, hf, e⟩ := u
  exact ⟨f, hf, Subtype.ext e⟩

private def derive (i : Fin 3) (u : restrictions V n) : restrictions V n :=
  restrict (Rotation.mem dim i (representative u).choose_spec.choose)

omit [MeasurableSpace V] [BorelSpace V] in
private theorem derive_restrict (i : Fin 3) {f : V → ℝ} (hf : f ∈ space V n) :
    derive dim i (restrict hf) = restrict (Rotation.mem dim i hf) := by
  have h := (representative (restrict hf)).choose_spec
  apply Subtype.ext
  funext x
  exact Rotation.congr_sphere dim i h.choose hf
    (fun z hz => congrFun (congrArg Subtype.val h.choose_spec) ⟨z,hz⟩) x.val x.property

private def rotation (n : ℕ) (i : Fin 3) : restrictions V n →L[ℝ] restrictions V n := by
  haveI := (restrictions_dimension dim n).1
  refine LinearMap.toContinuousLinearMap ?_
  refine ⟨⟨derive dim i, ?_⟩, ?_⟩
  · rintro ⟨_,f,hf,rfl⟩ ⟨_,g,hg,rfl⟩
    change derive dim i (restrict ((space V _).add_mem hf hg)) =
      derive dim i (restrict hf) + derive dim i (restrict hg)
    rw [derive_restrict, derive_restrict, derive_restrict]
    apply Subtype.ext
    funext x
    exact congrFun (map_add (Rotation.X dim i) f g) x.val
  · rintro c ⟨_,f,hf,rfl⟩
    change derive dim i (restrict ((space V _).smul_mem c hf)) = c • derive dim i (restrict hf)
    rw [derive_restrict, derive_restrict]
    apply Subtype.ext
    funext x
    exact congrFun (map_smul (Rotation.X dim i) c f) x.val

/-- The scalar generator acts only on the second factor of a product. -/
def generator (n : ℕ) (i : Fin 4) : restrictions V n →L[ℝ] restrictions V n :=
  Fin.cases ((1/2 : ℝ) • ContinuousLinearMap.id ℝ (restrictions V n)) (rotation dim n) i

theorem generator_zero (u : restrictions V n) : generator dim n 0 u = (1/2 : ℝ) • u := rfl

theorem generator_succ (i : Fin 3) {f : V → ℝ} (hf : f ∈ space V n) :
    generator dim n i.succ (restrict hf) = restrict (Rotation.mem dim i hf) :=
  derive_restrict dim i hf

theorem generator_bound (n : ℕ) (i : Fin 4) : ‖generator dim n i‖ ≤ (n : ℝ)+1 := by
  apply ContinuousLinearMap.opNorm_le_bound _ (by positivity)
  intro u
  cases i using Fin.cases with
  | zero =>
    rw [generator_zero, norm_smul, Real.norm_eq_abs, abs_of_pos (by norm_num)]
    exact mul_le_mul_of_nonneg_right (by linarith [(Nat.cast_nonneg (α := ℝ) n)]) (norm_nonneg _)
  | succ i =>
    obtain ⟨f,hf,rfl⟩ := representative u
    rw [generator_succ]
    apply le_of_sq_le_sq _ (by positivity)
    rw [mul_pow, ← real_inner_self_eq_norm_sq, ← real_inner_self_eq_norm_sq]
    exact Rotation.bound dim i hf

theorem generator_product (i : Fin 4) (u : restrictions V d) (v : restrictions V L) :
    generator dim (d+L) i (product u v) =
      product ((if i = 0 then 0 else generator dim d i) u) v + product u (generator dim L i v) := by
  cases i using Fin.cases with
  | zero =>
    rw [if_pos rfl, generator_zero, generator_zero]
    apply Subtype.ext
    funext x
    change (1/2 : ℝ) * (u.val x * v.val x) =
      0 * v.val x + u.val x * ((1/2 : ℝ) * v.val x)
    ring
  | succ i =>
    rw [if_neg (Fin.succ_ne_zero i)]
    obtain ⟨f,hf,rfl⟩ := representative u
    obtain ⟨g,hg,rfl⟩ := representative v
    rw [show product (restrict hf) (restrict hg) = restrict (mul_mem hf hg) from rfl,
      generator_succ, generator_succ, generator_succ]
    apply Subtype.ext
    funext x
    exact congrFun (Rotation.mul dim i hf hg) x.val

theorem generator_skew (i : Fin 3) (u v : restrictions V L) :
    inner ℝ (generator dim L i.succ u) v = -inner ℝ u (generator dim L i.succ v) := by
  obtain ⟨f,hf,rfl⟩ := representative u
  obtain ⟨g,hg,rfl⟩ := representative v
  rw [generator_succ, generator_succ]
  exact Rotation.skew dim i hf hg

theorem generator_eigen {f : V → ℝ} (hf : HarmonicLayer n f) (hm : f ∈ space V L)
    (u : restrictions V L) :
    ∑ i, sign i * inner ℝ (generator dim L i (generator dim L i u)) (restrict hm) =
      ((n : ℝ)+1/2)^2 * inner ℝ u (restrict hm) := by
  have eq : ∑ i : Fin 3, generator dim L i.succ (generator dim L i.succ (restrict hm)) =
      (-(n : ℝ) * (n + 1)) • restrict hm := by
    apply Subtype.ext
    funext x
    simp only [generator_succ, Submodule.coe_sum, Finset.sum_apply,
      Submodule.coe_smul_of_tower, Pi.smul_apply, smul_eq_mul]
    exact Rotation.eigen dim hf x.val x.property
  have symm (i : Fin 3) :
      inner ℝ (generator dim L i.succ (generator dim L i.succ u)) (restrict hm) =
        inner ℝ u (generator dim L i.succ (generator dim L i.succ (restrict hm))) := by
    rw [generator_skew, generator_skew, neg_neg]
  rw [Fin.sum_univ_succ]
  simp only [sign, if_true, Fin.succ_ne_zero, if_false, generator_zero, real_inner_smul_left,
    symm, ← Finset.mul_sum, ← inner_sum, eq, real_inner_smul_right]
  ring

end
end Max.Hypotheses.Electrostatics.SpherePolynomial.RepresentedKernel.SphereEnergy
