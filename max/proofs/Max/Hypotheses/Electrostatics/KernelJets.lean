import Max.Hypotheses.Electrostatics.KernelRotation

/-! # Conditional counts from first jets or complementary annihilators

The differential of a spherical restriction lives on its tangent plane.
This gives three real data per site including the value. Injectivity on
the outer kernel and noncoexistence of complementary annihilators are
separate sufficient conditions. Neither is assumed to follow from a rule.
-/

namespace Max.Hypotheses.Electrostatics.SpherePolynomial.RepresentedKernel

set_option autoImplicit false
noncomputable section

open Module NormedSpace
open scoped RealInnerProductSpace

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    [FiniteDimensional ℝ V] {ι κ : Type*} {m j : ℕ}

/-- The two-dimensional tangent plane when the ambient dimension is three. -/
abbrev Tangent (x : UnitNode V) := (ℝ ∙ x.val)ᗮ

private theorem tangent_congr {f g : V → ℝ} (hf : f ∈ space V m) (hg : g ∈ space V m)
    (he : ∀ x : UnitNode V, f x.val = g x.val) (x : UnitNode V) (v : Tangent x) :
    fderiv ℝ f x.val v.val = fderiv ℝ g x.val v.val := by
  by_cases h : v.val = 0
  · simp [h]
  let u := NormedSpace.normalize v.val
  have hu : ‖u‖ = 1 := norm_normalize h
  have hx : ⟪x.val, u⟫ = 0 := by
    have ho := Submodule.mem_orthogonal_singleton_iff_inner_right.mp v.property
    simp [u, NormedSpace.normalize, real_inner_smul_right, ho]
  let γ (t : ℝ) := Real.cos t • x.val + Real.sin t • u
  have hγ (t : ℝ) : ‖γ t‖ = 1 := by
    apply (sq_eq_sq₀ (norm_nonneg _) zero_le_one).mp
    simp only [γ, norm_add_sq_real, real_inner_smul_left, real_inner_smul_right, hx,
      mul_zero, add_zero, norm_smul, Real.norm_eq_abs, hu, x.property, mul_one, sq_abs, one_pow]
    rw [add_comm, Real.sin_sq_add_cos_sq]
  have h0 : γ 0 = x.val := by simp [γ]
  have hd : HasDerivAt γ u 0 := by
    simpa using! ((Real.hasDerivAt_cos 0).smul_const x.val).fun_add
      ((Real.hasDerivAt_sin 0).smul_const u)
  have eq : f ∘ γ = g ∘ γ := funext fun t => he ⟨γ t, hγ t⟩
  have df := (Rotation.differentiable hf (γ 0)).hasFDerivAt.comp_hasDerivAt 0 hd
  have dg := (Rotation.differentiable hg (γ 0)).hasFDerivAt.comp_hasDerivAt 0 hd
  rw [eq] at df
  have same := df.unique dg
  rw [h0] at same
  simpa only [u, ← map_smul, norm_smul_normalize] using congrArg (‖v.val‖ • ·) same

private def differential (x : UnitNode V) (g : restrictions V m) : Dual ℝ (Tangent x) :=
  (fderiv ℝ g.property.choose x.val).toLinearMap.domRestrict (Tangent x)

private theorem differential_apply (x : UnitNode V) {f : V → ℝ} (hf : f ∈ space V m)
    (v : Tangent x) : differential x (restrict hf) v = fderiv ℝ f x.val v.val :=
  tangent_congr (restrict hf).property.choose_spec.1 hf
    (fun y => congrFun (restrict hf).property.choose_spec.2 y) x v

/-- Each component is the value together with the differential on the tangent plane. -/
def firstJet (y : ι → UnitNode V) (m : ℕ) :
    restrictions V m →ₗ[ℝ] ((i : ι) → ℝ × Dual ℝ (Tangent (y i))) where
  toFun g i := (g.val (y i), differential (y i) g)
  map_add' := by
    rintro ⟨_, f, hf, rfl⟩ ⟨_, g, hg, rfl⟩
    funext i
    refine Prod.ext rfl (LinearMap.ext fun v => ?_)
    change differential (y i) (restrict ((space V m).add_mem hf hg)) v =
      differential (y i) (restrict hf) v + differential (y i) (restrict hg) v
    rw [differential_apply, differential_apply, differential_apply,
      fderiv_add (Rotation.differentiable hf _) (Rotation.differentiable hg _)]
    rfl
  map_smul' := by
    rintro r ⟨_, f, hf, rfl⟩
    funext i
    refine Prod.ext rfl (LinearMap.ext fun v => ?_)
    change differential (y i) (restrict ((space V m).smul_mem r hf)) v =
      r • differential (y i) (restrict hf) v
    rw [differential_apply, differential_apply,
      fderiv_const_smul (Rotation.differentiable hf _)]
    rfl

theorem firstJet_restrict (y : ι → UnitNode V) {f : V → ℝ} (hf : f ∈ space V m)
    (i : ι) (v : Tangent (y i)) :
    (firstJet y m (restrict hf) i).1 = f (y i).val ∧
    (firstJet y m (restrict hf) i).2 v = fderiv ℝ f (y i).val v.val :=
  ⟨rfl, differential_apply (y i) hf v⟩

theorem firstJet_dimension [Fintype ι] (dim : finrank ℝ V = 3) (y : ι → UnitNode V) :
    finrank ℝ ((i : ι) → ℝ × Dual ℝ (Tangent (y i))) = 3 * Fintype.card ι := by
  haveI : Fact (finrank ℝ V = 2 + 1) := ⟨dim⟩
  have h (i : ι) : finrank ℝ (Tangent (y i)) = 2 :=
    Submodule.finrank_orthogonal_span_singleton
      (norm_ne_zero_iff.mp (by rw [(y i).property]; exact one_ne_zero))
  simp [finrank_pi_fintype, finrank_prod, Subspace.dual_finrank_eq, h, Nat.mul_comm]

variable {x : κ → UnitNode V} {y : ι → UnitNode V} {p : V → ℝ}

/-- The full space of degree-allowed multiples embeds in the outer kernel. -/
theorem outer_kernel_lower (dim : finrank ℝ V = 3) (hj : j ≤ m) (hp : p ∈ space V j)
    (active : ¬ ∀ z, ‖z‖ = 1 → p z = 0) (zero : ∀ i, p (x i).val = 0) :
    (m - j + 1) ^ 2 ≤ finrank ℝ (sample x m).ker := by
  haveI := (restrictions_dimension dim m).1
  have le : restrictions V (j+(m-j)) ≤ restrictions V m :=
    Submodule.map_mono (mono (by omega))
  let A := (Submodule.inclusion le).comp (multiply hp (m-j))
  have hA (f) : A f ∈ (sample x m).ker := by
    apply LinearMap.mem_ker.mpr
    funext i
    change p (x i).val * f.val (x i) = 0
    rw [zero, zero_mul]
  have hinj : Function.Injective A :=
    (Submodule.inclusion_injective le).comp (multiply_injective dim hp active _)
  have hinj' : Function.Injective (A.codRestrict _ hA) :=
    fun _ _ he => hinj (congrArg Subtype.val he)
  simpa only [restrictions_finrank dim] using LinearMap.finrank_le_finrank_of_injective hinj'

variable [Fintype ι]

/-- The detection premise concerns the entire kernel, including linear
combinations of multiples of a given annihilator. -/
theorem firstJet_kernel_upper (dim : finrank ℝ V = 3)
    (detect : Function.Injective ((firstJet y m).domRestrict (sample x m).ker)) :
    finrank ℝ (sample x m).ker ≤ 3 * Fintype.card ι :=
  (LinearMap.finrank_le_finrank_of_injective detect).trans_eq (firstJet_dimension dim y)

/-- First-jet detection suffices for the constant one third. -/
theorem firstJet_bound (dim : finrank ℝ V = 3) (hj : j ≤ m) (hp : p ∈ space V j)
    (active : ¬ ∀ z, ‖z‖ = 1 → p z = 0) (zero : ∀ i, p (x i).val = 0)
    (detect : Function.Injective ((firstJet y m).domRestrict (sample x m).ker)) :
    (m - j + 1) ^ 2 ≤ 3 * Fintype.card ι :=
  (outer_kernel_lower dim hj hp active zero).trans (firstJet_kernel_upper dim detect)

/-- Noncoexistence is a hypothesis about two independent polynomials.
The inner polynomial vanishes at every site, even at zeros of the outer one. -/
def NoComplementaryAnnihilators (x : κ → UnitNode V) (y : ι → UnitNode V) (m : ℕ) : Prop :=
  ∀ j d : ℕ, j + d ≤ m → ∀ p ∈ space V j, (¬ ∀ z, ‖z‖ = 1 → p z = 0) →
    (∀ i, p (x i).val = 0) → ∀ g ∈ space V d, (∀ i, g (y i).val = 0) →
      ∀ z, ‖z‖ = 1 → g z = 0

/-- Excluding complementary annihilators suffices for the constant one. -/
theorem complementary_bound (dim : finrank ℝ V = 3) (hj : j ≤ m) (hp : p ∈ space V j)
    (active : ¬ ∀ z, ‖z‖ = 1 → p z = 0) (zero : ∀ i, p (x i).val = 0)
    (exclude : NoComplementaryAnnihilators x y m) :
    (m - j + 1) ^ 2 ≤ Fintype.card ι := by
  have grid : Unisolvent (fun i => (y i).val) (m - j) :=
    exclude j (m - j) (by omega) p hp active zero
  exact grid.card_bound (fun i => (y i).property) dim

/-- A strict deficit already supplies a nonzero complementary polynomial. -/
theorem inner_annihilator_of_few (dim : finrank ℝ V = 3)
    (few : Fintype.card ι < (m - j + 1) ^ 2) (y : ι → UnitNode V) :
    ∃ g ∈ space V (m - j), (∀ i, g (y i).val = 0) ∧ ¬ ∀ z, ‖z‖ = 1 → g z = 0 := by
  by_contra h
  have grid : Unisolvent (fun i => (y i).val) (m - j) :=
    fun g hg hz => by_contra fun hn => h ⟨g, hg, hz, hn⟩
  exact few.not_ge (grid.card_bound (fun i => (y i).property) dim)

end
end Max.Hypotheses.Electrostatics.SpherePolynomial.RepresentedKernel
