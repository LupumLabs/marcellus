import Max.Hypotheses.Electrostatics.KernelJets
import Max.Hypotheses.Electrostatics.TwoShellSites

/-! # Failure of detection by values on the eighteen-site configuration

Use the signed axes and the signed pairs of the two-shell rule. At each
inner direction the missing coordinate gives a tangent direction, and
the differential of the cubic in that direction is nonzero.
-/

namespace Max.Hypotheses.Electrostatics.SpherePolynomial.RepresentedKernel.JetControl

set_option autoImplicit false
noncomputable section

open TwoShell

abbrev Ambient := EuclideanSpace ℝ (Fin 3)
abbrev Axis := Fin 3 × Bool
abbrev Edge := Fin 3 × Bool × Bool

def outer (i : Axis) : UnitNode Ambient :=
  ⟨WithLp.toLp 2 (node (2 / 13) (.inl i)), by
    apply (sq_eq_sq₀ (norm_nonneg _) zero_le_one).mp
    rw [EuclideanSpace.real_norm_sq_eq, one_pow]
    exact radius_axis (2 / 13) i⟩

def inner (i : Edge) : UnitNode Ambient :=
  ⟨WithLp.toLp 2 (node 1 (.inr i)), by
    apply (sq_eq_sq₀ (norm_nonneg _) zero_le_one).mp
    rw [EuclideanSpace.real_norm_sq_eq, one_pow]
    exact radius_edge zero_le_one _⟩

/-- The unit directions rescale to the physical inner points. -/
theorem physical_inner (i : Edge) :
    Real.sqrt (2 / 13) • (inner i).val = (WithLp.toLp 2 (node (2 / 13) (.inr i)) : Ambient) := by
  have hs : scale (2 / 13) = Real.sqrt (2 / 13) * scale 1 := by
    unfold scale
    rw [← Real.sqrt_mul (by norm_num : 0 ≤ (2 : ℝ) / 13)]
    norm_num
  have he (b : Bool) : signed (scale (2 / 13)) b =
      Real.sqrt (2 / 13) * signed (scale 1) b := by
    cases b <;> simp [signed, hs]
  obtain ⟨i, s, r⟩ := i
  ext j
  fin_cases i <;> fin_cases j <;> simp [inner, node, he]

def coord (i : Fin 3) (x : Ambient) : ℝ := x i

theorem coord_mem (i : Fin 3) : coord i ∈ space Ambient 1 := by
  rw [space_one]
  exact ⟨0, (EuclideanSpace.proj i).toLinearMap, fun _ => (zero_add _).symm⟩

def xy := coord 0 * coord 1
def xyz := xy * coord 2

theorem xy_mem : xy ∈ space Ambient 2 := mul_mem (coord_mem 0) (coord_mem 1)
theorem xyz_mem : xyz ∈ space Ambient 3 := mul_mem xy_mem (coord_mem 2)

theorem xy_outer (i : Axis) : xy (outer i).val = 0 := by
  obtain ⟨i, s⟩ := i
  fin_cases i <;> simp [xy, coord, outer, node]

theorem xyz_outer (i : Axis) : xyz (outer i).val = 0 := by
  simp [xyz, xy_outer]

theorem xyz_inner (i : Edge) : xyz (inner i).val = 0 := by
  obtain ⟨i, s, r⟩ := i
  fin_cases i <;> simp [xyz, xy, coord, inner, node]

theorem xyz_harmonic : laplacian (X 1 1 1) = 0 := by
  simp [laplacian_X, laplaceMono, second]

theorem xyz_eval (x : Ambient) : eval x.ofLp (X 1 1 1) = xyz x := by
  simp [eval_X, monomial, xyz, xy, coord]

theorem xyz_physical (i : Edge) : eval (node (2 / 13) (.inr i)) (X 1 1 1) = 0 := by
  obtain ⟨i, s, r⟩ := i
  fin_cases i <;> simp [eval_X, monomial, node]

def missing (i : Edge) : Tangent (inner i) :=
  ⟨EuclideanSpace.single i.1 1, by
    apply Submodule.mem_orthogonal_singleton_iff_inner_left.mpr
    obtain ⟨i, s, r⟩ := i
    fin_cases i <;> simp [EuclideanSpace.inner_single_left, inner, node]⟩

private theorem coord_deriv (i : Fin 3) (u v : Ambient) :
    fderiv ℝ (coord i) u v = v i := by
  change fderiv ℝ (⇑(EuclideanSpace.proj i : Ambient →L[ℝ] ℝ)) u v = _
  rw [ContinuousLinearMap.fderiv]
  rfl

private theorem xyz_deriv (u v : Ambient) :
    fderiv ℝ xyz u v = u 0 * u 1 * v 2 + u 2 * (u 0 * v 1 + u 1 * v 0) := by
  rw [xyz, fderiv_mul (Rotation.differentiable xy_mem _)
    (Rotation.differentiable (coord_mem 2) _), xy,
    fderiv_mul (Rotation.differentiable (coord_mem 0) _)
      (Rotation.differentiable (coord_mem 1) _)]
  simp only [add_apply, smul_apply, coord_deriv, smul_eq_mul]
  rfl

/-- A first derivative detects the cubic at every one of the twelve inner sites. -/
theorem xyz_jet (i : Edge) :
    (firstJet inner 3 (restrict xyz_mem) i).2 (missing i) ≠ 0 := by
  rw [(firstJet_restrict inner xyz_mem i (missing i)).2, xyz_deriv]
  have hs : scale 1 ≠ 0 := by unfold scale; positivity
  have hn (b : Bool) : signed (scale 1) b ≠ 0 := by cases b <;> simp [signed, hs]
  obtain ⟨i, s, r⟩ := i
  fin_cases i <;> simp [inner, missing, node, hn]

theorem xyz_ne_zero : restrict xyz_mem ≠ 0 := by
  intro h
  have hz := xyz_jet (0, true, true)
  rw [h, map_zero] at hz
  exact hz rfl

theorem xy_active : ¬ ∀ z, ‖z‖ = 1 → xy z = 0 := by
  intro h
  apply xyz_ne_zero
  refine Subtype.ext (funext fun z => ?_)
  change xy z.val * coord 2 z.val = 0
  rw [h _ z.property, zero_mul]

/-- The remaining degree-one factor does not vanish on every inner direction. -/
theorem z_not_inner_annihilator : ¬ ∀ i, coord 2 (inner i).val = 0 := by
  intro h
  have hs : scale 1 ≠ 0 := by unfold scale; positivity
  exact hs (by simpa [coord, inner, node, signed] using h (0, true, true))

/-- Inner values alone fail to detect the nonzero cubic in the outer kernel. -/
theorem values_not_injective :
    ¬ Function.Injective ((sample inner 3).domRestrict (sample outer 3).ker) := by
  intro inj
  let u : (sample outer 3).ker :=
    ⟨restrict xyz_mem, LinearMap.mem_ker.mpr (funext xyz_outer)⟩
  have hu : (sample inner 3).domRestrict (sample outer 3).ker u = 0 := funext xyz_inner
  have he := inj (hu.trans (map_zero _).symm)
  exact xyz_ne_zero (congrArg Subtype.val he)

end
end Max.Hypotheses.Electrostatics.SpherePolynomial.RepresentedKernel.JetControl
