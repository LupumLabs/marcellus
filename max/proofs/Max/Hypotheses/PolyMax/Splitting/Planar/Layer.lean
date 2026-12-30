import Max.Hypotheses.PolyMax.Energy.RootTest.Dimension

/-! # Directional derivatives of a homogeneous harmonic gradient

Each derivative is another homogeneous field with symmetric trace-free
derivative. The zero field is allowed so that differentiation can be
iterated without a nonvanishing proviso.
-/

namespace Max.Hypotheses.PolyMax.PlaneTarget

open Electrostatics Filter Topology MeasureTheory
open scoped RealInnerProductSpace

set_option autoImplicit false
noncomputable section

variable {f H : Space → Space} {x n : Space} {k : ℕ} {E : Submodule ℝ Space}

open Energy.RootTest

structure Layer (H : Space → Space) (k : ℕ) : Prop where
  analytic : ∀ y, AnalyticAt ℝ H y
  constraints : ∀ y, Constraints (fderiv ℝ H y)
  scale : ∀ r : ℝ, r ≠ 0 → ∀ y, H (r • y) = r ^ k • H y

theorem layer (a : Principal f x H k) : Layer H k :=
  ⟨a.analytic,fun y => ⟨a.symm y,a.trace y⟩,fun r _ => a.hom r⟩

namespace Layer

theorem euler (h : Layer H k) (y : Space) : direction H y y = (k : ℝ) • H y := by
  have d := (h.analytic _).differentiableAt.hasFDerivAt.comp_hasDerivAt 1
    ((hasDerivAt_id' (1 : ℝ)).smul_const y)
  have eq : (fun r : ℝ => r ^ k • H y) =ᶠ[𝓝 1] (H ∘ fun r : ℝ => r • y) :=
    (eventually_ne_nhds one_ne_zero).mono fun r hr => (h.scale r hr y).symm
  simpa [direction] using (d.congr_of_eventuallyEq eq).unique
    ((hasDerivAt_pow k (1 : ℝ)).smul_const (H y))

theorem lower (h : Layer H (k+1)) (b : Space) : Layer (direction H b) k := by
  refine ⟨fun y => ((ContinuousLinearMap.apply ℝ Space b).analyticAt _).comp
    (h.analytic y).fderiv,fun y => inherit_constraints (h.analytic y)
      (Eventually.of_forall h.constraints) b, ?_⟩
  intro r hr y
  have d := (h.analytic (r • y)).differentiableAt.hasFDerivAt.comp y
    ((hasFDerivAt_id (𝕜 := ℝ) y).const_smul r)
  have eq : (H ∘ (fun y : Space => r • y)) = r ^ (k+1) • H := funext (h.scale r hr)
  rw [eq] at d
  have l := DFunLike.congr_fun
    (d.unique ((h.analytic y).differentiableAt.hasFDerivAt.const_smul (r ^ (k+1)))) b
  change fderiv ℝ H (r • y) (r • b) = r ^ (k+1) • fderiv ℝ H y b at l
  rw [map_smul,pow_succ',mul_smul] at l
  exact smul_right_injective Space hr l

theorem constant (h : Layer H 0) : H = fun _ => H 0 := by
    funext y
    have ht : Tendsto (fun t : ℝ => t • y) (𝓝[≠] 0) (𝓝 0) := by
      simpa using! ((tendsto_id.mono_left nhdsWithin_le_nhds :
        Tendsto id (𝓝[≠] (0 : ℝ)) (𝓝 0)).smul (tendsto_const_nhds (x := y)))
    apply tendsto_nhds_unique_of_eventuallyEq tendsto_const_nhds
      ((h.analytic 0).continuousAt.tendsto.comp ht)
    filter_upwards [self_mem_nhdsWithin] with t ht
    exact (by simpa using (h.scale t ht y).symm)

theorem constant_deriv (h : Layer H 0) (b : Space) : direction H b = 0 := by
  rw [h.constant]
  funext y
  simp [direction]

theorem swap (h : Layer H k) (y b v : Space) :
    fderiv ℝ (direction H b) y v = fderiv ℝ (direction H v) y b := by
  have d := (h.analytic y).fderiv.differentiableAt.hasFDerivAt
  rw [direction, direction,
    ((ContinuousLinearMap.apply ℝ Space b).hasFDerivAt.comp y d).fderiv,
    ((ContinuousLinearMap.apply ℝ Space v).hasFDerivAt.comp y d).fderiv]
  exact (h.analytic y).contDiffAt.isSymmSndFDerivAt_of_omega.eq v b

end Layer

end
end Max.Hypotheses.PolyMax.PlaneTarget
