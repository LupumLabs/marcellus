import Max.Hypotheses.PolyMax.Lone.Dual.Rigid
import Mathlib.Analysis.Calculus.Deriv.MeanValue

/-! # A well at an equilibrium

Sites in space are indexed by any finite type. At an equilibrium z at
which the second derivative of the potential is positive on the nonzero
vectors of a subspace S, the potential has a local minimum along S
(`Dual.well`).

The second derivative at z is positive on the unit sphere of S, which is
compact, and it is continuous in the point, so it stays positive there at
the points near z. Being homogeneous of degree 2, it is then nonnegative
on S near z. Along a short segment from z in a direction of S the
potential is a function of one variable whose derivative vanishes at z
and whose second derivative is nonnegative, so it increases.
-/

namespace Max.Hypotheses.PolyMax.Lone.Dual

open Electrostatics Filter Topology Metric Set

set_option autoImplicit false
noncomputable section

variable {κ : Type*} [Fintype κ] {s : κ → Space} {t : κ → ℝ} {z : Space}
  {S : Submodule ℝ Space}

/-- Away from the sites the potential is twice continuously differentiable. -/
private theorem smooth (t : κ → ℝ) {y : Space} (away : ∀ i, y ≠ s i) :
    ContDiffAt ℝ 2 (Kelvin.potential s t) y :=
  ContDiffAt.sum fun i _ =>
    contDiffAt_const.div (contDiffAt_id.dist ℝ contDiffAt_const (away i))
      (dist_ne_zero.mpr (away i))

/-- A bilinear form is homogeneous of degree 2 on the diagonal. -/
private theorem scale (B : Space →L[ℝ] Space →L[ℝ] ℝ) (c : ℝ) (u : Space) :
    B (c • u) (c • u) = c ^ 2 * B u u := by
  simp only [map_smul,FunLike.coe_smul,Pi.smul_apply,smul_eq_mul]
  ring

/-- A function with a nonnegative derivative on [0, 1] increases there. -/
private theorem rise {f f' : ℝ → ℝ} (h : ∀ τ ∈ Icc (0 : ℝ) 1, HasDerivAt f (f' τ) τ)
    (pos : ∀ τ ∈ Icc (0 : ℝ) 1, 0 ≤ f' τ) : MonotoneOn f (Icc 0 1) :=
  monotoneOn_of_deriv_nonneg (convex_Icc 0 1)
    (fun τ hτ => (h τ hτ).continuousAt.continuousWithinAt)
    (fun τ hτ => (h τ (interior_subset hτ)).differentiableAt.differentiableWithinAt)
    fun τ hτ => by rw [(h τ (interior_subset hτ)).deriv]; exact pos τ (interior_subset hτ)

/-- A function whose derivative vanishes at 0 and has a nonnegative derivative on [0, 1] takes
at 1 at least its value at 0. -/
private theorem convex {f f' f'' : ℝ → ℝ} (h1 : ∀ τ ∈ Icc (0 : ℝ) 1, HasDerivAt f (f' τ) τ)
    (h2 : ∀ τ ∈ Icc (0 : ℝ) 1, HasDerivAt f' (f'' τ) τ) (zero : f' 0 = 0)
    (pos : ∀ τ ∈ Icc (0 : ℝ) 1, 0 ≤ f'' τ) : f 0 ≤ f 1 := by
  have l : (0 : ℝ) ∈ Icc (0 : ℝ) 1 := ⟨le_rfl,zero_le_one⟩
  have r : (1 : ℝ) ∈ Icc (0 : ℝ) 1 := ⟨zero_le_one,le_rfl⟩
  exact rise h1 (fun τ hτ => zero.symm.le.trans (rise h2 pos l hτ hτ.1)) l r zero_le_one

/-- At an equilibrium at which the second derivative of the potential is positive on the
nonzero vectors of a subspace S, the potential has a local minimum along S: it is at least
its value at the equilibrium at the points z + a with a in S near 0. -/
theorem well (eq : Equilibrium s t z)
    (hess : ∀ a ∈ S, a ≠ 0 → 0 < iteratedFDeriv ℝ 2 (Kelvin.potential s t) z ![a, a]) :
    ∀ᶠ a in 𝓝 (0 : Space), a ∈ S →
      Kelvin.potential s t z ≤ Kelvin.potential s t (z + a) := by
  set U := Kelvin.potential s t with hU
  set H := fderiv ℝ (fderiv ℝ U)
  have two (a : Space) : iteratedFDeriv ℝ 2 U z ![a, a] = H z a a := by
    rw [iteratedFDeriv_two_apply]
    rfl
  have hH : ContinuousAt H z :=
    (((smooth t eq.1).fderiv_right (m := 1) (by norm_num)).fderiv_right (m := 0)
      (by norm_num)).continuousAt
  have hK : IsCompact ((S : Set Space) ∩ sphere 0 1) :=
    (isCompact_sphere 0 1).inter_left S.closed_of_finiteDimensional
  have open_pos (u : Space) (hu : u ∈ (S : Set Space) ∩ sphere 0 1) :
      ∀ᶠ p : Space × Space in 𝓝 (z, u), 0 < H p.1 p.2 p.2 := by
    have c : ContinuousAt (fun p : Space × Space => H p.1 p.2 p.2) (z, u) :=
      ((hH.comp continuousAt_fst).clm_apply continuousAt_snd).clm_apply continuousAt_snd
    have u0 : u ≠ 0 := by
      rintro rfl
      simp at hu
    exact c.eventually (lt_mem_nhds (by show 0 < H z u u; rw [← two]; exact hess u hu.1 u0))
  have near : ∀ᶠ y in 𝓝 z, (∀ i, y ≠ s i) ∧ ∀ u ∈ (S : Set Space) ∩ sphere 0 1, 0 < H y u u :=
    (eventually_all.mpr fun i => eventually_ne_nhds (eq.1 i)).and
      (hK.eventually_forall_of_forall_eventually open_pos)
  obtain ⟨δ,hδ,hb⟩ := eventually_nhds_iff_ball.mp near
  have nonneg {y : Space} (hy : y ∈ ball z δ) {a : Space} (ha : a ∈ S) : 0 ≤ H y a a := by
    rcases eq_or_ne a 0 with rfl | a0
    · simp
    · have n : ‖a‖ ≠ 0 := norm_ne_zero_iff.mpr a0
      have e : a = ‖a‖ • (‖a‖⁻¹ • a) := by rw [smul_smul,mul_inv_cancel₀ n,one_smul]
      have mem : ‖a‖⁻¹ • a ∈ (S : Set Space) ∩ sphere 0 1 :=
        ⟨S.smul_mem _ ha,by simp [norm_smul,n]⟩
      rw [e,scale]
      exact mul_nonneg (sq_nonneg _) ((hb y hy).2 _ mem).le
  refine eventually_nhds_iff_ball.mpr ⟨δ,hδ,fun a ha hS => ?_⟩
  have seg {τ : ℝ} (hτ : τ ∈ Icc (0 : ℝ) 1) : z + τ • a ∈ ball z δ :=
    (convex_ball z δ).add_smul_mem (mem_ball_self hδ) (by simpa using ha) hτ
  have line (τ : ℝ) : HasDerivAt (fun τ : ℝ => z + τ • a) a τ := by
    have d := ((hasDerivAt_id' τ).smul_const a).const_add z
    rwa [one_smul] at d
  have first {τ : ℝ} (hτ : τ ∈ Icc (0 : ℝ) 1) :
      HasDerivAt (fun τ : ℝ => U (z + τ • a)) (fderiv ℝ U (z + τ • a) a) τ := by
    have d := ((smooth t (hb _ (seg hτ)).1).differentiableAt (by norm_num)).hasFDerivAt
    exact d.comp_hasDerivAt τ (line τ)
  have second {τ : ℝ} (hτ : τ ∈ Icc (0 : ℝ) 1) :
      HasDerivAt (fun τ : ℝ => fderiv ℝ U (z + τ • a) a) (H (z + τ • a) a a) τ := by
    have d := (((smooth t (hb _ (seg hτ)).1).fderiv_right (m := 1) (by norm_num)).differentiableAt
      (by norm_num)).hasFDerivAt.comp_hasDerivAt τ (line τ)
    simpa using d.clm_apply (hasDerivAt_const τ a)
  have zero : fderiv ℝ U (z + (0 : ℝ) • a) a = 0 := by
    rw [zero_smul,add_zero,hU,fderiv_kelvin_potential eq.1,eq.2]
    simp
  simpa using convex (f := fun τ : ℝ => U (z + τ • a)) (fun τ hτ => first hτ)
    (fun τ hτ => second hτ) zero fun τ hτ => nonneg (seg hτ) hS

end

end Max.Hypotheses.PolyMax.Lone.Dual
