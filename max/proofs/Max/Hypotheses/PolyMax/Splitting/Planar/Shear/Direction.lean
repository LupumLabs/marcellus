import Max.Hypotheses.PolyMax.Splitting.Planar
import Max.Hypotheses.PolyMax.LocalSlice.Taylor

/-! # A direction common to all the leading planar terms

Vanishing on a plane forces every first derivative of a homogeneous
harmonic gradient to vanish there as well. Induction on degree rules
this out. Differentiating the radial pairing then uses symmetry and
Euler's identity to show that the pairing cannot vanish everywhere
on the plane either. Analyticity allows simultaneous avoidance.
-/

namespace Max.Hypotheses.PolyMax.Shear

open Electrostatics Filter Topology Set PlaneTarget Energy.RootTest
open scoped RealInnerProductSpace

set_option autoImplicit false
noncomputable section

variable {f H : Space → Space} {x v : Space} {E : Submodule ℝ Space} {k : ℕ}

private theorem zero_layer (lay : Layer H k) (dim : Module.finrank ℝ E = 2)
    (zero : ∀ y ∈ E, H y = 0) : ∀ y, H y = 0 := by
  induction k generalizing H with
  | zero =>
    intro y
    rw [lay.constant]
    exact zero _ E.zero_mem
  | succ k ih =>
    have flat (y) (hy : y ∈ E) : fderiv ℝ H y = 0 := by
      by_contra ne
      have sub : E ≤ LinearMap.ker (fderiv ℝ H y).toLinearMap := by
        intro u hu
        have h : HasDerivAt (H ∘ fun t : ℝ => y + t • u) (fderiv ℝ H y u) 0 := by
          simpa using (lay.analytic (y + (0:ℝ) • u)).differentiableAt.hasFDerivAt.comp_hasDerivAt
            (0:ℝ) (((hasDerivAt_id' (0:ℝ)).smul_const u).const_add y)
        have eq : (fun _ : ℝ => (0:Space)) =ᶠ[𝓝 0] (H ∘ fun t : ℝ => y + t • u) :=
          Eventually.of_forall fun t => (zero _ (E.add_mem hy (E.smul_mem t hu))).symm
        exact LinearMap.mem_ker.mpr ((h.congr_of_eventuallyEq eq).unique
          (hasDerivAt_const (0:ℝ) (0:Space)))
      have le := (Submodule.finrank_mono sub).trans
        (ker_bound (lay.constraints y).symm (lay.constraints y).tr ne)
      omega
    intro y
    have dy := ih (lay.lower y) (fun u hu => by simp [direction,flat u hu]) y
    rw [lay.euler] at dy
    exact (smul_eq_zero.mp dy).resolve_left (by positivity)

private theorem radial_nonzero (h : Principal f x H k) (dim : Module.finrank ℝ E = 2)
    (invariant : ∀ y : E, H y ∈ E) :
    ∃ y : E, ⟪(y:Space),H y⟫ ≠ 0 := by
  by_contra! zero
  have vanish (y) (hy : y ∈ E) : H y = 0 := by
    have d := (hasDerivAt_id' (0:ℝ)).smul_const (H y) |>.const_add y
    have g : HasDerivAt (fun t : ℝ => H (y + t • H y)) (fderiv ℝ H y (H y)) 0 := by
      have a : AnalyticAt ℝ H (y + (0:ℝ) • H y) := h.analytic _
      simpa [Function.comp_def] using a.differentiableAt.hasFDerivAt.comp_hasDerivAt 0 d
    have eq : (fun _ : ℝ => (0:ℝ)) =ᶠ[𝓝 0]
        fun t : ℝ => ⟪y + t • H y,H (y + t • H y)⟫ :=
      Eventually.of_forall fun t => (zero ⟨_,E.add_mem hy (E.smul_mem t (invariant ⟨y,hy⟩))⟩).symm
    have e := ((d.inner ℝ g).congr_of_eventuallyEq eq).unique (hasDerivAt_const (0:ℝ) (0:ℝ))
    simp only [one_smul,zero_smul,add_zero,← h.symm,h.euler,real_inner_smul_left] at e
    rw [← add_one_mul] at e
    exact inner_self_eq_zero.mp ((mul_eq_zero.mp e).resolve_left (by positivity))
  obtain ⟨y,hn⟩ := h.nontrivial
  exact hn (zero_layer (layer h) dim vanish y)

/-- Simultaneous avoidance for a finite family of nontrivial real
analytic tests. This also works for countably many tests. -/
theorem dense_avoid {T J : Type*} [NormedAddCommGroup T] [NormedSpace ℝ T]
    [CompleteSpace T] [Countable J] (test : J → T → ℝ)
    (an : ∀ i y, AnalyticAt ℝ (test i) y) (nz : ∀ i, ∃ y, test i y ≠ 0) :
    Dense {y | ∀ i, test i y ≠ 0} := by
  rw [Set.setOf_forall]
  refine dense_iInter_of_isOpen (fun i => isOpen_ne_fun
    (continuous_iff_continuousAt.mpr fun y => (an i y).continuousAt) continuous_const) ?_
  intro i y
  rw [mem_closure_iff_frequently]
  by_contra! flat
  obtain ⟨b,hb⟩ := nz i
  have analytic : AnalyticOnNhd ℝ (test i) univ := fun z _ => an i z
  exact hb (analytic.eqOn_of_preconnected_of_eventuallyEq analyticOnNhd_const
    isPreconnected_univ (Set.mem_univ y) (show test i =ᶠ[𝓝 y] fun _ => 0 by simpa [Filter.EventuallyEq] using flat)
    (Set.mem_univ b))

variable {n : ℕ} {p : Fin n → Space} {q : Fin n → ℝ} {J : Type*} [Fintype J]

theorem common_direction {a : J → Space} {G : J → Space → Space} {m : J → ℕ}
    (dim : Module.finrank ℝ (vectorSpan ℝ (range p)) = 2)
    (mem : ∀ i, a i ∈ affineSpan ℝ (range p))
    (h : ∀ i, Principal (field p q) (a i) (G i) (m i)) :
    ∃ v : Space, v ≠ 0 ∧ v ∈ vectorSpan ℝ (range p) ∧ ∀ i, ⟪v,G i v⟫ ≠ 0 := by
  let D := vectorSpan ℝ (range p)
  haveI : Nontrivial D := Module.nontrivial_of_finrank_pos (R := ℝ) (by rw [show Module.finrank ℝ D = 2 from dim]; decide)
  let test (i : J) (y : D) := ⟪(y:Space),G i y⟫
  have invariant (i) (y : D) : G i y ∈ D := by
    apply D.closed_of_finiteDimensional.mem_of_tendsto ((h i).rescale y)
    exact Eventually.of_forall fun t =>
      D.smul_mem _ (PlaneTarget.field_mem (mem i) q (D.smul_mem t y.property))
  have analytic (i) (y : D) : AnalyticAt ℝ (test i) y :=
    ((D.subtypeL.analyticAt y).contDiffAt.inner ℝ
      (((h i).analytic y).comp (D.subtypeL.analyticAt y)).contDiffAt).analyticAt
  have dense := dense_avoid test analytic fun i => radial_nonzero (h i) dim (invariant i)
  obtain ⟨d,hd⟩ := exists_ne (0 : D)
  obtain ⟨y,ne,ok⟩ := (dense_iff_inter_open.mp dense) {0}ᶜ isOpen_compl_singleton
    ⟨d,hd⟩
  exact ⟨y,fun eq => ne (Subtype.ext eq),y.property,ok⟩

/-- The first spatial jet evaluated repeatedly on v is a nonzero scalar
multiple of the value of the principal field. -/
theorem diagonal (h : Principal f x H k) (an : AnalyticAt ℝ f x) (v : Space) :
    iteratedFDeriv ℝ k f x (fun _ => v) = (k.factorial : ℝ) • H v := by
  obtain ⟨s,hp⟩ := an
  have top := (LocalSlice.terms h hp).2
  obtain ⟨r,hp⟩ := hp
  rw [hp.iteratedFDeriv_eq_sum_of_completeSpace,Finset.sum_const,Finset.card_univ,
    Fintype.card_perm,Fintype.card_fin,← Nat.cast_smul_eq_nsmul ℝ,← top]
  rfl

end
end Max.Hypotheses.PolyMax.Shear
