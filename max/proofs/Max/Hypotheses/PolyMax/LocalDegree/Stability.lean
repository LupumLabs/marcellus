import Max.Hypotheses.PolyMax.LocalDegree
import Max.Hypotheses.PolyMax.SignedBranch

/-! # Conservation near an isolated zero, uniformly under perturbation -/

namespace Max.Hypotheses.PolyMax.LocalDegree

open Filter Topology Set
open MeasureTheory

set_option autoImplicit false
noncomputable section

open Metric Index

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- An enumeration of the zeros in U, all with positive determinant. -/
structure Positive (f : E → E) (U : Set E) (S : Finset E) : Prop where
  mem : ∀ x, x ∈ S ↔ x ∈ U ∧ f x = 0
  pos : ∀ x ∈ S, 0 < (fderiv ℝ f x).det

variable [FiniteDimensional ℝ E] {z : E} {r : ℝ}

private theorem ball_count {f : ℝ × E → E}
    (smooth : ∀ t ∈ Icc (0 : ℝ) 1, ∀ x ∈ closedBall z r, ContDiffAt ℝ 2 f (t,x))
    (avoid : ∀ t ∈ Icc (0 : ℝ) 1, ∀ x ∈ sphere z r, f (t,x) ≠ 0)
    {S T : Finset E}
    (a : Positive (fun x => f (0,x)) (ball z r) S)
    (b : Positive (fun x => f (1,x)) (ball z r) T) : S.card = T.card := by
  let D := Icc (0 : ℝ) 1 ×ˢ closedBall z r
  have compact : IsCompact D := isCompact_Icc.prod (isCompact_closedBall _ _)
  have cont : ContinuousOn f D := fun _ h =>
    (smooth _ h.1 _ h.2).continuousAt.continuousWithinAt
  have cK := (compact.of_isClosed_subset
    (cont.preimage_isClosed_of_isClosed compact.isClosed (isClosed_singleton (x := 0)))
    inter_subset_left).image continuous_snd
  have sub : Prod.snd '' (D ∩ f ⁻¹' {0}) ⊆ ball z r := by
    rintro _ ⟨⟨t,x⟩,⟨⟨ht,hx⟩,eq⟩,rfl⟩
    exact (mem_closedBall.mp hx).lt_of_ne fun h => avoid t ht x (mem_sphere.mpr h) eq
  have eq := invariant isOpen_ball
    (fun t ht x hx => smooth t ht x (ball_subset_closedBall hx)) cK sub
    (fun t ht x hx hz => ⟨(t,x),⟨⟨ht,ball_subset_closedBall hx⟩,hz⟩,rfl⟩)
    a.mem b.mem (fun _ hx => (det_ne_iff_bijective _).mp (a.pos _ hx).ne')
    (fun _ hx => (det_ne_iff_bijective _).mp (b.pos _ hx).ne')
  have count {g : E → E} {A : Finset E} (h : Positive g (ball z r) A) :
      ∑ x ∈ A, orientation (fderiv ℝ g x).det = (A.card : ℝ) := by
    calc
      _ = ∑ _ ∈ A, (1 : ℝ) := Finset.sum_congr rfl fun x hx => by
        simp [orientation,h.pos x hx,(h.pos x hx).not_gt]
      _ = _ := by simp
  rw [count a,count b] at eq
  exact_mod_cast eq

/-- Uniform isolation is needed only at the base parameter. After choosing a
sufficiently small ball the perturbed paths need only avoid its boundary. -/
theorem stable {P : Type*} [NormedAddCommGroup P] [NormedSpace ℝ P]
    {F : P × ℝ × E → E} {p : P}
    (smooth : ∀ t ∈ Icc (0 : ℝ) 1, ContDiffAt ℝ 2 F (p,t,z))
    (isolated : ∀ᶠ x in 𝓝 z, ∀ t ∈ Icc (0 : ℝ) 1, F (p,t,x) = 0 → x = z) :
    ∀ᶠ r in 𝓝[>] (0 : ℝ), ∀ᶠ q in 𝓝 p, ∀ S T : Finset E,
      Positive (fun x => F (q,0,x)) (ball z r) S →
      Positive (fun x => F (q,1,x)) (ball z r) T → S.card = T.card := by
  have near : ∀ᶠ a : P × E in 𝓝 (p,z), ∀ t ∈ Icc (0 : ℝ) 1,
      ContDiffAt ℝ 2 F (a.1,t,a.2) := by
    apply IsCompact.eventually_forall_of_forall_eventually isCompact_Icc
    intro t ht
    have c : Continuous (fun v : (P × E) × ℝ => (v.1.1,v.2,v.1.2)) := by fun_prop
    exact (c.tendsto ((p,z),t)).eventually ((smooth t ht).eventually (by simp))
  obtain ⟨V,hv,W,hw,sub⟩ := mem_nhds_prod_iff.mp near
  obtain ⟨δ,hδ,ok⟩ := Metric.mem_nhds_iff.mp (inter_mem hw isolated)
  filter_upwards [Ioo_mem_nhdsGT hδ] with r hr
  have inner := closedBall_subset_ball (x := z) hr.2
  have face : ∀ᶠ q in 𝓝 p, ∀ a ∈ Icc (0 : ℝ) 1 ×ˢ sphere z r, F (q,a.1,a.2) ≠ 0 := by
    apply IsCompact.eventually_forall_of_forall_eventually
      (isCompact_Icc.prod (isCompact_sphere z r))
    rintro ⟨t,x⟩ ⟨ht,hx⟩
    have hx' := ok (inner (sphere_subset_closedBall hx))
    have nz : F (p,t,x) ≠ 0 := by
      intro h
      have eq : x = z := hx'.2 t ht h
      exact hr.1.ne (by simpa [eq] using (mem_sphere.mp hx))
    exact (sub (show (p,x) ∈ V ×ˢ W from ⟨mem_of_mem_nhds hv,hx'.1⟩)
      t ht).continuousAt.eventually_ne nz
  filter_upwards [hv,face] with q hq h S T a b
  refine ball_count (f := fun u => F (q,u)) ?_ (fun t ht x hx => h (t,x) ⟨ht,hx⟩) a b
  intro t ht x hx
  have reg := sub (show (q,x) ∈ V ×ˢ W from ⟨hq,(ok (inner hx)).1⟩) t ht
  exact reg.comp (t,x) (contDiffAt_const.prodMk contDiffAt_id)

end
end Max.Hypotheses.PolyMax.LocalDegree
