import Max.Hypotheses.PolyMax.Energy.RootTest.Chart
import Max.Hypotheses.PolyMax.Splitting.Coulomb
import Mathlib.Analysis.Calculus.FDeriv.Symmetric

/-! # Hausdorff dimension of the equilibrium locus

If a family of zeros has dimension greater than one in every neighborhood
of a point, removing the part with nonzero derivative preserves that
property. Every directional derivative vanishes on what remains and
inherits the differential constraints. Iterating forces every jet at
the point to vanish, contradicting the finite-order bound.
-/

namespace Max.Hypotheses.PolyMax.Energy.RootTest

open Electrostatics Filter Topology MeasureTheory Set
open scoped RealInnerProductSpace

set_option autoImplicit false
noncomputable section

variable {f : Space → Space} {x : Space} {s : Set Space}

structure Constraints (A : Space →L[ℝ] Space) : Prop where
  symm : ∀ u v, ⟪A u,v⟫ = ⟪u,A v⟫
  tr : LinearMap.trace ℝ Space A.toLinearMap = 0

def direction (f : Space → Space) (v : Space) : Space → Space :=
  (ContinuousLinearMap.apply ℝ Space v) ∘ fderiv ℝ f

theorem inherit_constraints (an : AnalyticAt ℝ f x)
    (h : ∀ᶠ y in 𝓝 x, Constraints (fderiv ℝ f y)) (v : Space) :
    Constraints (fderiv ℝ (direction f v) x) := by
  have d := an.fderiv.differentiableAt.hasFDerivAt
  have eq : fderiv ℝ (direction f v) x = fderiv ℝ (fderiv ℝ f) x v := by
    rw [direction, ((ContinuousLinearMap.apply ℝ Space v).hasFDerivAt.comp x d).fderiv]
    apply ContinuousLinearMap.ext
    intro u
    exact an.contDiffAt.isSymmSndFDerivAt_of_omega.eq u v
  rw [eq]
  have kill (L : (Space →L[ℝ] Space) →L[ℝ] ℝ)
      (zero : ∀ A, Constraints A → L A = 0) : L (fderiv ℝ (fderiv ℝ f) x v) = 0 := by
    have flat : (fun _ => (0:ℝ)) =ᶠ[𝓝 x] L ∘ fderiv ℝ f :=
      h.mono fun _ hy => (zero _ hy).symm
    exact DFunLike.congr_fun (((L.hasFDerivAt.comp x d).congr_of_eventuallyEq flat).unique
      (hasFDerivAt_const (𝕜 := ℝ) (0:ℝ) x)) v
  constructor
  · intro a b
    let P := (innerSL ℝ b).comp (ContinuousLinearMap.apply ℝ Space a)
    let Q := (innerSL ℝ a).comp (ContinuousLinearMap.apply ℝ Space b)
    rw [real_inner_comm b _]
    apply sub_eq_zero.mp
    apply kill (P - Q)
    intro A ha
    exact sub_eq_zero.mpr ((real_inner_comm _ _).trans (ha.symm a b))
  exact kill (LinearMap.toContinuousLinearMap
    ((LinearMap.trace ℝ Space).comp (ContinuousLinearMap.coeLM ℝ))) fun _ ha => ha.tr

private theorem remove (zero : ∀ y ∈ s, f y = 0) (an : ∀ y ∈ s, AnalyticAt ℝ f y)
    (h : ∀ y ∈ s, Constraints (fderiv ℝ f y))
    (large : ∀ t ∈ 𝓝[s] x, 1 < dimH t) :
    ∀ t ∈ 𝓝[s ∩ {z | fderiv ℝ f z = 0}] x, 1 < dimH t := by
  let R := s ∩ {z | fderiv ℝ f z ≠ 0}
  have small : dimH R ≤ 1 := by
    by_contra! bad
    obtain ⟨y, ⟨hy,nz⟩, big⟩ := exists_mem_nhdsWithin_lt_dimH_of_lt_dimH bad
    obtain ⟨U, hu, dim⟩ := chart ((an y hy).contDiffAt.hasStrictFDerivAt (n := 1) one_ne_zero)
      (h y hy).symm (h y hy).tr nz
    exact (big _ (inter_mem (mem_nhdsWithin_of_mem_nhds hu) self_mem_nhdsWithin)).not_ge
      ((dimH_mono (s := U ∩ R) (t := U ∩ {z | f z = 0})
        fun z hz => ⟨hz.1, zero z hz.2.1⟩).trans dim)
  intro t ht
  obtain ⟨U,hU,hut⟩ := mem_nhdsWithin_iff_exists_mem_nhds_inter.mp ht
  have sub : U ∩ s ⊆ t ∪ R := by
    intro y hy
    by_cases z : fderiv ℝ f y = 0
    · exact Or.inl (hut ⟨hy.1,hy.2,z⟩)
    exact Or.inr ⟨hy.2,z⟩
  have big := (large _ (inter_mem (mem_nhdsWithin_of_mem_nhds hU)
    self_mem_nhdsWithin)).trans_le (dimH_mono sub)
  rw [dimH_union, lt_max_iff] at big
  exact big.resolve_right small.not_gt

private theorem flat_jet (k : ℕ) (an : AnalyticAt ℝ f x)
    (h : ∀ᶠ y in 𝓝 x, Constraints (fderiv ℝ f y)) (zero : ∀ y ∈ s, f y = 0)
    (large : ∀ t ∈ 𝓝[s] x, 1 < dimH t) : iteratedFDeriv ℝ k f x = 0 := by
  induction k generalizing f s with
  | zero =>
    have e : f x = 0 := by
      by_contra ne
      have u := an.continuousAt.eventually_ne ne
      have b := large ∅ (mem_nhdsWithin_iff_exists_mem_nhds_inter.mpr
        ⟨_, u, fun y hy => hy.1 (zero y hy.2)⟩)
      simp at b
    exact norm_eq_zero.mp (by rw [norm_iteratedFDeriv_zero, e, norm_zero])
  | succ k ih =>
    let S := s ∩ {y | AnalyticAt ℝ f y ∧ Constraints (fderiv ℝ f y)}
    have near := an.eventually_analyticAt.and h
    have big : ∀ t ∈ 𝓝[S] x, 1 < dimH t := by
      unfold S
      rw [inter_comm, nhdsWithin_inter_of_mem (mem_nhdsWithin_of_mem_nhds near)]
      exact large
    have big' := remove (s := S) (fun y hy => zero y hy.1) (fun _ hy => hy.2.1)
      (fun _ hy => hy.2.2) big
    apply ContinuousMultilinearMap.ext
    intro m
    let v := m (Fin.last k)
    have z := ih (f := direction f v)
      (((ContinuousLinearMap.apply ℝ Space v).analyticAt _).comp an.fderiv)
      ((an.eventually_analyticAt.and h.eventually_nhds).mono fun _ hy =>
        inherit_constraints hy.1 hy.2 v)
      (fun _ hy => by simp [direction, show fderiv ℝ f _ = 0 from hy.2]) big'
    unfold direction at z
    rw [ContinuousLinearMap.iteratedFDeriv_comp_left _ an.fderiv.contDiffAt (i := k) le_rfl] at z
    rw [iteratedFDeriv_succ_apply_right]
    exact DFunLike.congr_fun z (Fin.init m)

/-- The entire zero set has Hausdorff dimension at most one wherever the
symmetric trace-free field has a nonzero finite jet. -/
theorem dimH_le_one (zero : ∀ y ∈ s, f y = 0) (an : ∀ y ∈ s, AnalyticAt ℝ f y)
    (symm : ∀ y ∈ s, ∀ᶠ z in 𝓝 y, ∀ u v,
      ⟪fderiv ℝ f z u,v⟫ = ⟪u,fderiv ℝ f z v⟫)
    (tr : ∀ y ∈ s, ∀ᶠ z in 𝓝 y, LinearMap.trace ℝ Space (fderiv ℝ f z).toLinearMap = 0)
    (jet : ∀ y ∈ s, ∃ k, iteratedFDeriv ℝ k f y ≠ 0) : dimH s ≤ 1 := by
  by_contra! bad
  obtain ⟨y, hy, big⟩ := exists_mem_nhdsWithin_lt_dimH_of_lt_dimH bad
  obtain ⟨k, hk⟩ := jet y hy
  exact hk (flat_jet k (an y hy) (((symm y hy).and (tr y hy)).mono fun _ h => ⟨h.1,h.2⟩)
    zero big)

/-- The full Coulomb equilibrium set, with arbitrary signed strengths. -/
theorem _root_.Max.Hypotheses.PolyMax.dimH_equilibria {n : ℕ} {p : Fin n → Space} {q : Fin n → ℝ}
    (hp : Function.Injective p) (hq : ∃ i, q i ≠ 0) :
    dimH {x | Equilibrium p q x} ≤ 1 := by
  have near (x : Space) (hx : Equilibrium p q x) : ∀ᶠ y in 𝓝 x, ∀ i, y ≠ p i :=
    eventually_all.mpr fun i => eventually_ne_nhds (hx.1 i)
  refine dimH_le_one (f := field p q) (fun _ hx => hx.2) (fun _ hx => analyticAt_field hx.1 q)
    (fun x hx => (near x hx).mono fun _ hy => symmetric_fderiv_field hy q)
    (fun x hx => (near x hx).mono fun _ hy => trace_fderiv_field hy q) ?_
  intro x hx
  obtain ⟨k, _, h, _⟩ := exists_coulomb_jet_ne_zero hp hq hx.1
  exact ⟨k, h⟩

end
end Max.Hypotheses.PolyMax.Energy.RootTest
