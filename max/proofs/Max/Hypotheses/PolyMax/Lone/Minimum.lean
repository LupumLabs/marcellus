import Max.Hypotheses.PolyMax.Challenge.Mountain.Local.Ascent
import Max.Hypotheses.PolyMax.Lone.Identity

/-! # The potential on a compact set without sites

At a local minimum of a twice continuously differentiable function no
second directional derivative is negative. The Hessian of the potential
has trace zero, so the potential minus a positive multiple of the
squared norm has no local minimum at a point that is not a site
(`Lone.tilt_saddle`). Over a compact set without sites this difference
is therefore least at a point of the frontier, and letting the multiple
tend to zero gives the minimum principle: no value of the potential on
the set is below all its values on the frontier (`Lone.min_frontier`).
`Lone.max_frontier` is the same for the maximum. No condition is put on
the signs of the charges.

`Lone.dip` is the second derivative test at an equilibrium: along a
short segment in a direction on which the Hessian is negative, the
potential stays below its value at the equilibrium.
-/

namespace Max.Hypotheses.PolyMax.Lone

open Electrostatics Finset Challenge Filter Topology
open scoped RealInnerProductSpace

set_option autoImplicit false
noncomputable section

variable {n : ℕ} {p : Fin n → Space} {q : Fin n → ℝ} {y : Space}

/-- The potential is twice continuously differentiable at a point that is not a site. -/
theorem smooth (hy : ∀ j, y ≠ p j) : ContDiffAt ℝ 2 (potential q p) y := by
  apply ContDiffAt.sum
  intro j _
  exact contDiffAt_const.div (contDiffAt_id.dist ℝ contDiffAt_const (hy j))
    (dist_ne_zero.mpr (hy j))

/-- Along a short segment from a critical point of a function twice continuously
differentiable there, in a direction with negative second derivative, the function stays
below its value at the critical point, and the segment stays in any given neighborhood of
the point. -/
theorem descent {f : Space → ℝ} {D : Set Space} (dom : D ∈ 𝓝 y) (sm : ContDiffAt ℝ 2 f y)
    (crit : fderiv ℝ f y = 0) {a : Space} (neg : iteratedFDeriv ℝ 2 f y ![a, a] < 0) :
    ∃ r : ℝ, 0 < r ∧ ∀ t ∈ Set.Ioc 0 r, y + t • a ∈ D ∧ f (y + t • a) < f y := by
  have up : 0 < Mountain.Local.curvature (-f) y a := by
    have e := iteratedFDeriv_two_apply (𝕜 := ℝ) (-f) y ![a, a]
    rw [iteratedFDeriv_neg,Pi.neg_apply,ContinuousMultilinearMap.neg_apply] at e
    exact (neg_pos.mpr neg).trans_eq e
  obtain ⟨r,hr,h⟩ := Mountain.Local.rays (D := D) (K := {a}) (f := -f) dom
    sm.neg isCompact_singleton (Or.inr fun w hw => Set.eq_of_mem_singleton hw ▸ up)
  have ray := h.self_of_nhds a rfl
  refine ⟨r,hr,fun t ht => ⟨(ray.1 t (Set.Ioc_subset_Icc_self ht)).1,neg_lt_neg_iff.mp ?_⟩⟩
  exact ray.2 (by rw [fderiv_neg,crit,neg_zero]; rfl) t ht

/-- At a local minimum of a function twice continuously differentiable there, no second
directional derivative is negative. -/
theorem curvature_nonneg {f : Space → ℝ} (sm : ContDiffAt ℝ 2 f y) (least : IsLocalMin f y)
    (a : Space) : 0 ≤ iteratedFDeriv ℝ 2 f y ![a, a] := by
  by_contra neg
  obtain ⟨r,hr,h⟩ := descent univ_mem sm least.fderiv_eq_zero (not_le.mp neg)
  have ray : Tendsto (fun t : ℝ => y + t • a) (𝓝[>] 0) (𝓝 y) := by
    apply tendsto_nhdsWithin_of_tendsto_nhds
    simpa using (show Continuous (fun t : ℝ => y + t • a) by fun_prop).tendsto 0
  obtain ⟨t,le,ht⟩ :=
    ((ray.eventually least).and (eventually_mem_set.mpr (Ioc_mem_nhdsGT hr))).exists
  exact (h t ht).2.not_ge le

/-- Along a short segment from an equilibrium, in a direction on which the Hessian of the
potential is negative, the potential stays below its value at the equilibrium and no point
is a site. -/
theorem dip (hy : y ∈ equilibria q p) {a : Space}
    (neg : iteratedFDeriv ℝ 2 (potential q p) y ![a, a] < 0) :
    ∃ r : ℝ, 0 < r ∧ ∀ t ∈ Set.Ioc 0 r, (∀ j, y + t • a ≠ p j) ∧
      potential q p (y + t • a) < potential q p y := by
  have away := (mem_iff.mp hy).1
  have crit : fderiv ℝ (potential q p) y = 0 := by
    rw [fderiv_kelvin_potential away,(mem_iff.mp hy).2,map_zero,neg_zero]
  exact descent (D := {z | ∀ j, z ≠ p j})
    (eventually_all.mpr fun j => eventually_ne_nhds (away j)) (smooth away) crit neg

/-- The potential minus a positive multiple of the squared norm has no local minimum at a
point that is not a site. -/
theorem tilt_saddle (hy : ∀ j, y ≠ p j) {δ : ℝ} (hδ : 0 < δ) :
    ¬IsLocalMin (fun z => potential q p z - δ * ‖z‖ ^ 2) y := by
  intro least
  let N : Space → ℝ := fun z => ‖z‖ ^ 2
  have smN : ContDiffAt ℝ 2 N y := contDiff_norm_sq ℝ |>.contDiffAt
  have hess (a : Space) : iteratedFDeriv ℝ 2 N y ![a, a] = 2 * ‖a‖ ^ 2 := by
    let L : Space →L[ℝ] Space →L[ℝ] ℝ := (2:ℝ) • innerSL ℝ
    have d : fderiv ℝ N = L := by
      funext z
      rw [(hasStrictFDerivAt_norm_sq z).hasFDerivAt.fderiv]
      ext w
      show (2 • innerSL ℝ z) w = (2:ℝ) * ⟪z, w⟫
      simp [two_smul,two_mul]
    rw [iteratedFDeriv_two_apply,d,L.fderiv]
    show (2:ℝ) * ⟪a, a⟫ = 2 * ‖a‖ ^ 2
    rw [real_inner_self_eq_norm_sq]
  have nonneg (a : Space) : 0 ≤ iteratedFDeriv ℝ 2 (potential q p) y ![a, a] -
      δ * (2 * ‖a‖ ^ 2) := by
    have h := curvature_nonneg (f := potential q p - δ • N)
      ((smooth hy).sub (smN.const_smul δ)) least a
    rwa [iteratedFDeriv_sub_apply (f := potential q p) (g := δ • N) (smooth hy)
        (smN.const_smul δ),
      iteratedFDeriv_const_smul_apply smN,ContinuousMultilinearMap.sub_apply,
      ContinuousMultilinearMap.smul_apply,hess,smul_eq_mul] at h
  have total := sum_nonneg fun i (_ : i ∈ (univ : Finset (Fin 3))) =>
    nonneg (EuclideanSpace.single i 1)
  rw [sum_sub_distrib,trace hy] at total
  simp at total
  linarith

/-- Over a compact set without sites, the potential minus a positive multiple of the squared
norm is least at a point of the frontier. -/
theorem tilt_frontier {K : Set Space} (compact : IsCompact K) (away : ∀ z ∈ K, ∀ j, z ≠ p j)
    {δ : ℝ} (hδ : 0 < δ) (hy : y ∈ K) :
    ∃ z ∈ frontier K, potential q p z - δ * ‖z‖ ^ 2 ≤ potential q p y - δ * ‖y‖ ^ 2 := by
  obtain ⟨m,hm,least⟩ := compact.exists_isMinOn (f := fun z => potential q p z - δ * ‖z‖ ^ 2)
    ⟨y,hy⟩ fun z hz => ((smooth (away z hz)).continuousAt.sub (by fun_prop)).continuousWithinAt
  refine ⟨m,⟨subset_closure hm,fun inner => ?_⟩,least hy⟩
  exact tilt_saddle (away m hm) hδ (least.isLocalMin (mem_interior_iff_mem_nhds.mp inner))

/-- Minimum principle. Over a compact set without sites, no value of the potential is below
all its values on the frontier of the set. -/
theorem min_frontier {K : Set Space} (compact : IsCompact K) (away : ∀ z ∈ K, ∀ j, z ≠ p j)
    (hy : y ∈ K) : ∃ z ∈ frontier K, potential q p z ≤ potential q p y := by
  obtain ⟨R,hR⟩ := compact.isBounded.exists_norm_le
  have edge : IsCompact (frontier K) :=
    compact.of_isClosed_subset isClosed_frontier compact.isClosed.frontier_subset
  obtain ⟨z₀,hz₀,-⟩ := tilt_frontier (q := q) compact away one_pos hy
  obtain ⟨m,hm,least⟩ := edge.exists_isMinOn (f := potential q p) ⟨z₀,hz₀⟩ fun z hz =>
    (smooth (away z (compact.isClosed.frontier_subset hz))).continuousAt.continuousWithinAt
  refine ⟨m,hm,le_of_forall_pos_lt_add fun ε hε => ?_⟩
  have pos : 0 < ε / (R ^ 2 + 1) := by positivity
  obtain ⟨z,hz,le⟩ := tilt_frontier (q := q) compact away pos hy
  have size : ‖z‖ ^ 2 ≤ R ^ 2 :=
    pow_le_pow_left₀ (norm_nonneg z) (hR z (compact.isClosed.frontier_subset hz)) 2
  have small : ε / (R ^ 2 + 1) * ‖z‖ ^ 2 < ε := by
    rw [div_mul_eq_mul_div,div_lt_iff₀ (by positivity)]
    nlinarith [sq_nonneg ‖z‖]
  have drop : 0 ≤ ε / (R ^ 2 + 1) * ‖y‖ ^ 2 := by positivity
  have low : potential q p m ≤ potential q p z := least hz
  linarith

theorem potential_neg : potential (-q) p = -potential q p := by
  funext x
  simp only [potential,Kelvin.potential,Pi.neg_apply,neg_div,sum_neg_distrib]

/-- Maximum principle. Over a compact set without sites, no value of the potential is above
all its values on the frontier of the set. -/
theorem max_frontier {K : Set Space} (compact : IsCompact K) (away : ∀ z ∈ K, ∀ j, z ≠ p j)
    (hy : y ∈ K) : ∃ z ∈ frontier K, potential q p y ≤ potential q p z := by
  obtain ⟨z,hz,le⟩ := min_frontier (q := -q) compact away hy
  rw [potential_neg,Pi.neg_apply,Pi.neg_apply,neg_le_neg_iff] at le
  exact ⟨z,hz,le⟩

end
end Max.Hypotheses.PolyMax.Lone
