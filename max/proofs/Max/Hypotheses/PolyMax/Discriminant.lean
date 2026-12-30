import Max.Hypotheses.PolyMax.Discriminant.Far
import Mathlib.Analysis.Polynomial.Basic

/-! # Polynomial cuts of the critical locus of the Coulomb field

There is no genericity condition on the direction of the cut. A pole
excludes persistent vanishing on either side. In its absence a nonzero
monopole excludes persistent vanishing along an unbounded path.
-/

namespace Max.Hypotheses.PolyMax.Discriminant

open Curve Filter Topology Polynomial

set_option autoImplicit false
noncomputable section

variable {n d : ℕ} {p : Fin n → Space} {q : Fin n → ℝ} {a : Coordinates}
  {b : ℝ[X]} {w : Space}

/-- Count all hits, including tangencies, along an unbounded real rational path. -/
theorem count_unbounded (hp : Function.Injective p) (hq : ∀ i, q i ≠ 0)
    (mass : (∑ i, q i) ≠ 0) (ha : ∀ j, (a j).natDegree ≤ d) (hb : b.natDegree ≤ d)
    (den : ∀ t, b.eval t ≠ 0) (growth : ∃ j, b.degree < (a j).degree) :
    let Z := {t | critical p q (rational a b t)}
    Z.Finite ∧ Z.ncard ≤ n^3 + 6*d*(n^9 + n^6) + 2*d*n^4 := by
  by_cases hit : ∃ t i, rational a b t = p i
  · exact count_through_site hp hq ha hb den hit
  push Not at hit
  have dich := rational_dichotomy (q := q) ha hb (D := Set.univ)
    Set.ordConnected_univ (fun t _ => ⟨den t, hit t⟩)
  simp only [Set.mem_univ, true_and, forall_const] at dich
  rcases dich with all | small
  · obtain ⟨j, hj⟩ := growth
    obtain ⟨C, bound⟩ := (critical_compact hp hq mass).exists_bound_of_continuousOn
      (continuous_id.continuousOn (α := Space))
    have nz : b ≠ 0 := fun e => den 0 (by simp [e])
    obtain ⟨t, ht⟩ := ((abs_div_tendsto_atTop_atTop_of_degree_gt _ _ hj nz).eventually
      (eventually_gt_atTop C)).exists
    have le := (PiLp.norm_apply_le (rational a b t) j).trans (bound _ (all t))
    exact absurd (by simpa [rational, div_eq_inv_mul, Real.norm_eq_abs] using le :
      |(a j).eval t / b.eval t| ≤ C) (not_le.mpr ht)
  exact ⟨small.1, small.2.trans (Nat.le_add_right _ _)⟩

theorem count_polynomial (hp : Function.Injective p) (hq : ∀ i, q i ≠ 0)
    (mass : (∑ i, q i) ≠ 0) (ha : ∀ j, (a j).natDegree ≤ d)
    (moves : ∃ s t, path a s ≠ path a t) :
    let Z := {t | critical p q (path a t)}
    Z.Finite ∧ Z.ncard ≤ n^3 + 6*d*(n^9 + n^6) + 2*d*n^4 := by
  have growth : ∃ j, (1 : ℝ[X]).degree < (a j).degree := by
    rw [degree_one]
    by_contra! constant
    obtain ⟨s,t,ne⟩ := moves
    apply ne
    ext j
    rw [path_apply, path_apply, eq_C_of_degree_le_zero (constant j), eval_C, eval_C]
  simpa using count_unbounded hp hq mass ha (by simp) (by simp) growth

theorem count_line (hp : Function.Injective p) (hq : ∀ i, q i ≠ 0)
    (mass : (∑ i, q i) ≠ 0) (x : Space) (hw : w ≠ 0) :
    let Z := {t : ℝ | critical p q (x + t • w)}
    Z.Finite ∧ Z.ncard ≤ n^3 + 6*(n^9 + n^6) + 2*n^4 := by
  obtain ⟨a, ha, eq⟩ := exists_affine_path x w
  have moves : ∃ s t, path a s ≠ path a t := ⟨1, 0, by simp [eq, hw]⟩
  simpa [eq] using count_polynomial hp hq mass ha moves

/-- Lines through one site work for arbitrary net charge and dipole. -/
theorem site_line (hp : Function.Injective p) (hq : ∀ i, q i ≠ 0) (i : Fin n) (w : Space) :
    let Z := {t : ℝ | critical p q (p i + t • w)}
    Z.Finite ∧ Z.ncard ≤ n^3 + 6*(n^9 + n^6) + 2*n^4 := by
  obtain ⟨a, ha, eq⟩ := exists_affine_path (p i) w
  have hit : ∃ t j, rational a 1 t = p j := ⟨0, i, by simp [eq]⟩
  simpa [eq] using count_through_site hp hq ha (by simp) (by simp) hit

/-- A single unobstructed ray only needs nonzero strength at its origin. -/
theorem site_ray (hp : Function.Injective p) (i : Fin n) (hi : q i ≠ 0)
    (off : ∀ t : ℝ, 0 < t → ∀ j, p i + t • w ≠ p j) :
    let Z := {t : ℝ | 0 < t ∧ critical p q (p i + t • w)}
    Z.Finite ∧ Z.ncard ≤ n^3 + 6*(n^9 + n^6) := by
  obtain ⟨a, ha, eq⟩ := exists_affine_path (p i) w
  have ok : ∀ t ∈ Set.Ioi (0:ℝ), ∀ j, path a t ≠ p j := by rw [eq]; exact off
  have dich := path_dichotomy (q := q) ha Set.ordConnected_Ioi ok
  simp only [eq, Set.mem_Ioi, mul_one] at dich
  refine dich.resolve_left fun all => ?_
  have c : Tendsto (fun t : ℝ => p i + t • w) (𝓝[>] 0) (𝓝 (p i)) := by
    simpa using! (continuous_const.add (continuous_id.smul continuous_const) :
      Continuous (fun t : ℝ => p i + t • w)).continuousWithinAt (s := Set.Ioi 0) (x := 0)
      |>.tendsto
  have gt : ∀ᶠ t in 𝓝[>] (0:ℝ), 0 < t := self_mem_nhdsWithin
  obtain ⟨t, pos, no⟩ := (gt.and (c.eventually (excludes_pole hp i hi))).exists
  exact no (all t pos)

end
end Max.Hypotheses.PolyMax.Discriminant
