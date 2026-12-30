import Max.Hypotheses.PolyMax.Discriminant.Paths
import Max.Hypotheses.PolyMax.Discriminant.Pole
import Mathlib.Topology.MetricSpace.HausdorffDistance

/-! # Counting the critical locus on paths through a site

Every connected component of the parameter domain has a pole on its
boundary, even for noninjective polynomial parametrizations. The limiting
determinant excludes identical vanishing on that component.
-/

namespace Max.Hypotheses.PolyMax.Discriminant

open Electrostatics Polynomial Curve Filter Topology

set_option autoImplicit false
noncomputable section

variable {n d : ℕ} {p : Fin n → Space} {q : Fin n → ℝ} {a : Coordinates} {b : ℝ[X]}
  {t : ℝ}

/-- Critical points cannot approach a genuine pole. -/
theorem excludes_pole (hp : Function.Injective p) (i : Fin n) (hi : q i ≠ 0) :
    ∀ᶠ x in 𝓝 (p i), ¬ critical p q x := by
  have near := eventually_nhdsWithin_iff.mp (pole hp i hi)
  filter_upwards [near] with x h hx
  have neg := h (hx.1 i)
  simp [hx.2] at neg

theorem single_of_site (hp : Function.Injective p) (hq : ∀ i, q i ≠ 0)
    (den : ∀ u, b.eval u ≠ 0) (hit : ∃ u i, rational a b u = p i)
    (h : critical p q (rational a b t)) :
    Single (fun u => critical p q (rational a b u)) t := by
  let S := rational a b ⁻¹' Set.range p
  have c : Continuous (rational a b) := continuous_iff_continuousAt.mpr
    fun u => rational_continuousAt _ (den u)
  have closed : IsClosed S := (Set.finite_range p).isClosed.preimage c
  obtain ⟨u, i, eq⟩ := hit
  obtain ⟨y, hy, distEq⟩ := closed.exists_infDist_eq_dist ⟨u,i,eq.symm⟩ t
  obtain ⟨j, hj⟩ : ∃ j, p j = rational a b y := hy
  let r := dist t y
  have pos : 0 < r := dist_pos.mpr (fun e => h.1 j (by rw [e, hj]))
  let D := Metric.ball t r
  have off {s} (hs : s ∈ D) (k) : rational a b s ≠ p k := by
    intro e
    have le := Metric.infDist_le_dist_of_mem (x := t) (s := S) (y := s) ⟨k, e.symm⟩
    rw [distEq, dist_comm t s] at le
    exact (Metric.mem_ball.mp hs).not_ge le
  have boundary : y ∈ closure D := by
    rw [show D = Metric.ball t r from rfl, closure_ball t pos.ne', Metric.mem_closedBall, dist_comm]
  have near := excludes_pole hp j (hq j)
  rw [hj] at near
  obtain ⟨w, hw, no⟩ := ((mem_closure_iff_frequently.mp boundary).and_eventually
    ((c.tendsto y).eventually near)).exists
  have an : AnalyticOnNhd ℝ (numerator p q a b) D :=
    fun s hs => numerator_analytic (den s) (off hs)
  have eq (s) (hs : s ∈ D) := numerator_zero (q := q) (den s) (off hs)
  have self : t ∈ D := Metric.mem_ball_self pos
  have single := single_of_nonzero (convex_ball t r).isPreconnected an self
    ((eq _ self).mpr h) ⟨w, hw, mt (eq w hw).mp no⟩
  exact single.congr (Filter.eventually_of_mem (Metric.ball_mem_nhds t pos) eq)

/-- The simultaneous global count includes every critical hit if the
chart has no denominator zero and visits any one site. -/
theorem count_through_site (hp : Function.Injective p) (hq : ∀ i, q i ≠ 0)
    (ha : ∀ j, (a j).natDegree ≤ d) (hb : b.natDegree ≤ d)
    (den : ∀ t, b.eval t ≠ 0) (hit : ∃ t i, rational a b t = p i) :
    let Z := {t | critical p q (rational a b t)}
    Z.Finite ∧ Z.ncard ≤ n^3 + 6*d*(n^9 + n^6) + 2*d*n^4 := by
  intro Z
  let B := n^3 + 6*d*(n^9 + n^6) + 2*d*n^4
  have bound (s : Finset ℝ) (sub : (s : Set ℝ) ⊆ Z) : s.card ≤ B := by
    refine count_rational (p := p) (q := q) ha hb s fun t ht => ?_
    exact (single_of_site hp hq den hit (sub ht)).congr
      (Eventually.of_forall fun u => (and_iff_right (den u)).symm)
  have fin : Z.Finite := by
    by_contra bad
    obtain ⟨s, sub, eq⟩ := Set.Infinite.exists_subset_card_eq bad (B+1)
    exact Nat.not_succ_le_self B (eq.symm.le.trans (bound s sub))
  refine ⟨fin, ?_⟩
  rw [Set.ncard_eq_toFinset_card _ fin]
  exact bound _ fun _ h => fin.mem_toFinset.mp h

end
end Max.Hypotheses.PolyMax.Discriminant
