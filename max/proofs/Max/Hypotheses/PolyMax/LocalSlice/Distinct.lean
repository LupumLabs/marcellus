import Max.Hypotheses.PolyMax.LocalSlice.Atoms
import Max.Hypotheses.PolyMax.LocalSlice.Coordinates

/-! # Counting distinct critical points in all nearby parallel slices

One ball and one pair of tangential components work for every offset.
No regularity assumption at the sample points is needed.
-/

namespace Max.Hypotheses.PolyMax.LocalSlice

open Module Filter Topology
open scoped RealInnerProductSpace

set_option autoImplicit false
noncomputable section

variable {f H : Space → Space} {x v w : Space} {k : ℕ}
  {P : MvPolynomial (Fin 3) ℝ}

/-- Geometry, convergence, and the rank estimate in a common chart. -/
theorem chart_data (h : Principal f x H k) (an : AnalyticAt ℝ f x)
    (pot : PrincipalPotential H k P) (plane : HarmonicForm.Transverse P v w) :
    ∃ δ > 0, ∀ y₀ ∈ Metric.ball x δ, ∃ (p : Series) (r : ℝ) (u : Space),
      Capacity.{0} p v w u r k ∧
      ∀ y ∈ Metric.ball x δ, y - y₀ ∈ Submodule.span ℝ {v, w} →
        ∃ z : ℝ × ℝ, ‖z‖ < 1 ∧ x + r • planePoint v w u r z = y ∧
          HasSum (fun n => Leading.term p n (r • planePoint v w u r z)) (f y) := by
  obtain ⟨p, hp⟩ := an
  obtain ⟨r, cap, hr⟩ := ((capacity.{0} h hp pot plane).and eventually_mem_nhdsWithin).exists
  change 0 < r at hr
  obtain ⟨d, hd, coord⟩ := coordinates (pot.independent h plane) x hr
  obtain ⟨e, he, inside⟩ := Metric.mem_nhds_iff.mp hp.eventually_hasSum
  refine ⟨min d e, lt_min hd he, ?_⟩
  intro y₀ hy₀
  have small := Metric.ball_subset_ball (min_le_left d e) (x := x)
  obtain ⟨u, hu, points⟩ := coord y₀ (small hy₀)
  refine ⟨p, r, u, cap u hu, ?_⟩
  intro y hy mem
  obtain ⟨z, hz, eq⟩ := points y (small hy) mem
  refine ⟨z, hz, eq, ?_⟩
  have near : y - x ∈ Metric.ball 0 e := by
    rw [Metric.mem_ball, dist_zero_right, ← dist_eq_norm]
    exact (Metric.mem_ball.mp hy).trans_le (min_le_right _ _)
  have hs : HasSum (fun n => Leading.term p n (y - x)) (f (x + (y - x))) := inside near
  rw [add_sub_cancel] at hs
  rw [show r • planePoint v w u r z = y - x by rw [← eq]; abel]
  exact hs

/-- Critical points of the two-dimensional restriction. -/
def critical (f : Space → Space) (x v w : Space) (δ : ℝ) (c : Space) : Set Space :=
  {y | y ∈ Metric.ball x δ ∧ y - c ∈ Submodule.span ℝ {v, w} ∧
    ⟪f y, v⟫ = 0 ∧ ⟪f y, w⟫ = 0}

private theorem encard_le {s : Set Space} {N : ℕ}
    (bound : ∀ t : Finset Space, (↑t : Set Space) ⊆ s → t.card ≤ N) :
    s.encard ≤ ↑N := by
  by_contra! gt
  have h : ↑(N + 1 : ℕ) ≤ s.encard := by simpa using Order.add_one_le_of_lt gt
  obtain ⟨t, sub, eq⟩ := Set.exists_subset_encard_eq h
  letI := (Set.finite_of_encard_le_coe eq.le).fintype
  have le := bound t.toFinset (by simpa)
  rw [Set.encard_eq_coe_toFinset_card] at eq
  have he : t.toFinset.card = N + 1 := by exact_mod_cast eq
  omega

/-- In a sufficiently small ball every parallel plane contains at most
`k²` distinct critical points of the restriction. -/
theorem projected_bound (h : Principal f x H k) (an : AnalyticAt ℝ f x)
    (pot : PrincipalPotential H k P) (plane : HarmonicForm.Transverse P v w) :
    ∃ δ > 0, ∀ c, (critical f x v w δ c).encard ≤ ↑(k ^ 2 : ℕ) := by
  obtain ⟨δ, hd, data⟩ := chart_data h an pot plane
  refine ⟨δ, hd, fun c => encard_le ?_⟩
  intro t sub
  by_cases empty : t = ∅
  · simp [empty]
  obtain ⟨y₀, mem⟩ := Finset.nonempty_iff_ne_empty.mpr empty
  have base := sub mem
  obtain ⟨p, r, u, cap, points⟩ := data y₀ base.1
  have ok (i : t) : i.val ∈ critical f x v w δ c := sub i.property
  have diff (i : t) : i.val - y₀ ∈ Submodule.span ℝ {v, w} := by
    simpa using (Submodule.span ℝ {v, w}).sub_mem (ok i).2.1 base.2.1
  choose z hz eq series using fun i : t => points i (ok i).1 (diff i)
  have inj : Function.Injective z := by
    intro i j he
    exact Subtype.ext (by rw [← eq i, ← eq j, he])
  have size := cap (atoms z) (atoms_injective inj) (atoms_supported (fun i => (hz i).le)
    series (fun i => (ok i).2.2))
  simpa [finrank_pi] using size

end
end Max.Hypotheses.PolyMax.LocalSlice
