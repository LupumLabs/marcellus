import Max.Hypotheses.PolyMax.Scratch.Maxima.Cells.Clearance

/-! # Pairwise disjoint compact closures of the upper arcs

For distinct source-free physical planar maxima of positive ordinate, the closed arcs
are disjoint whenever each labelled position carries nonzero combined charge. Each
closure is compact and realizes the closed interval from radius zero up to the first
missing radius. This does not imply uniqueness of the limiting point or a bound on
the number of arcs. No nondegenerate maximum is asserted at the terminal radius.
-/

namespace Max.Hypotheses.PolyMax.Scratch.Maxima.Cells.Closure

open Chart Plane Cell Section Birth Growth Exit Centre Arc Filter Topology Set Challenge

set_option autoImplicit false
noncomputable section

variable {n : ℕ} {p : Fin n → Space} {q : Fin n → ℝ} {k l : Fin n}
  {x y : Param} {X : Space} {R : ℝ}

theorem radius_bound (hy : 0 < x.2) (f : First p q x R) :
    closure (Arc.trace p q x) ⊆ Metric.closedBall (snap x) R := by
  refine closure_minimal ?_ Metric.isClosed_closedBall
  rintro Y ⟨r, hr, run, m⟩
  have h : Y ∈ hemisphere x r := by rw [← sphere hy hr.le]; exact m.1
  exact Metric.mem_closedBall.mpr (h.2.le.trans ((run_iff f).mp run).le)

theorem compact (hy : 0 < x.2) (f : First p q x R) :
    IsCompact (closure (Arc.trace p q x)) :=
  (isCompact_closedBall _ _).of_isClosed_subset isClosed_closure (radius_bound hy f)

/-- The entire closed radial interval is realized in the compact closure. -/
theorem radii (hy : 0 < x.2) (f : First p q x R) :
    (fun X => dist X (snap x)) '' closure (Arc.trace p q x) = Icc 0 R := by
  apply Subset.antisymm
  · rintro _ ⟨Y, hY, rfl⟩
    exact ⟨dist_nonneg, Metric.mem_closedBall.mp (radius_bound hy f hY)⟩
  rw [← closure_Ioo f.pos.ne]
  refine closure_minimal ?_ ((compact hy f).image (by fun_prop)).isClosed
  intro r hr
  obtain ⟨Y, m⟩ := f.before r hr
  have h : Y ∈ hemisphere x r := by rw [← sphere hy hr.1.le]; exact m.1
  exact ⟨Y, subset_closure ⟨r, hr.1, (run_iff f).mpr hr.2, m⟩, h.2⟩

theorem start (hy : 0 < x.2) (f : First p q x R) :
    snap x ∈ closure (Arc.trace p q x) := by
  obtain ⟨Y, hY, e⟩ := (radii hy f).symm.subset (left_mem_Icc.mpr f.pos.le)
  exact dist_eq_zero.mp e ▸ hY

theorem terminal (hy : 0 < x.2) (f : First p q x R) :
    ∃ X ∈ closure (Arc.trace p q x), dist X (snap x) = R ∧ X ∉ Arc.trace p q x := by
  obtain ⟨Y, hY, e⟩ := (radii hy f).symm.subset (right_mem_Icc.mpr f.pos.le)
  refine ⟨Y, hY, e, ?_⟩
  rintro ⟨r, hr, run, m⟩
  have h : Y ∈ hemisphere x r := by rw [← sphere hy hr.le]; exact m.1
  exact ((run_iff f).mp run).ne (h.2.symm.trans e)

theorem nonneg (hX : X ∈ closure (Arc.trace p q x)) : 0 ≤ X 2 := by
  refine closure_minimal ?_ (isClosed_le continuous_const (PiLp.continuous_apply _ _ 2)) hX
  rintro Y ⟨_, _, _, m⟩
  exact m.1.1.le

theorem continuous_total (hX : X ∉ range p) (q : Fin n → ℝ) : ContinuousAt (total p q) X := by
  refine tendsto_finsetSum _ fun i _ => ?_
  have ne : dist X (p i) ≠ 0 := dist_ne_zero.mpr fun e => hX ⟨i, e.symm⟩
  exact tendsto_const_nhds.mul (((continuousAt_id.dist continuousAt_const).inv₀ ne).pow 3)

/-- At a regular limit point the signed denominator stays strictly negative.
The increasing spherical radius cannot bring the denominator back to zero. -/
theorem recover_limit (hp : Marks p k l) (hq : ∀ i, i ≠ k → i ≠ l → 0 ≤ q i)
    (h : Start p q x) (m : X ∈ closure (Arc.trace p q x)) (off : X ∉ range p) :
    total p q X ≤ Contact.lap (Contact.physical p q) x ∧
      total p q X < 0 ∧ centre p q X = x := by
  haveI := mem_closure_iff_nhdsWithin_neBot.mp m
  have le : total p q X ≤ Contact.lap (Contact.physical p q) x := by
    refine le_of_tendsto ((continuous_total off q).continuousWithinAt
      (s := Arc.trace p q x)).tendsto ?_
    filter_upwards [self_mem_nhdsWithin] with Y hY using (Clearance.along hp hq h hY).1.le
  obtain ⟨e, neg⟩ := moment hp h.away h.pos h.peak
  rw [e] at neg
  have ht := le.trans_lt (neg_of_mul_neg_right neg h.pos.le)
  have hn : ∏ P ∈ Clearance.sites p, dist X P ^ 3 ≠ 0 := by
    refine Finset.prod_ne_zero_iff.mpr fun P hP => pow_ne_zero _ (dist_ne_zero.mpr ?_)
    exact fun he => off (he.symm ▸ Clearance.mem_sites.mp hP)
  have eq (j : Fin 3) :
      (∑ i, q i * p i j * (dist X (p i))⁻¹ ^ 3) = snap x j * total p q X := by
    have g := Clearance.equation hp hq h m j
    rw [Clearance.clear off] at g
    exact sub_eq_zero.mp ((mul_eq_zero.mp g).resolve_right hn)
  exact ⟨le, ht, Prod.ext ((div_eq_iff ht.ne).mpr (eq 0)) ((div_eq_iff ht.ne).mpr (eq 1))⟩

/-- At a meeting of two distinct closed arcs, the position must be a labelled
site with complete cancellation. -/
theorem meeting (hp : Marks p k l) (hq : ∀ i, i ≠ k → i ≠ l → 0 ≤ q i)
    (hx : Start p q x) (hy : Start p q y) (hne : x ≠ y)
    (mx : X ∈ closure (Arc.trace p q x)) (my : X ∈ closure (Arc.trace p q y)) :
    X ∈ range p ∧ Clearance.charge p q X = 0 := by
  by_cases off : X ∈ range p
  · exact ⟨off, Clearance.collision hp hq hx mx off⟩
  exact (hne ((recover_limit hp hq hx mx off).2.2.symm.trans
    (recover_limit hp hq hy my off).2.2)).elim

/-- Distinct source-free physical planar maxima yield disjoint compact sets,
including their endpoints, under the usual distinct nonzero source hypotheses. -/
theorem disjoint (hp : Marks p k l) (hq : ∀ i, i ≠ k → i ≠ l → 0 ≤ q i)
    (hinj : Function.Injective p) (hn : ∀ i, q i ≠ 0)
    (hx : Start p q x) (hy : Start p q y) (hne : x ≠ y) :
    Disjoint (closure (Arc.trace p q x)) (closure (Arc.trace p q y)) := by
  refine Set.disjoint_left.mpr fun X mx my => ?_
  exact Clearance.away hp hq hinj hn hx mx (meeting hp hq hx hy hne mx my).1

end
end Max.Hypotheses.PolyMax.Scratch.Maxima.Cells.Closure
