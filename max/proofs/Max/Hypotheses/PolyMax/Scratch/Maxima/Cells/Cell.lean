import Max.Hypotheses.PolyMax.Scratch.Maxima.Cells.Contact
import Max.Hypotheses.PolyMax.Scratch.Maxima.Cells.Gap

/-! # The osculating cell

The continuation associated with an upper planar point has a natural domain, its
open hyperbolic Voronoi cell against the sites above the axis. A nondegenerate
physical maximum is the only local maximum of its continuation in this cell.
-/

namespace Max.Hypotheses.PolyMax.Scratch.Maxima.Cells.Cell

open Chart Plane Contact Filter Topology

set_option autoImplicit false
noncomputable section

variable {n : ℕ} {p : Fin n → Space} {q : Fin n → ℝ} {k l : Fin n} {x z : Param}

/-- The upper domain where the deformation has strictly positive radicands. -/
def cell (p : Fin n → Space) (x : Param) : Set Param :=
  {z | 0 < z.2 ∧ Contact.regular p x (Contact.change p x) z}

def A (x : Param) : ℝ := Circle.oscA x.2

def B (x : Param) : ℝ := Circle.oscB x.1 x.2

def C (x : Param) : ℝ := Circle.oscC x.1 x.2

/-- The profile of the degenerate section, analytically continued in the chart. -/
def surface (p : Fin n → Space) (q : Fin n → ℝ) (k l : Fin n) (x : Param) : Param → ℝ :=
  Section.profile p q k l (A x) (B x) (C x)

theorem cell_open (p : Fin n → Space) (x : Param) : IsOpen (cell p x) := by
  apply isOpen_iff_mem_nhds.mpr
  intro z hz
  have hp := continuous_snd.continuousAt.eventually (lt_mem_nhds hz.1)
  filter_upwards [hp, near hz.2] with y hy hy' using ⟨hy, hy'⟩

theorem self_mem (hp : ∀ i, p i 2 = 0) (hx : snap x ∉ Set.range p) (hy : 0 < x.2) :
    x ∈ cell p x :=
  ⟨hy, regular_at hp hx _⟩

theorem circle_rad (hy : 0 < x.2) (z : Param) (P : Space) :
    Circle.rad (A x) (B x) (C x) (P 0) (P 1) z.1 z.2 =
      Contact.rad (flat P) x (P 1 / x.2) z := by
  rw [A, B, C, Circle.rad_osc _ _ _ _ _ hy.ne']
  rfl

/-- Sources on or below the axis impose no boundary on the cell. -/
theorem cell_iff (p : Fin n → Space) (hy : 0 < x.2) :
    z ∈ cell p x ↔ 0 < z.2 ∧ ∀ i, 0 < p i 1 →
      Circle.chd z.1 z.2 x.1 x.2 < Circle.chd z.1 z.2 (p i 0) (p i 1) := by
  constructor
  · rintro ⟨hz, h⟩
    refine ⟨hz, fun i hi => ?_⟩
    apply (Circle.rad_osc_pos_iff _ _ _ hi hz hy).mp
    change 0 < Circle.rad (A x) (B x) (C x) (p i 0) (p i 1) z.1 z.2
    rw [circle_rad hy]
    exact h i
  · rintro ⟨hz, h⟩
    refine ⟨hz, fun i => ?_⟩
    rcases lt_trichotomy (p i 1) 0 with hi | hi | hi
    · unfold Contact.change
      rw [← circle_rad hy]
      simpa only [neg_neg, A, B, C] using
        Circle.rad_osc_far_pos x.1 (p i 0) z.1 (neg_pos.mpr hi) hz hy
    · simp only [Contact.rad, Contact.change, normSq, flat, Prod.fst_sub, Prod.snd_sub,
        hi, sub_zero, zero_div, zero_mul]
      positivity
    unfold Contact.change
    rw [← circle_rad hy]
    exact (Circle.rad_osc_pos_iff _ _ _ hi hz hy).mpr (h i hi)

theorem regular (hy : 0 < x.2) (hz : z ∈ cell p x) :
    Cone.Regular (Section.ca p (A x) (B x)) (Section.cb p (A x) (B x))
      (Section.cc p (A x) (C x)) (u z) := by
  refine ⟨(u_pos hz.1).1, (u_pos hz.1).2, fun i => ?_⟩
  simp only [Section.ca, Section.cb, Section.cc, u, TwoSided.L_circle, circle_rad hy]
  exact hz.2 i

/-- Continuation identity at all planar arguments, including its whole open domain. -/
theorem osc_eq (hp : Section.Marks p k l) (q : Fin n → ℝ) (hy : 0 < x.2) :
    osc p q x = surface p q k l x ∘ u := by
  ext z
  have ha : atom (flat (p k)) x (Contact.change p x k) z = (u z).1 := by
    simp [atom, Contact.rad, Contact.change, normSq, hp.left, flat, u, TwoSided.uA]
  have hb : atom (flat (p l)) x (Contact.change p x l) z = (u z).2 := by
    simp [atom, Contact.rad, Contact.change, normSq, hp.right, flat, u, TwoSided.uB]
  have e (i : Fin n) : Wall.phi (Section.ca p (A x) (B x) i) (Section.cb p (A x) (B x) i)
      (Section.cc p (A x) (C x) i) (u z).1 (u z).2 =
      atom (flat (p i)) x (Contact.change p x i) z := by
    rw [Section.ca, Section.cb, Section.cc, u, TwoSided.phi_circle, circle_rad hy]
    rfl
  simp only [osc, model, Function.comp_apply, surface, Section.profile, Cone.value,
    Section.weight, e, sub_mul, ite_mul, zero_mul, Finset.sum_sub_distrib,
    Finset.sum_ite_eq', Finset.mem_univ, if_true, ha, hb]
  ring

/-- The critical Hessian criterion at the contact point transfers to the chart. -/
theorem surface_max (hp : Section.Marks p k l) (hx : snap x ∉ Set.range p) (hy : 0 < x.2)
    (mx : Local.NondegenerateLocalMax (osc p q x) x) :
    Local.NondegenerateLocalMax (surface p q k l x) (u x) :=
  in_chart hy (osc_smooth hp.plane hx q) mx (osc_eq hp q hy)

theorem chart_max (hp : Section.Marks p k l) (hy : 0 < x.2) (hz : z ∈ cell p x)
    (mz : IsLocalMaxOn (osc p q x) (cell p x) z) :
    IsLocalMax (surface p q k l x) (u z) := by
  have h : IsLocalMax (osc p q x) (point (u z)) := by
    rw [point_u hz.1]
    exact mz.isLocalMax ((cell_open p x).mem_nhds hz)
  apply (h.comp_continuous (smooth_point (u_mem hz.1)).continuousAt).congr
  filter_upwards [region_open.mem_nhds (u_mem hz.1)] with t ht
  simp only [osc_eq hp q hy, Function.comp_apply, u_point ht]

/-- The strict domination in C7, at every point with seminegative chart Hessian. -/
theorem strict (hp : Section.Marks p k l) (hq : ∀ i, i ≠ k → i ≠ l → 0 ≤ q i)
    (hx : snap x ∉ Set.range p) (hy : 0 < x.2)
    (mx : Local.NondegenerateLocalMax (osc p q x) x) (hz : z ∈ cell p x) (ne : x ≠ z)
    (sz : Gap.Semi (surface p q k l x) (u z)) :
    osc p q x z < physical p q x := by
  have e : osc p q x x = physical p q x := (contact hp.plane hx q _).1
  rw [← e, osc_eq hp q hy]
  exact Gap.strict (Section.weights_nonneg hp hq) (regular hy (self_mem hp.plane hx hy))
    (regular hy hz) (surface_max hp hx hy mx) sz (fun h => ne (u_inj hy hz.1 h))

/-- A physical nondegenerate maximum is the only local maximum of its continuation
throughout its open hyperbolic cell, even allowing degenerate competitors. -/
theorem unique (hp : Section.Marks p k l) (hq : ∀ i, i ≠ k → i ≠ l → 0 ≤ q i)
    (hx : snap x ∉ Set.range p) (hy : 0 < x.2)
    (mx : Local.NondegenerateLocalMax (physical p q) x) (hz : z ∈ cell p x)
    (mz : IsLocalMaxOn (osc p q x) (cell p x) z) : x = z := by
  apply u_inj hy hz.1
  exact Cone.unique (Section.weights_nonneg hp hq) (regular hy (self_mem hp.plane hx hy))
    (regular hy hz) (surface_max hp hx hy (osculating_maximum hp.plane hx hy mx))
    (chart_max hp hy hz mz)

end
end Max.Hypotheses.PolyMax.Scratch.Maxima.Cells.Cell
