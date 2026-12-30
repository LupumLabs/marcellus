import Max.Hypotheses.PolyMax.Scratch.Resolution.HeightApolloniusRestriction

/-! # Moving the rational denominator away from finitely many sites

A nontrivial real plane or sphere has no isolated point. Consequently
a denominator live somewhere on that surface is live at a point off
all the finitely many sites. A polynomial identity verified away from
these sites also extends across them by continuity.
-/

namespace Max.Hypotheses.PolyMax.Scratch.Resolution.HeightApolloniusSurface

open HeightApolloniusForm HeightApolloniusPolar HeightApolloniusRestriction
open Filter Topology
open scoped RealInnerProductSpace

set_option autoImplicit false
noncomputable section

variable {ι : Type*} {p : ι → Space} {s : Finset ι} {A : Form} {x u v : Space}

def surface (A : Form) : Set Space := {y | value A y = 0}

def visible (A : Form) (p : ι → Space) (s : Finset ι) : Set Space :=
  {y | value A y = 0 ∧ ∀ i ∈ s, y ≠ p i}

theorem continuous (P : Pol) : Continuous fun y => read y P :=
  (MvPolynomial.continuous_eval P).comp (show Continuous fun y : Space => fun j => y j
    from continuous_pi fun _ => PiLp.continuous_apply ..)

theorem at_pivot (x u : Space) (hv : v ≠ 0) : Tendsto (axis x u v) (𝓝 0) (𝓝 x) := by
  have a : ContinuousAt (fun t : ℝ => v+t • u) 0 := by fun_prop
  have b : ContinuousAt (fun t : ℝ => inv (v+t • u)) 0 := by
    simp only [inv_eq]
    exact ((a.norm.pow 2).inv₀ (by simpa using pow_ne_zero 2 (norm_ne_zero_iff.mpr hv))).smul a
  have h : ContinuousAt (axis x u v) 0 := continuousAt_const.add (continuousAt_id.smul b)
  simpa [axis] using h.tendsto

theorem nearby (two : (surface A).Nontrivial) (hx : value A x = 0)
    (p : ι → Space) (s : Finset ι) : ∃ᶠ y in 𝓝 x, y ∈ visible A p s := by
  obtain ⟨z,hz,zx⟩ := two.exists_ne x
  let u := inv (z-x)
  have hu : Flat A x u := plane hx hz zx
  obtain ⟨v,hv,orth,_⟩ := HeightApolloniusBisector.perpendicular (normal A x) 0
  have cv := at_pivot x u hv
  have ok : ∀ᶠ t in 𝓝[≠] (0:ℝ), ∀ i ∈ s, axis x u v t ≠ p i := by
    refine (Finset.eventually_all s).mpr fun i _ => ?_
    by_cases eq : x = p i
    · filter_upwards [eventually_mem_nhdsWithin,
        (localize hv u).filter_mono nhdsWithin_le_nhds] with t tn ne
      rw [← eq,axis,Ne,add_eq_left,smul_eq_zero,inv_zero]
      exact not_or.mpr ⟨tn,ne⟩
    exact (cv.eventually (eventually_ne_nhds eq)).filter_mono nhdsWithin_le_nhds
  refine frequently_iff.mpr fun {U} hU => ?_
  obtain ⟨t,ht,hu',hn⟩ := (ok.and (((cv.eventually hU).and
    (localize hv u)).filter_mono nhdsWithin_le_nhds)).exists
  exact ⟨_,hu',restrict hx hu orth hn,ht⟩

theorem pivot (two : (surface A).Nontrivial) (sq : Square A p s) :
    ∃ x ∈ visible A p s, SquareAt A x p s := by
  obtain ⟨x,hx,P,Q,qn,law⟩ := sq
  obtain ⟨y,hy,yn⟩ := ((nearby two hx p s).and_eventually
    ((continuous Q).continuousAt.eventually_ne qn)).exists
  exact ⟨y,hy,P,Q,yn,law⟩

theorem extend (two : (surface A).Nontrivial) {P : Pol}
    (law : ∀ y ∈ visible A p s, (read y P)^2 = product p s y)
    (y : Space) (hy : value A y = 0) : (read y P)^2 = product p s y := by
  have cv : Continuous fun z => (read z P)^2 - product p s z := by
    exact ((continuous P).pow 2).sub (continuous_finsetProd _ fun _ _ => by fun_prop)
  by_contra ne
  obtain ⟨z,hz,hn⟩ := ((nearby two hy p s).and_eventually
    (cv.continuousAt.eventually_ne (sub_ne_zero.mpr ne))).exists
  exact hn (sub_eq_zero.mpr (law z hz))

end
end Max.Hypotheses.PolyMax.Scratch.Resolution.HeightApolloniusSurface
