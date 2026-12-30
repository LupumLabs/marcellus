import Max.Hypotheses.PolyMax.Scratch.Resolution.HeightApolloniusParity

/-! # Every nonconstant distance profile must occur evenly

Multiplicity is computed in a different univariate restriction for
each desired class. The same pivot works for all of them. In
particular other classes may have their own ties or constant members.
-/

namespace Max.Hypotheses.PolyMax.Scratch.Resolution.HeightApolloniusFibers

open HeightApolloniusForm HeightApolloniusPolar HeightApolloniusRestriction
open HeightApolloniusSurface HeightApolloniusProfiles HeightApolloniusParity
open HeightApolloniusCurve (den)
open Polynomial Finset
open scoped RealInnerProductSpace Classical

set_option autoImplicit false
noncomputable section

variable {ι : Type*} {p : ι → Space} {s : Finset ι} {A : Form} {x : Space}

/-- The constant normalized function is exempt from the parity requirement. -/
def Paired (A : Form) (x : Space) (p : ι → Space) (s : Finset ι) :=
  ∀ f : visible A p s → ℝ, f ≠ 1 →
    Even (s.filter fun i => profile (visible A p s) x (p i) = f).card

theorem necessary (hx : x ∈ visible A p s) (sq : SquareAt A x p s) : Paired A x p s := by
  intro f nonconstant
  let F (i : ι) := profile (visible A p s) x (p i)
  change Even (s.filter fun i => F i = f).card
  rcases (s.filter fun i => F i = f).eq_empty_or_nonempty with h | ⟨i,hi⟩
  · simp [h]
  obtain ⟨im,rfl⟩ := mem_filter.mp hi
  let t := s.filter fun j => F j ≠ F i
  have off (z) (hz : z ∈ visible A p s) : z ≠ p i := hz.2 i im
  obtain ⟨u,hu,live,nd,sep⟩ := HeightApolloniusBisector.choose (s := t) (q := p)
    hx (fun _ hz => hz.1) off nonconstant
    (fun j hj => hx.2 j (mem_filter.mp hj).1) (fun _ hj => (mem_filter.mp hj).2.symm)
  obtain ⟨v,hv,orth,even⟩ := HeightApolloniusBisector.perpendicular
    (normal A x) (u-inv (p i-x))
  obtain ⟨L,R,rn,eq⟩ := identity hx.1 hu hv orth hx.2 sq
  have pr := HeightApolloniusPrime.prime hv (sub_ne_zero.mpr live) even
  have deg := HeightApolloniusPrime.degree (sub_ne_zero.mpr live) even
  have guard : ¬ den v (u-inv (p i-x)) ∣ den v u :=
    fun d => nd (HeightApolloniusPrime.leading hv (sub_ne_zero.mpr live) even d)
  have fn (j) (hj : j ∈ s) : factor x u v (p j) ≠ 0 :=
    mul_ne_zero (C_ne_zero.mpr (pow_ne_zero _ (dist_ne_zero.mpr (hx.2 j hj))))
      (HeightApolloniusPrime.live _ hv)
  exact parity pr deg guard rn _ fn eq (fun j => F j = F i)
    (charge hx hu hv orth im live even fun j hj h => sep j (mem_filter.mpr ⟨hj,h⟩))

end
end Max.Hypotheses.PolyMax.Scratch.Resolution.HeightApolloniusFibers
