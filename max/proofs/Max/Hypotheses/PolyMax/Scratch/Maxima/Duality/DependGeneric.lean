import Max.Hypotheses.PolyMax.Scratch.Maxima.Duality.DependRows
import Max.Hypotheses.PolyMax.Scratch.Maxima.Duality.DependExample

/-! # Generic rank suffices for the two-point conjecture

The full-rank example can be used to deform every straddling configuration.
The eight rows are independent arbitrarily close to any such configuration.
Failure of separation is open, so excluding every full-rank failure also
excludes failure at all exceptional ranks. This does not assign a specific
rank to each exceptional configuration.
-/

namespace Max.Hypotheses.PolyMax.Scratch.Maxima.Duality.DependGeneric

open Jet Cone Rank DependRoute DependRays DependOpen Exclusion Filter Topology
open DependExample (first second bottom top)
open Module

set_option autoImplicit false
noncomputable section

variable {a b x y : V}

/-- The annihilator of the eight corner modes has dimension two. -/
def Full (a b x y : V) : Prop := LinearIndependent ℝ (rows x y a b)

theorem full_iff : Full a b x y ↔ finrank ℝ (tests x y a b) = 2 := Rank.two_iff.symm

abbrev Quad := (V × V) × (V × V)

/-- Density in the marked straddling locus. No rank is assumed at the initial point. -/
theorem density (ne : a ≠ b) (opp : Opposite a b x y) :
    ∃ᶠ z : Quad in 𝓝 ((a,b),(x,y)), Full z.1.1 z.1.2 z.2.1 z.2.2 := by
  let A := line a first
  let B := line b second
  have ha : Motion A := segment _ _
  have hb : Motion B := segment _ _
  obtain ⟨ux,uy⟩ := off_line opp ne
  obtain ⟨vx,vy⟩ := off_line DependExample.opposite DependExample.distinct
  obtain ⟨X,x₀,x₁,mx,ax,bx⟩ := deform ha hb (x := x) (y := bottom)
    (by simpa [A,B] using ux) (by simpa [A,B] using vx)
  obtain ⟨Y,y₀,y₁,my,ay,by'⟩ := deform ha hb (x := y) (y := top)
    (by simpa [A,B] using uy) (by simpa [A,B] using vy)
  have ht : Tendsto (fun t => ((A t,B t),(X t,Y t))) (𝓝 0) (𝓝 ((a,b),(x,y))) := by
    simpa [A,B,x₀,y₀] using ((ha.cont.prodMk hb.cont).prodMk (mx.cont.prodMk my.cont)).tendsto
  have li : LinearIndependent ℝ (rows (X 1) (Y 1) (A 1) (B 1)) := by
    simpa [A,B,x₁,y₁] using DependExample.independent
  have often := DependLinear.frequent (u := fun t => rows (X t) (Y t) (A t) (B t))
    (DependRows.all ax ay bx by') li
  intro bad
  exact often (ht.eventually bad)

/-- Any failed certificate gives a failed configuration of full corner rank. -/
theorem generic_failure (h : ¬Separates) :
    ∃ a b x y, Failure a b x y ∧ Full a b x y := by
  obtain ⟨a,b,x,y,f⟩ := failure_iff.mp h
  have near := f.near (o := ((a,b),(x,y))) (A := fun z : Quad => z.1.1)
    (B := fun z => z.1.2) (X := fun z => z.2.1) (Y := fun z => z.2.2)
    (by fun_prop) (by fun_prop) (by fun_prop) (by fun_prop)
  obtain ⟨z,hz,fz⟩ := ((density f.ne f.opp).and_eventually near).exists
  exact ⟨_,_,_,_,fz,hz⟩

/-- The only remaining sign problem is on a two-dimensional space of tests.
This is open for the general position of the marked sites and observations. -/
def TwoForms : Prop :=
  ∀ a b x y : V, a ≠ b → Opposite a b x y → finrank ℝ (tests x y a b) = 2 →
    ∃ L : Dual ℝ Two, L ∈ tests x y a b ∧ L ≠ 0 ∧ Limits.Nonnegative x y L

theorem generic_iff : Separates ↔ TwoForms := by
  constructor
  · intro s a b x y ab opp _
    obtain ⟨L,c⟩ := s a b x y ab opp
    obtain ⟨_,ax,ay,bx,by'⟩ := distinct opp
    exact ⟨L, necessary c ax ay bx by', c.ne, Limits.extend c⟩
  intro h
  by_contra no
  obtain ⟨a,b,x,y,f,full⟩ := generic_failure no
  obtain ⟨L,test,nz,ok⟩ := h a b x y f.ne f.opp (full_iff.mp full)
  exact f.fail ⟨L,(Rank.certificate_iff f.opp).mpr ⟨test,nz,ok⟩⟩

end
end Max.Hypotheses.PolyMax.Scratch.Maxima.Duality.DependGeneric
