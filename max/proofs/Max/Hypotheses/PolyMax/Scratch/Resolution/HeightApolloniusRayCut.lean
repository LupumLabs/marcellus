import Max.Hypotheses.PolyMax.Scratch.Resolution.HeightApolloniusRayGraph
import Max.Hypotheses.PolyMax.Scratch.Resolution.HeightApolloniusCoprime

/-! # Counting isolated transverse bias events under coprime constraints

On each spatial graph, one projected coordinate or one derivative
of the axial coordinate is a nontrivial sum of at most n powers.
Only one Wronskian budget is charged. The graph covering handles
singularities of both polynomials without an event regularity loss.
-/

namespace Max.Hypotheses.PolyMax.Scratch.Resolution.HeightApolloniusRayCut

open Electrostatics HeightApolloniusRayChart HeightApolloniusRayGraph
open HeightApolloniusRayCoordinate HeightApolloniusJet HeightApolloniusCross
open HeightApolloniusSheet HeightApolloniusObservation HeightApolloniusCount
open HeightApolloniusComponents HeightApolloniusOmit HeightApolloniusAtlas
open HeightApolloniusThin HeightApolloniusCoprime MvPolynomial

set_option autoImplicit false
noncomputable section

variable {P Q : Poly} {k : Fin 3} {I : Set ℝ} {f : ℝ → Point}
  {n d N : ℕ} {p : Fin n → Space} {q : Fin n → ℝ} {c : Space} {S : Set Space}

theorem within_sheet (G : Chart P Q k I f) (hp : P.totalDegree ≤ d)
    (hq : Q.totalDegree ≤ d) (live : ∀ s ∈ I, eval (f s) (guard p) ≠ 0)
    (ne : c ≠ 0) (T : Finset ℝ) (hit : ∀ t ∈ T, t ∈ I ∧ Cut p q c (point (f t))) :
    T.card ≤ HeightApolloniusCount.price (2*d+6) n := by
  by_cases empty : T = ∅
  · simp [empty]
  obtain ⟨j,nz⟩ := pick ne
  have atT (t) (ht : t ∈ T) : Parallel c (field p q (point (f t))) := by
    obtain ⟨r,_,eq⟩ := (hit _ ht).2.1.1.2
    exact ⟨r,eq⟩
  have alt := alternative (Y := fun s => Parallel c (field p q (point (f s)))) G
    (d := 2*d+6) (by omega) (by omega) (by omega) (by omega) live
    (A := transverse p q c j) (fun u i => (small p q c j u i).trans (by omega))
    (fun _ => -(3:ℝ)/2) (fun s _ => project nz p q f s) T
    (fun _ h => ⟨(hit _ h).1,atT _ h⟩)
  refine alt.elim (fun all => ?_) id
  obtain ⟨s,hs⟩ := Finset.nonempty_iff_ne_empty.mpr empty
  have nzRate := witness G live nz all (hit s hs).1 (hit s hs).2
  rw [← Fintype.card_fin n]
  refine scalar G (by omega) (by omega) (by omega) (A := rate (normal P Q) p q j)
    (fun i => (HeightApolloniusRayCoordinate.degree hp hq p q j i).trans (by omega))
    (fun i => (radii_degree p i).trans (by omega)) (fun _ => -(5:ℝ)/2) (positive live) T ?_
  intro t h
  obtain ⟨ht,cut⟩ := hit t h
  exact ⟨ht,Curve.single_of_nonzero G.con
    (fun s h => analytic_value G h _ _ _ (positive live s h)) ht
    (vanish G live nz all ht cut) nzRate⟩

theorem transverse_pair (hp : P.totalDegree ≤ d) (hq : Q.totalDegree ≤ d)
    (meet : ∀ y ∈ S, meets P Q y) (ne : c ≠ 0) (ev : ∀ y ∈ S, Cut p q c y) :
    S.encard ≤ (↑(graphs d n * HeightApolloniusCount.price (2*d+6) n) : ℕ∞) := by
  apply HeightApolloniusComponents.transfer hp hq meet (p := p) (fun _ h => (ev _ h).1.1.1.1)
  intro _ _ _ G live T hit
  exact within_sheet G hp hq live ne T fun _ h => ⟨(hit _ h).1,ev _ (hit _ h).2⟩

theorem thin (h : Thin (sample S) N) (ne : c ≠ 0) (ev : ∀ y ∈ S, Cut p q c y) :
    S.encard ≤ folds (N+1) n :=
  HeightApolloniusAtlas.transfer h fun _ sub _ _ a b hit =>
    transverse_pair a b hit ne (fun y hy => ev y (sub hy))

theorem pair (a : Equation S d P) (b : Equation S d Q) (cop : IsRelPrime P Q)
    (ne : c ≠ 0) (ev : ∀ y ∈ S, Cut p q c y) :
    S.encard ≤ folds (HeightApolloniusCoprime.degree d) n :=
  thin (deficient a b cop) ne ev

end
end Max.Hypotheses.PolyMax.Scratch.Resolution.HeightApolloniusRayCut
