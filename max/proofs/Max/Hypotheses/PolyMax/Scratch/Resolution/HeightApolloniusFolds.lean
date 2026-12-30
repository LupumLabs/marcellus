import Max.Hypotheses.PolyMax.Scratch.Resolution.HeightApolloniusDemand
import Max.Hypotheses.PolyMax.Scratch.Resolution.HeightApolloniusComponents

/-! # Arbitrary ordinary folds under two transverse position relations

The moved label is fixed and the strength at the event is arbitrary.
On each connected graph either some polar coordinate is nontrivial,
or the whole graph is polar and every ordinary fold contributes an
isolated zero of the derivative of the demanded increment. The cost
per graph is therefore a single scalar budget.
-/

namespace Max.Hypotheses.PolyMax.Scratch.Resolution.HeightApolloniusFolds

open HeightApolloniusJet HeightApolloniusCross HeightApolloniusSheet
open HeightApolloniusObservation HeightApolloniusProjection HeightApolloniusDemand
open HeightApolloniusCount HeightApolloniusComponents
open SignSpread ArcWitness MvPolynomial Set Filter Topology

set_option autoImplicit false
noncomputable section

variable {P Q : Poly} {k : Fin 3} {I : Set ℝ} {f : ℝ → Point} {t : ℝ}
  {n d : ℕ} {p : Fin n → Space} {q : Fin n → ℝ} {i : Fin n}

theorem contact (e : Ordinary p q i (point (f t))) : test p q i f t = 0 := by
  obtain ⟨u,v,crit,_⟩ := e
  have eq := (Polar.characterize.mp crit.root).2
  rw [test,eq]
  exact crit.root.2

theorem stationary (G : Chart P Q k I f) (live : ∀ s ∈ I, eval (f s) (guard p) ≠ 0)
    (ht : t ∈ I) (e : Ordinary p q i (point (f t))) (all : ∀ s ∈ I, test p q i f s = 0) :
    Curve.Single (fun s => value f (coeff (normal P Q) p q i) (radii p)
      (fun _ => -(5:ℝ)/2) s = 0) t := by
  obtain ⟨u,v,crit,fold⟩ := e
  have change : demand f p q i t = u :=
    (actual f t p q i).trans (Polar.characterize.mp crit.root).2
  rw [← change] at crit fold
  have near := G.op.eventually_mem ht
  have pos := positive live
  have nz : mult f (normal P Q k) (radii p i) t ≠ 0 := div_ne_zero (by norm_num)
    (mul_ne_zero (mul_ne_zero (by norm_num) (Real.sqrt_pos.mpr (pos _ ht i)).ne') (G.live _ ht))
  have an := analytic_value G ht (coeff (normal P Q) p q i) (radii p)
    (fun _ => -(5:ℝ)/2) (pos _ ht)
  have one := ArcDichotomy.either (Y := test p q i f) (w := fun s => point (f s))
    (H := demand f p q i) (c := mult f (normal P Q k) (radii p i)) crit fold
    (HeightApolloniusObservation.smooth G ht) (avoid G ht)
    (near.mono fun _ h => derivative G h (pos _ h) q i) nz an
    (Eventually.of_forall fun s => by rw [actual,test])
  apply one.resolve_left
  intro h
  obtain ⟨s,ne,hs⟩ := (h.2.and (near.filter_mono nhdsWithin_le_nhds)).exists
  exact ne (all s hs)

theorem within_sheet (G : Chart P Q k I f) (hp : P.totalDegree ≤ d)
    (hq : Q.totalDegree ≤ d) (live : ∀ s ∈ I, eval (f s) (guard p) ≠ 0)
    (T : Finset ℝ) (hit : ∀ t ∈ T, t ∈ I ∧ Ordinary p q i (point (f t))) :
    T.card ≤ price (2*d+6) n := by
  have alt := alternative (Y := fun s => test p q i f s = 0) G (d := 2*d+6)
    (by omega) (by omega) (by omega) (by omega) live (A := plane p q i)
    (fun u j => (plane_degree p q i u j).trans (by omega)) (fun _ => -(5:ℝ)/2)
    (fun s h => law ((valid _ _).mp (live s h)) q i) T
    (fun _ h => ⟨(hit _ h).1,contact (hit _ h).2⟩)
  refine alt.elim (fun all => ?_) id
  rw [← Fintype.card_fin n]
  exact scalar G (by omega) (by omega) (by omega)
    (HeightApolloniusDemand.degree hp hq p q i)
    (fun j => (radii_degree p j).trans (by omega))
    (fun _ => -(5:ℝ)/2) (positive live) T fun _ h =>
      ⟨(hit _ h).1,stationary G live (hit _ h).1 (hit _ h).2 all⟩

theorem column {S : Set Space} (hp : P.totalDegree ≤ d) (hq : Q.totalDegree ≤ d)
    (meet : ∀ y ∈ S, meets P Q y) (folds : ∀ y ∈ S, Ordinary p q i y) :
    S.encard ≤ (↑(graphs d n * price (2*d+6) n) : ℕ∞) := by
  have off (y) (h : y ∈ S) : ∀ j, y ≠ p j := by
    obtain ⟨_,_,c,_⟩ := folds y h
    have a := c.root.1
    rwa [Prepared.line,SignSpread.Generic.sites] at a
  apply transfer hp hq meet off
  intro _ _ _ G live T hit
  exact within_sheet G hp hq live T fun _ h => ⟨(hit _ h).1,folds _ (hit _ h).2⟩

end
end Max.Hypotheses.PolyMax.Scratch.Resolution.HeightApolloniusFolds
