import Max.Hypotheses.PolyMax.Scratch.Resolution.HeightApolloniusRayCoordinate

/-! # Exceptional case where every position maps to the chosen line

If all projected rows vanish on one connected graph, each transverse
critical point makes the axial velocity vanish. Conversely, if this
velocity vanishes identically, every point of the graph is singular.
Then the original critical position cannot be isolated on the line.
-/

namespace Max.Hypotheses.PolyMax.Scratch.Resolution.HeightApolloniusRayGraph

open Electrostatics Diagonal Diagonal.RayTransverse HeightApolloniusRayChart
open HeightApolloniusJet HeightApolloniusCross HeightApolloniusSheet
open HeightApolloniusObservation HeightApolloniusVelocity HeightApolloniusCount
open HeightApolloniusRayGradient HeightApolloniusRayCoordinate MvPolynomial Filter Topology

set_option autoImplicit false
noncomputable section

variable {P Q : Poly} {k j : Fin 3} {I : Set ℝ} {f : ℝ → Point} {t : ℝ}
  {n : ℕ} {p : Fin n → Space} {q : Fin n → ℝ} {c : Space}

def Cut (p : Fin n → Space) (q : Fin n → ℝ) (c x : Space) :=
  HeightApolloniusRayFiber.Isolated p q c x ∧ RayTransverse.Transverse p q c x

def rateAt (V : Triple) (p : Fin n → Space) (q : Fin n → ℝ) (j : Fin 3) (f : ℝ → Point) :=
  value f (rate V p q j) (radii p) (fun _ => -(5:ℝ)/2)

theorem motion_eq (G : Chart P Q k I f) (live : ∀ s ∈ I, eval (f s) (guard p) ≠ 0)
    (nz : c j ≠ 0) (all : ∀ s ∈ I, Parallel c (field p q (point (f s)))) (ht : t ∈ I) :
    ∃ v : Space, v ≠ 0 ∧ fderiv ℝ (field p q) (point (f t)) v =
      (rateAt (normal P Q) p q j f t / observe f (normal P Q k) t / c j) • c := by
  obtain ⟨v,ne,du⟩ := motion G ht
  exact ⟨v,ne,compare ((valid _ _).mp (live _ ht)) nz du
    ((G.op.eventually_mem ht).mono all) (derivative G ht (positive live _ ht) q j)⟩

theorem vanish (G : Chart P Q k I f) (live : ∀ s ∈ I, eval (f s) (guard p) ≠ 0)
    (nz : c j ≠ 0) (all : ∀ s ∈ I, Parallel c (field p q (point (f s)))) (ht : t ∈ I)
    (cut : Cut p q c (point (f t))) : rateAt (normal P Q) p q j f t = 0 := by
  obtain ⟨_,_,eq⟩ := motion_eq G live nz all ht
  have z := HeightApolloniusRayGradient.scalar eq cut.1.1.1.2 cut.2
  exact by_contra fun ne => (div_ne_zero (div_ne_zero ne (G.live _ ht)) nz) z

theorem witness (G : Chart P Q k I f) (live : ∀ s ∈ I, eval (f s) (guard p) ≠ 0)
    (nz : c j ≠ 0) (all : ∀ s ∈ I, Parallel c (field p q (point (f s)))) (ht : t ∈ I)
    (cut : Cut p q c (point (f t))) : ∃ s ∈ I, rateAt (normal P Q) p q j f s ≠ 0 := by
  by_contra! flat
  have near := (HeightApolloniusObservation.smooth G ht).continuousAt.eventually cut.1.2
  obtain ⟨s,ne,hs,uniq⟩ := ((avoid G ht).and
    (((G.op.eventually_mem ht).and near).filter_mono nhdsWithin_le_nhds)).exists
  obtain ⟨v,vne,eq⟩ := motion_eq G live nz all hs
  rw [flat _ hs,zero_div,zero_div,zero_smul] at eq
  exact ne (uniq (all s hs) (singular vne eq))

end
end Max.Hypotheses.PolyMax.Scratch.Resolution.HeightApolloniusRayGraph
