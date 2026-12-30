import Max.Hypotheses.PolyMax.Scratch.Resolution.HeightApolloniusEquilibrium
import Max.Hypotheses.PolyMax.Scratch.Resolution.HeightApolloniusRayReach

/-! # Singular directions on a projected field graph

Along any regular spatial arc mapped to the bias line, the field
derivative kills the tangent exactly at the transverse singular
points, provided transversality is known wherever singularity is
tested. The implication from a killed tangent needs no such guard.
-/

namespace Max.Hypotheses.PolyMax.Scratch.Resolution.HeightApolloniusRayGradient

open Electrostatics Diagonal Diagonal.RayTransverse HeightApolloniusRayChart
open HeightApolloniusJet HeightApolloniusSheet HeightApolloniusObservation
open ContinuousLinearMap Filter Topology

set_option autoImplicit false
noncomputable section

variable {n : ℕ} {p : Fin n → Space} {q : Fin n → ℝ} {c v x : Space}
  {a t : ℝ} {u : ℝ → Space} {j : Fin 3}

theorem scalar (eq : fderiv ℝ (field p q) x v = a • c) (sing : RayStrata.det p q x = 0)
    (tr : Transverse p q c x) : a = 0 := by
  by_contra nz
  obtain ⟨L,_,onto⟩ := tr
  let D := fderiv ℝ (field p q) x
  have sur : Function.Surjective D := by
    intro w
    obtain ⟨y,h⟩ := onto w
    refine ⟨y + L y • (a⁻¹ • v),?_⟩
    dsimp only [D]
    rw [map_add,map_smul,map_smul,eq,inv_smul_smul₀ nz]
    exact h
  exact (det_ne_iff_bijective D).mpr
    ⟨(LinearMap.injective_iff_surjective (f := D.toLinearMap)).mpr sur,sur⟩ sing

theorem singular (nz : v ≠ 0) (kill : fderiv ℝ (field p q) x v = 0) :
    RayStrata.det p q x = 0 := by
  exact by_contra fun ne => nz (((det_ne_iff_bijective _).mp ne).1
    (kill.trans (map_zero _).symm))

theorem compare (off : ∀ i, u t ≠ p i) (nz : c j ≠ 0) (hu : HasDerivAt u v t)
    (all : ∀ᶠ s in 𝓝 t, Parallel c (field p q (u s)))
    (der : HasDerivAt (fun s => field p q (u s) j) a t) :
    fderiv ℝ (field p q) (u t) v = (a / c j) • c := by
  have d := (analyticAt_field off q).differentiableAt.hasFDerivAt.comp_hasDerivAt t hu
  refine d.unique (((der.div_const (c j)).smul_const c).congr_of_eventuallyEq ?_)
  exact all.mono fun _ h => (restore nz h).symm

theorem motion {P Q : Poly} {k : Fin 3} {I : Set ℝ} {f : ℝ → Point}
    (G : Chart P Q k I f) (ht : t ∈ I) :
    ∃ v : Space, v ≠ 0 ∧ HasDerivAt (fun s => point (f s)) v t := by
  have d := (smooth G ht).hasDerivAt
  refine ⟨_,?_,d⟩
  intro hv
  have proj := (EuclideanSpace.proj k : Space →L[ℝ] ℝ).hasFDerivAt.comp_hasDerivAt t d
  have id : (fun s => (point (f s)) k) =ᶠ[𝓝 t] fun s => s :=
    (G.op.eventually_mem ht).mono fun _ h => G.right _ h
  have eq := proj.unique ((hasDerivAt_id' t).congr_of_eventuallyEq id)
  rw [hv,map_zero] at eq
  exact zero_ne_one eq

end
end Max.Hypotheses.PolyMax.Scratch.Resolution.HeightApolloniusRayGradient
