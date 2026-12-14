import Mhd.Hall.HallGuideCovariance
import Mhd.Hall.HallMidpointDirectional

/-!
# Transverse Hall layers

The material and fluctuation share both tangential symmetries. The guide
can point in any direction. Only the fluctuation has zero normal component.
-/

namespace Mhd.HallMidpoint

open HallAdjoint (Triple hallCross)
open HallAdjoint.Periodic (Field)
open NativeHallGuide HallGuideCovariance

variable {Site : Type*} {grid : Grid Site} {u : Density Site} {k : Site → ℝ}

structure Layered (grid : Grid Site) {α : Type*} (u : Site → α) : Prop where
  y : u ∘ grid.wraps.y = u
  z : u ∘ grid.wraps.z = u

structure TransverseLayers (grid : Grid Site) (u : Density Site) : Prop extends Layered grid u where
  normal : ∀ p, (u p).1 = 0

private theorem electric_translate {s : Equiv.Perm Site} (hs : CommutesWithWraps grid s)
    (v : Density Site) :
    bilinearElectric grid (k ∘ s) (u ∘ s) (v ∘ s) = bilinearElectric grid k u v ∘ s := by
  rw [bilinearElectric, bilinearElectric, current_translate hs, gatherEdges_translate hs,
    pairing_translate hs, gatherEdges_translate hs, ← scatter_translate hs]
  rfl

private theorem Layered.electric {v : Density Site} (hk : Layered grid k)
    (hu : Layered grid u) (hv : Layered grid v) : Layered grid (bilinearElectric grid k u v) := by
  constructor
  · rw [← electric_translate (CommutesWithWraps.wrapY grid), hk.y, hu.y, hv.y]
  · rw [← electric_translate (CommutesWithWraps.wrapZ grid), hk.z, hu.z, hv.z]

private theorem Layered.curl_x (hu : Layered grid u) (p : Site) : (curl grid u p).1 = 0 := by
  have hy : u (grid.wraps.y p) = u p := congrFun hu.y p
  have hz : u (grid.wraps.z p) = u p := congrFun hu.z p
  simp [curl, Field.ofComponents, Field.y, Field.z, hy, hz]

private theorem Layered.current_x (hu : Layered grid u) (p : Site) : (current grid u p).1 = 0 := by
  have hy : u (grid.wraps.y.symm p) = u p := by
    simpa using (congrFun hu.y (grid.wraps.y.symm p)).symm
  have hz : u (grid.wraps.z.symm p) = u p := by
    simpa using (congrFun hu.z (grid.wraps.z.symm p)).symm
  simp [current, Field.ofComponents, Field.y, Field.z, hy, hz]

private theorem longitudinal (hu : Layered grid u) (hx : ∀ p, (u p).1 = 0) (p : Site) :
    (bilinearElectric grid k u u p).2 = 0 := by
  have hj (q : Site) : (gatherEdges grid (current grid u) q).1 = 0 := by
    simp [gatherEdges, Module.End.mul_apply, Field.ofComponents, Field.x, hu.current_x]
  have hb (q : Site) : (gatherEdges grid (pairing grid u) q).1 = 0 := by
    simp [pairing, gatherFaces, scatter, gatherEdges, Module.End.mul_apply,
      Field.ofComponents, Field.x, hx]
  simp [bilinearElectric, scatter, Module.End.mul_apply, Field.ofComponents, Field.y, Field.z,
    hallCross, hj, hb]

/-- A longitudinal layered electric field has zero curl, even across jumps. -/
theorem TransverseLayers.rate_zero (hu : TransverseLayers grid u) (hk : Layered grid k) :
    rate grid k u = 0 := by
  have he := hk.electric hu.toLayered hu.toLayered
  rw [← bilinearRate_self, bilinearRate, neg_eq_zero]
  funext p
  apply Prod.ext (he.curl_x p)
  have hl := longitudinal (k := k) hu.toLayered hu.normal
  have hy : bilinearElectric grid k u u (grid.wraps.y p) = _ := congrFun he.y p
  have hz : bilinearElectric grid k u u (grid.wraps.z p) = _ := congrFun he.z p
  simp [curl, Field.ofComponents, Field.x, Field.y, Field.z, hy, hz, hl]

variable [Fintype Site] {guide : Triple} {h : ℝ} {a : Density Site}

private theorem solution_invariant {s : Equiv.Perm Site} (hs : CommutesWithWraps grid s)
    (hk : k ∘ s = k) (ha : a ∘ s = a)
    (solve : guidePreconditioner grid k guide h u = a) : u ∘ s = u := by
  apply guidePreconditioner_injective grid k guide h
  rw [solve, ← ha, ← solve]
  have he := electric_translate (u := u) (k := k) hs (constant guide)
  rw [hk, show constant guide ∘ s = constant guide by rfl] at he
  change u ∘ s - (h / 2) • -curl grid (bilinearElectric grid k (u ∘ s) (constant guide)) = _
  rw [he, curl_translate hs]
  rfl

/-- Tangential translations commute with the guide solve. Its curl update
has no normal component on the resulting invariant subspace. -/
theorem TransverseLayers.solve (ha : TransverseLayers grid a) (hk : Layered grid k)
    (solve : guidePreconditioner grid k guide h u = a) : TransverseLayers grid u := by
  have hu : Layered grid u :=
    ⟨solution_invariant (CommutesWithWraps.wrapY grid) hk.y ha.y solve,
      solution_invariant (CommutesWithWraps.wrapZ grid) hk.z ha.z solve⟩
  have hg : Layered grid (constant guide) := ⟨rfl, rfl⟩
  refine ⟨hu, fun p ↦ ?_⟩
  have hp := congrArg (fun v : Density Site ↦ (v p).1) solve
  change (u p).1 - (h / 2) * -(curl grid (bilinearElectric grid k u (constant guide)) p).1 =
    (a p).1 at hp
  simpa [(hk.electric hu hg).curl_x, ha.normal] using hp

/-- On this invariant subspace, the guide equation is the full midpoint equation. -/
theorem TransverseLayers.root (ha : TransverseLayers grid a) (hk : Layered grid k)
    (solve : guidePreconditioner grid k guide h u = a) :
    midpointResidual grid k guide h a u = 0 := by
  rw [midpointResidual, rate_add_constant, (ha.solve hk solve).rate_zero hk, add_zero,
    sub_right_comm, sub_eq_zero]
  exact solve

end Mhd.HallMidpoint
