import Navier.FreeSurfaceResponseCurl.GraphWindImpulse.NativeKinetic
import Navier.FreeSurfaceResponseCurl.GraphWindImpulse.Trajectory

/-! The corrected endpoint retains the original height and time words and
only carries the active velocity coefficients of the same order. -/

open Aeneas Aeneas.Std

namespace Navier.FreeSurfaceResponseCurl.GraphWindImpulse

open Navier.FreeSurfaceResponse ResidualWords
open Navier.FreeSurfaceResponseDetailSource
open Navier.FreeSurfaceResponseDetailSource.ArrayFacts (entry)
open Navier.Semantics.FreeSurfaceHorizontalRealization
open Projection Transport
open scoped BigOperators

set_option autoImplicit false
set_option warningAsError true

noncomputable section

def sourceEndpointRate (c : Trajectory) : Rate := (Continuation.sourceBase c.receipt).velocity

def maskRate (order : Order) (rate : RadicalRate) : RadicalRate :=
  fun s m ph i => if i.val < order s then rate s m ph i else 0

theorem activeVelocity_maskRate (p : Parameters) (order : Order) (rate : RadicalRate) :
    activeVelocity p order (realRate (maskRate order rate)) = activeVelocity p order (realRate rate) := by
  simp only [activeVelocity_eq_sum]
  funext z x i
  refine Finset.sum_congr rfl fun k _ => ?_
  rcases k with ⟨s, m, ph, j⟩
  by_cases h : j.val < order (basisSector s) <;> simp [basisWeight, realRate, maskRate, h]

structure SplitEndpoint where
  velocity : RadicalRate
  heightWords : Fin 3 → Fin 2 → U64
  timeWord : U64

def sourceSplitEndpoint (c : Trajectory) (a b : Rate) : SplitEndpoint where
  velocity := maskRate c.order (toRadicalRate (sourceEndpointRate c + a) b)
  heightWords := fun m ph => (entry (entry (Commit.endpoint c.receipt) m).height ph).bits
  timeWord := (Commit.endpointTime c.receipt).bits

def sourceSplitVelocity (c : Trajectory) (a b : Rate) : SlabVelocity :=
  activeVelocity c.parameters c.order (realRate (sourceSplitEndpoint c a b).velocity)

def sourceSplitHeight (c : Trajectory) (a b : Rate) : Horizontal → ℝ :=
  physicalHeight c.parameters (fun m => WithLp.toLp 2
    (fun ph => (rationalWord ((sourceSplitEndpoint c a b).heightWords m ph).val : ℝ)))

theorem sourceSplitEndpoint_active (c : Trajectory) (a b : Rate)
    (s : Navier.FreeSurfaceResponseDetail.Sector) (m : Fin 3) (ph : Fin 2) (i : Fin 8)
    (active : i.val < c.order s) :
    (sourceSplitEndpoint c a b).velocity s m ph i =
      (⟨sourceEndpointRate c s m ph i + a s m ph i, b s m ph i / 2⟩ : GraphFlux.Radical) := by
  simp only [sourceSplitEndpoint, maskRate, if_pos active, toRadicalRate, Pi.add_apply]

theorem sourceSplitEndpoint_inactive (c : Trajectory) (a b : Rate)
    (s : Navier.FreeSurfaceResponseDetail.Sector) (m : Fin 3) (ph : Fin 2) (i : Fin 8)
    (inactive : c.order s ≤ i.val) :
    (sourceSplitEndpoint c a b).velocity s m ph i = 0 := by
  simp only [sourceSplitEndpoint, maskRate, if_neg (not_lt_of_ge inactive)]

theorem sourceSplitHeight_eq (c : Trajectory) (a b : Rate) :
    sourceSplitHeight c a b = c.graph 1 := by
  have graph := c.graph_stored (c.duration : ℝ)
  rw [div_self c.duration_pos.ne'] at graph
  change c.graph 1 = GraphKinetic.storedGraph c.receipt c.admitted (GraphKinetic.duration c.receipt) at graph
  rw [GraphKinetic.storedGraph_end _ _ c.duration_pos.ne'] at graph
  rw [graph]
  rfl

theorem sourceSplitVelocity_eq (c : Trajectory) (a b : Rate) :
    sourceSplitVelocity c a b =
      c.velocity 1 + activeVelocity c.parameters c.order (realRate (toRadicalRate a b)) := by
  rw [sourceSplitVelocity, sourceSplitEndpoint, activeVelocity_maskRate, ← toRadicalRate_add_rational, realRate_add,
    c.velocity_endpoint, ← sourceEndpointRate, ← realRate_rationalRate]
  let u := realRate (rationalRate (sourceEndpointRate c))
  let v := realRate (toRadicalRate a b)
  change activeVelocity c.parameters c.order (fun s m ph i => u s m ph i + v s m ph i) =
    fun z x i => activeVelocity c.parameters c.order u z x i + activeVelocity c.parameters c.order v z x i
  simpa only [one_mul] using activeVelocity_add_scaled c.parameters c.order u v 1

end
end Navier.FreeSurfaceResponseCurl.GraphWindImpulse
