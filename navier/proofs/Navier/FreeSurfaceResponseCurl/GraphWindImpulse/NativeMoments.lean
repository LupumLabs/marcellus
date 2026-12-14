import Navier.FreeSurfaceResponseCurl.GraphWindImpulse.MomentNodes
import Navier.FreeSurfaceResponseCurl.GraphWindImpulse.NativeSamples

/-! The computed native graph and lid time moments for each original
Cartesian test row. -/

namespace Navier.FreeSurfaceResponseCurl.GraphWindImpulse

open Projection
open GraphFlux.ExactSpectrum (realRadical)
open scoped BigOperators

set_option autoImplicit false
set_option warningAsError true

noncomputable section

theorem NativeSamples.graphMoments_denote {c : Trajectory} (native : NativeSamples c)
    (checked : native.Matches) (k : BasisIndex) (j : Fin 3)
    (active : c.active k) (time : j.val ≤ c.temporalDegree) :
    realRadical (native.graphMoments k j) = graphMoment c k j := by
  rw [NativeSamples.graphMoments, if_pos ⟨active, time⟩, graphMoment_quadrature c active j time,
    map_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [(native.graph i).row_eq native.profile k (node c i) true (checked.graph i)
    (checked.profile k active), map_mul, AlgHom.commutes]
  change ((c.duration * (node c i) ^ j.val * barycentricWeight c i : ℚ) : ℝ) * _ = _
  rw [mul_right_comm c.duration]
  rfl

theorem NativeSamples.lidMoments_denote {c : Trajectory} (native : NativeSamples c)
    (checked : native.Matches) (k : BasisIndex) (j : Fin 3)
    (active : c.active k) (time : j.val ≤ c.temporalDegree) :
    realRadical (native.lidMoments k j) = lidMoment c k j := by
  have start := (native.lid 0).row_eq native.profile k 0 false (checked.lid 0) (checked.profile k active)
  have finish := (native.lid 1).row_eq native.profile k 1 false (checked.lid 1) (checked.profile k active)
  rw [NativeSamples.lidMoments, if_pos ⟨active, time⟩, lidMoment_samples c active, start, finish,
    map_add, map_mul, map_mul, AlgHom.commutes, AlgHom.commutes]
  simp only [lidStartWeight, lidEndWeight, Nat.cast_mul, Nat.cast_add, Nat.cast_one, Nat.cast_ofNat]
  rfl

def sourceImpulse (c : Trajectory) (k : BasisIndex) : ℝ := graphMoment c k 0 - lidMoment c k 0

theorem NativeSamples.impulse_denotes {c : Trajectory} (native : NativeSamples c)
    (checked : native.Matches) (k : BasisIndex) (active : c.active k) :
    realRadical (impulseDifference native.graphMoments native.lidMoments k) = sourceImpulse c k := by
  rw [impulseDifference, map_sub, native.graphMoments_denote checked k 0 active (Nat.zero_le _),
    native.lidMoments_denote checked k 0 active (Nat.zero_le _), sourceImpulse]

end
end Navier.FreeSurfaceResponseCurl.GraphWindImpulse
