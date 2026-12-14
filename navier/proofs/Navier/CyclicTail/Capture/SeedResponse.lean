import Navier.CyclicTail.Capture.PeakResponse
import Navier.CyclicTail.PeakSeedChecks

/-!
# Conditional global response from the concrete orbit proposal

The center count and global exclusions are independent of the finite
propagation tests. No additional seed, generator or frame data enter.
-/

namespace Navier.CyclicTail.Lattice.Relaxation.Transient

open PeakSeed

set_option autoImplicit false

theorem PeakNodes.response_of_seed (grid : PeakNodes) (nodes : RivalNodes) (outer : OuterHeights)
    (p : Replay (Octant.frame 15) 13) (tests : Seed.Remaining p) (count : CenterCount) :
    let I := Set.Ioo (0.0499986 : ℝ) 0.0500014
    let T := deriv logRatePeak
    StrictConcaveOn ℝ I T ∧ ∀ r ∈ I,
      (∃! t, RatePeakTime r t) ∧ RatePeakTime r (T r) ∧
      T r ∈ Set.Ioo (0.27608 : ℝ) 0.27610 ∧
      deriv T r ∈ Set.Icc 1 (100 / 49) ∧
      deriv (deriv T) r ∈ Set.Icc (-12.2) (-0.58) ∧
      ∀ q ∈ I, T r + deriv T r * (q - r) - T q ∈
        Set.Icc (0.29 * (q - r) ^ 2) (6.1 * (q - r) ^ 2) := by
  obtain ⟨m, data⟩ := Seed.center_data p tests count
  refine ⟨grid.strictConcave_time nodes outer m data, fun r hr => ?_⟩
  obtain ⟨unique, _, cell, winner, _, speed⟩ :=
    grid.continuation_of_measurements nodes outer m hr
  exact ⟨unique, winner, cell, speed, grid.signed_acceleration nodes outer m data hr,
    fun _ hq => grid.tangent_error nodes outer m data hr hq⟩

end Navier.CyclicTail.Lattice.Relaxation.Transient

/-- info: 'Navier.CyclicTail.Lattice.Relaxation.Transient.PeakNodes.response_of_seed' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.CyclicTail.Lattice.Relaxation.Transient.PeakNodes.response_of_seed
