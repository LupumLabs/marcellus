import Max.Heat.PatchComplement

/-! Transport across a change of the supported physical test rows. -/

namespace Max.PatchKernelTransport

open Matrix Max.MixedPairing Max.PatchComplement

set_option autoImplicit false

variable {U T : Type*} [Fintype U] [Fintype T]

/-- Charge the lift of the row defect in the same graph energy as the nominal
bound. The lift is orthogonal to the nominal kernel in that graph metric. -/
theorem energy_le_on_true_kernel [DecidableEq T]
    (graph cut : Matrix U U ℝ) (rows nominalRows : Matrix T U ℝ) (lift : Matrix U T ℝ)
    {nominal drift : ℝ} (nominal_nonnegative : 0 ≤ nominal) (drift_nonnegative : 0 ≤ drift)
    (graph_symmetric : graph.IsSymm) (cut_symmetric : cut.IsSymm)
    (cut_nonnegative : QuadraticNonnegative cut) (cut_le_graph : EnergyLe cut graph)
    (right_inverse : nominalRows * lift = 1)
    (orthogonal : ∀ u w, nominalRows *ᵥ u = 0 → mixed graph u (lift *ᵥ w) = 0)
    (nominal_bound : KernelEnergyBound graph cut nominalRows (nominal ^ 2))
    (drift_bound : ∀ q, rows *ᵥ q = 0 → energy graph (lift *ᵥ ((nominalRows - rows) *ᵥ q)) ≤
      drift ^ 2 * energy graph q) :
    KernelEnergyBound graph cut rows ((nominal + drift) ^ 2) := by
  intro q feasible
  let z := lift *ᵥ ((nominalRows - rows) *ᵥ q)
  let u := q - z
  have checked : nominalRows *ᵥ u = 0 := by
    dsimp [u, z]
    rw [mulVec_sub, mulVec_mulVec, right_inverse, one_mulVec,
      sub_mulVec, feasible, sub_zero, sub_self]
  have add_eq : u + z = q := sub_add_cancel q z
  have graph_nonnegative v : 0 ≤ energy graph v :=
    (cut_nonnegative v).trans (cut_le_graph v)
  have graph_split : energy graph q = energy graph u + energy graph z := by
    calc
      energy graph q = energy graph (u + z) := congrArg (energy graph) add_eq.symm
      _ = energy graph u + energy graph z := by
        rw [energy_add_of_isSymm graph graph_symmetric,
          orthogonal u ((nominalRows - rows) *ᵥ q) checked]
        ring
  have h_u : energy cut u ≤ nominal ^ 2 * energy graph q :=
    (nominal_bound u checked).trans (mul_le_mul_of_nonneg_left
      (graph_split ▸ le_add_of_nonneg_right (graph_nonnegative z)) (sq_nonneg nominal))
  have h_z : energy cut z ≤ drift ^ 2 * energy graph q :=
    (cut_le_graph z).trans (drift_bound q feasible)
  have cross : mixed cut u z ≤ nominal * drift * energy graph q := by
    have upper_nonnegative := graph_nonnegative q
    apply le_of_sq_le_sq _ (by positivity)
    calc
      (mixed cut u z) ^ 2 ≤ energy cut u * energy cut z :=
        mixed_sq_le_of_nonnegative cut cut_symmetric cut_nonnegative u z
      _ ≤ (nominal ^ 2 * energy graph q) * (drift ^ 2 * energy graph q) :=
        mul_le_mul h_u h_z (cut_nonnegative z) (by positivity)
      _ = (nominal * drift * energy graph q) ^ 2 := by ring
  rw [← add_eq, energy_add_of_isSymm cut cut_symmetric, add_eq]
  nlinarith only [h_u, h_z, cross]

end Max.PatchKernelTransport

/-- info: 'Max.PatchKernelTransport.energy_le_on_true_kernel' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Max.PatchKernelTransport.energy_le_on_true_kernel
