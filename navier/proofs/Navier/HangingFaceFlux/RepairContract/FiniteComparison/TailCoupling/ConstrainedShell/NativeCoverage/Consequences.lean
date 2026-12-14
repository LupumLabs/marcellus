import Navier.HangingFaceFlux.RepairContract.FiniteComparison.TailCoupling.ConstrainedShell.NativeCoverage.Coverage
import Navier.HangingFaceFlux.RepairContract.FiniteComparison.TailCoupling.ConstrainedShell.NativeUnitMass.Asymptotic

/-! Full terminal constraints and finite-order equality of the two physical minimizers. -/

noncomputable section

namespace Navier.HangingFaceFlux.RepairContract.FiniteComparison.TailCoupling.ConstrainedShell.NativeCoverage

open RectangularSweep RangeCertificate MovingQuotient PhysicalTerminal PhysicalMovingQuotient

/-- The terminal spaces coincide before any free load is selected. -/
theorem terminal_constraints (n : ℕ) :
    (field (n+1)).range ⊓ (streamSpan n)ᗮ = nativeQuotient (n+1) ⊓ (evaluate n).rangeᗮ := by
  rw [range_field]
  apply le_antisymm
  · rintro v ⟨⟨ht,ho⟩,hs⟩
    have h : v ∈ (streamSpan n ⊔ (evaluate n).range)ᗮ := by
      rw [← Submodule.inf_orthogonal]
      exact ⟨hs,ho⟩
    exact ⟨⟨ht,Submodule.orthogonal_le (native_coverage n) h⟩,ho⟩
  · rintro v ⟨⟨ht,hn⟩,ho⟩
    exact ⟨⟨ht,ho⟩,Submodule.orthogonal_le (streamSpan_le_native n) hn⟩

theorem native_mass_eq (n : ℕ) : NativeUnitMass.mass n = quotientMass (n+2) := by
  rw [NativeUnitMass.mass,← unitFiber_eq_native,quotientMass_eq_norm]
  exact (minimum_isLeast n).csInf_eq

theorem native_minimum_eq (n : ℕ) : NativeUnitMass.minimum n=minimumField n := by
  have h := NativeUnitMass.distance_eq_excess (nativeUnitFiber_subset n (NativeUnitMass.minimum_spec n).1)
  rw [← NativeUnitMass.mass_eq,native_mass_eq,sub_self] at h
  exact sub_eq_zero.mp (norm_eq_zero.mp (sq_eq_zero_iff.mp h))

/-- The first registered degree has an attained minimum in both physical fibers. -/
theorem degree_two_control : unitFiber 0=nativeUnitFiber 0 ∧ minimumField 0 ∈ nativeUnitFiber 0 ∧
    NativeUnitMass.mass 0=quotientMass 2 :=
  ⟨unitFiber_eq_native 0,unitFiber_eq_native 0 ▸ minimum_mem 0,native_mass_eq 0⟩

end Navier.HangingFaceFlux.RepairContract.FiniteComparison.TailCoupling.ConstrainedShell.NativeCoverage
