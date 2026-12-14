import Navier.HangingFaceFlux.RepairContract.FiniteComparison.TailCoupling.GradientTailBound
import Navier.HangingFaceFlux.RepairContract.FiniteComparison.TailCoupling.GradientTailEnergy
import Navier.HangingFaceFlux.RepairContract.FiniteComparison.TailCoupling.GradientTailNative
import Navier.HangingFaceFlux.RepairContract.FiniteComparison.TailCoupling.NativeRieszTestEnergy

/-! Compose the exact hanging-interface pairing with the physical tail estimate. -/

namespace Navier.HangingFaceFlux.RepairContract.FiniteComparison.TailCoupling.GradientTailCertificate

noncomputable section

open RangeCertificate DirectionalSpectralMass GradientTailBound
open GradientTailBound.FiveCell (Inputs gradientTail leakage lower_bounds nativePart)
open RectangularSweep.RT0Weak (weakKernel)

/-- The registered native projection supplies the signed pairing and the exact power
test supplies the energy. The remaining inputs concern the conforming bulk term. -/
def inputs_of_bulk {k : ℕ} (hk : 1 ≤ k)
    (hg : Complex.I • nativePart k ∈ weakKernelᗮ) (h : PatchField)
    (hprod : centeredCutoff (nativePart k) + h ∈ weakKernel)
    (hbulk : ‖h‖ ≤ ‖nativePart k‖ * bulkRatio (k+1)) : Inputs k where
  gradient := Complex.I • nativePart k
  halfBulk := h
  gradient_mem := hg
  gradient_norm := by rw [norm_smul, Complex.norm_I, one_mul]
  product_mem := hprod
  rotation_pair := GradientTailBound.FiveCell.centered_rotation_pair _
  pairing := by
    have hp : ((k : ℝ)+1) ≠ 0 := by positivity
    have hden : 16*(4*((k:ℝ)+1)^2-1) ≠ 0 := by
      have hnonneg : 0 ≤ (k : ℝ) := Nat.cast_nonneg _
      nlinarith [sq_nonneg (k:ℝ)]
    have hpair := GradientTailNative.native_pair k
    change inner ℝ (leakage k) (Complex.I • nativePart k) = _ at hpair
    rw [hpair, (finite_formulas (p := k+1) (by omega)).1, beta]
    push_cast
    field_simp
    rfl
  energy := NativeRieszTestEnergy.native_energy_lower (by omega)
  bulk := hbulk

/-- Lower bounds for the actual probe once the gradient and bulk identities are supplied. -/
theorem lower_bounds_of_bulk {k : ℕ} (hk : 1 ≤ k)
    (hg : Complex.I • nativePart k ∈ weakKernelᗮ) (h : PatchField)
    (hprod : centeredCutoff (nativePart k) + h ∈ weakKernel)
    (hbulk : ‖h‖ ≤ ‖nativePart k‖ * bulkRatio (k+1)) :
    tailLower (k+1) ≤ gradientTail k ∧ probeLower (k+1) ≤ ‖probe k‖^2 :=
  lower_bounds hk (inputs_of_bulk hk hg h hprod hbulk)

theorem order320_of_bulk (hg : Complex.I • nativePart 320 ∈ weakKernelᗮ) (h : PatchField)
    (hprod : centeredCutoff (nativePart 320) + h ∈ weakKernel)
    (hbulk : ‖h‖ ≤ ‖nativePart 320‖ * bulkRatio 321) :
    (1/2000 : ℝ) < gradientTail 320 ∧ (1/640000 : ℝ) < gradientTail 320 / 320 :=
  GradientTailBound.FiveCell.order320 (inputs_of_bulk (by decide) hg h hprod hbulk)

open Filter Topology

theorem liminf_of_bulk (h : ℕ → PatchField)
    (data : ∀ᶠ k in atTop, Complex.I • nativePart k ∈ weakKernelᗮ ∧
      centeredCutoff (nativePart k) + h k ∈ weakKernel ∧
      ‖h k‖ ≤ ‖nativePart k‖ * bulkRatio (k+1)) :
    1/472392 ≤ liminf (fun k : ℕ => gradientTail k / (k:ℝ)) atTop ∧
    1/5832 ≤ liminf (fun k : ℕ => ‖probe k‖^2 / (k:ℝ)) atTop := by
  apply GradientTailEnergy.liminf_of_inputs
  filter_upwards [eventually_ge_atTop (1 : ℕ), data] with k hk d
  exact ⟨inputs_of_bulk hk d.1 (h k) d.2.1 d.2.2⟩

end

end Navier.HangingFaceFlux.RepairContract.FiniteComparison.TailCoupling.GradientTailCertificate
