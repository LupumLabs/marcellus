import Mhd.Bridges.HallLayer.ChainEvolution
import Mhd.Bridges.HallLayer.CellReadout
import Mhd.Bridges.HallLayer.FluxCompression
import Mhd.Hall.Layer.WeakEnergy

/-! Identify the dense cell generator in the measured model by its physical inverse. -/

namespace Mhd.LayerCertificate.Moments

open Mhd.HallLayer Mhd.HallLayer.SpectralCut Mhd.HallLayer.CellLift

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
  {N : ℕ} {ε c : ℝ} {width : 0 < ε} {J : zeroMean N →ₗᵢ[ℂ] H}
  {P : H →ₗ[ℂ] zeroMean N} {K : H →L[ℂ] H}

/-- Strict positivity on the physical mean-zero space excludes a hidden
kernel in the finite generator. -/
theorem Readout.compression (a : Readout width c J P K)
    {B : zeroMean N →ₗ[ℂ] zeroMean N} (hb : B.IsPositive)
    (observed : ∀ z, P (K (J z)) = inverse hb z) :
    Compression (E := ↥(zeroMean N)) J P K.toLinearMap B (ε / √(2 * c)) := by
  have inj : Function.Injective B := by
    refine (injective_iff_map_eq_zero B).mpr fun z hz ↦ ?_
    have zero : SpectralCut.energy K.toLinearMap (J z) = 0 := by
      change (inner ℂ (J z) (K (J z))).re = 0
      rw [a.adjoint, observed, inverse_zero hb hz, inner_zero_right, Complex.zero_re]
    have h := potential_energy a.positive (K (J z)) (J z)
    rw [zero, Real.sqrt_zero, mul_zero, norm_le_zero_iff] at h
    have sym : inner ℂ (K (K (J z))) (J z) = inner ℂ (K (J z)) (K (J z)) :=
      a.positive.isSymmetric _ _
    rw [sym, inner_self_eq_zero] at h
    exact J.injective (a.injective (h.trans (map_zero K).symm) |>.trans (map_zero J).symm)
  refine ⟨a.adjoint, a.positive, hb, fun z ↦ ?_, by positivity,
    fun f ↦ a.projection (Real.sqrt_nonneg _) (potential_energy a.positive f)⟩
  change P (K (J (B z))) = z
  rw [observed]
  exact inj (reinvert hb z)

open Aeneas Aeneas.Std Result
open Mhd.Generated.HallResistance Mhd.HallLayer.Chain Mhd.LayerCertificate.Resistance

variable {x : Slice HatMoments} {buf y : Slice Link} {start : ℕ}
  {scale a : ℝ} {ρ : ℕ → ℝ → ℝ} {report : Chains} {b : Discrepancy}

/-- One registered model feeds the corrected and measured bounds for both evolutions. -/
theorem registered_chain
    (valid : ∀ j, Valid (x.val.get j)) (build : corrected_links x buf = ok (.Ok (), y))
    (run : Mhd.Generated.HallResistance.compare y = ok (.Ok report)) (sel : selected report start b)
    (reg : Registered (assembled valid build).extent start scale ε ρ)
    (ha : 0 < a)
    (bounds : ∀ i < count y.length, ∀ s ∈ Set.Ioo (0 : ℝ) 1, a ≤ ρ i s ∧ ρ i s ≤ 1 / c)
    {J : zeroMean (count y.length) →ₗᵢ[ℂ] H} {P : H →ₗ[ℂ] zeroMean (count y.length)}
    (view : Readout reg.width c J P K) (flux : CellFlux (count y.length) reg.width ρ J K) :
    let hn : 3 ≤ y.length := (assembled valid build).length.symm ▸ (assembled valid build).extent
    ∃ model : ChainEvolution (count y.length) reg.width c (scale * b.peak.val) ρ
      (decode hn start scale Link.discrete) (decode hn start scale Link.reference),
      Compression (E := ↥(zeroMean (count y.length))) J P K.toLinearMap model.ideal (ε / √(2 * c)) := by
  intro hn
  obtain ⟨model⟩ := chain_evolution valid build run sel reg ha view.elliptic bounds
  refine ⟨model, view.compression model.cell.reference fun z ↦ ?_⟩
  rw [model.ideal_eq]
  exact flux_compression valid build run sel reg view.adjoint view.positive flux z

end Mhd.LayerCertificate.Moments
