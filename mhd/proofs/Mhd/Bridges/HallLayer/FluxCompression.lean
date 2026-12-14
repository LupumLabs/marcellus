import Mhd.Bridges.HallLayer.ChainOperators
import Mhd.Bridges.HallLayer.MassFrame
import Mhd.Hall.Layer.CellPotential
import Mhd.Hall.Layer.SpectralCut

/-!
# Compression of the physical inverse onto the measured chain

The continuum input describes fluxes and potential increments on cells.
The registered hats and periodic gauge identify the face fluxes. Equality
of the real work for every complex load then identifies the operators.
-/

noncomputable section

namespace Mhd.LayerCertificate.Moments

open Aeneas Aeneas.Std Result
open Mhd.Generated.HallResistance Mhd.HallLayer.Chain
open Mhd.LayerCertificate.Resistance Mhd.HallLayer Mhd.HallLayer.DualFlux

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]

/-- Physical work of the inverse on cell loads, separated into real and imaginary parts. -/
def CellFlux (N : ℕ) {ε : ℝ} (width : 0 < ε) (ρ : ℕ → ℝ → ℝ)
    (J : zeroMean N →ₗᵢ[ℂ] H) (K : H →L[ℂ] H) : Prop :=
  ∀ z : zeroMean N, ∃ u q v p,
    CellPotential N ε ρ (fun i ↦ ((massFrame N width).density i z).re) u q ∧
    CellPotential N ε ρ (fun i ↦ ((massFrame N width).density i z).im) v p ∧
    SpectralCut.energy K.toLinearMap (J z) = fluxEnergy N ε ρ q + fluxEnergy N ε ρ p

private theorem compression_of_energy {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
    [FiniteDimensional ℂ E] {J : E →ₗᵢ[ℂ] H} {P : H →ₗ[ℂ] E} {K : H →L[ℂ] H} {A : E →ₗ[ℂ] E}
    (adjoint : ∀ z f, inner ℂ (J z) f = inner ℂ z (P f)) (hK : K.toLinearMap.IsPositive)
    (hA : A.IsSymmetric) (work : ∀ z, SpectralCut.energy K.toLinearMap (J z) = SpectralCut.energy A z)
    (z : E) : P (K (J z)) = A z := by
  let Q := P.comp (K.toLinearMap.comp J.toLinearMap)
  have hQ : Q.IsSymmetric := by
    intro u v
    change inner ℂ (P (K (J u))) v = inner ℂ u (P (K (J v)))
    rw [← inner_conj_symm, ← adjoint, inner_conj_symm, ← adjoint]
    exact hK.isSymmetric _ _
  have bound (w : E) : |(inner ℂ w ((Q - A) w)).re| ≤ 0 * ‖w‖ ^ 2 := by
    rw [LinearMap.sub_apply, inner_sub_right, Complex.sub_re]
    change |(inner ℂ w (P (K (J w)))).re - SpectralCut.energy A w| ≤ _
    rw [← adjoint, ← work w]
    simp [SpectralCut.energy]
  have hn := SpectralCut.norm_of_quadratic (hQ.sub hA) le_rfl bound z
  rw [zero_mul, norm_le_zero_iff, LinearMap.sub_apply, sub_eq_zero] at hn
  exact hn

variable {x : Slice HatMoments} {buf y : Slice Link} {start : ℕ}
  {ε scale : ℝ} {ρ : ℕ → ℝ → ℝ} {report : Chains} {b : Discrepancy}

/-- The affine inverse is the continuum inverse observed through cell averages. -/
theorem flux_compression
    (valid : ∀ j, Valid (x.val.get j)) (build : corrected_links x buf = ok (.Ok (), y))
    (run : Mhd.Generated.HallResistance.compare y = ok (.Ok report)) (sel : selected report start b)
    (reg : Registered (assembled valid build).extent start scale ε ρ)
    {J : zeroMean (count y.length) →ₗᵢ[ℂ] H} {P : H →ₗ[ℂ] zeroMean (count y.length)}
    {K : H →L[ℂ] H}
    (adjoint : ∀ z f, inner ℂ (J z) f = inner ℂ z (P f)) (hK : K.toLinearMap.IsPositive)
    (flux : CellFlux (count y.length) reg.width ρ J K) (z : zeroMean (count y.length)) :
    let hn : 3 ≤ y.length := (assembled valid build).length.symm ▸ (assembled valid build).extent
    P (K (J z)) = (massFrame (count y.length) reg.width).affineInverse
      (decode hn start scale Link.discrete) ρ z := by
  intro hn
  refine compression_of_energy (E := ↥(zeroMean (count y.length))) adjoint hK ?_ ?_ z
  · exact (DensityFrame.gram_symmetric _ _).sub (DensityFrame.gram_symmetric _ _)
  intro w
  let frame := massFrame (count y.length) reg.width
  have built := assembled valid build
  obtain ⟨_, m⟩ := measured_of_compare run sel
  have hN : 0 < count y.length := by unfold count; split <;> omega
  have hr (i : ℕ) (hi : i < count y.length) : 0 < decode hn start scale Link.discrete i :=
    mul_pos reg.unit (by exact_mod_cast (m.valid i hi).1)
  have links := fun i hi ↦ (built.decode_eq reg hn i hi).1
  obtain ⟨_, hu⟩ := frame.projected_solution hr w Complex.reLm
  obtain ⟨_, hv⟩ := frame.projected_solution hr w Complex.imLm
  obtain ⟨_, _, _, _, hq, hp, hw⟩ := flux w
  rw [hw, SpectralCut.energy, frame.affine_eq built reg hr w hu hv]
  have hint := built.length.symm ▸ reg.integrable
  have close := built.length.symm ▸ reg.close
  exact congrArg₂ (· + ·) (hq.energy_eq hN hr hint close links hu)
    (hp.energy_eq hN hr hint close links hv)

end Mhd.LayerCertificate.Moments
