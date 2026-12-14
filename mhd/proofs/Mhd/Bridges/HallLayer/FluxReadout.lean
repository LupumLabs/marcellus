import Mhd.Bridges.HallLayer.PhysicalEvolution
import Mhd.Hall.Layer.FluxFactor
import Mhd.Hall.Layer.InverseDynamics

/-! From the adjoint primitive to sampled midpoint evolution. -/

noncomputable section

open Mhd.HallLayer Mhd.HallLayer.Cell Mhd.HallLayer.CellLift Mhd.HallLayer.Propagation
open Mhd.HallLayer.FluxFactor
open scoped InnerProduct InnerProductSpace

variable {H Y : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
  [NormedAddCommGroup Y] [InnerProductSpace ℂ Y] [CompleteSpace Y]
  {K : H →L[ℂ] H} {Q : H →L[ℂ] Y}

namespace Mhd.LayerCertificate.Moments.Readout

variable {N : ℕ} {ε c η : ℝ} {width : 0 < ε}
  {J : zeroMean N →ₗᵢ[ℂ] H} {P : H →ₗ[ℂ] zeroMean N}

/-- Only the centered primitives of fluxes need a pointwise regularity proof. -/
def ofFlux (width : 0 < ε) (hc : 0 < c) (gram : K = Q† ∘L Q) (inj : Function.Injective Q)
    (field velocity : H → ℝ → ℂ)
    (adjoint : ∀ z x, inner ℂ (J z) x = inner ℂ z (P x))
    (mass : ∀ x, (∫ s in (0 : ℝ)..N * ε, ‖field x s‖ ^ 2) = ‖x‖ ^ 2)
    (average : ∀ x, averages N ε (field x) = values width (P x) 0)
    (primitive : ∀ q : Y, let x := (Q†) q
      PeriodicH1 (N * ε) (field x) (velocity x) ∧
        (∫ s in (0 : ℝ)..N * ε, ‖velocity x s‖ ^ 2) ≤ (‖q‖ / √c) ^ 2) :
    Readout width c J P K where
  field := field
  velocity := velocity
  elliptic := hc
  positive := FluxFactor.positive gram
  injective := (injective_iff gram).mpr inj
  adjoint := adjoint
  mass := mass
  average := average
  regular x e he hx := by
    obtain ⟨q, rfl, hq⟩ := (hasEnergy_iff gram he).mp hx
    exact ⟨(primitive q).1, (primitive q).2.trans (pow_le_pow_left₀ (by positivity)
      (div_le_div_of_nonneg_right hq (Real.sqrt_nonneg _)) _)⟩

/-- A single initial flux supplies both the continuum orbit and the sampled graph bound.
The same orbit works for every registered compression and either graph column. -/
theorem midpoint_from_flux {B A : zeroMean N →ₗ[ℂ] zeroMean N}
    (a : Readout width c J P K)
    (lift : Compression (E := ↥(zeroMean N)) J P K.toLinearMap B (ε / √(2 * c)))
    (graph : SpectralCut.Comparison (E := ↥(zeroMean N)) B A η)
    (gram : K = Q† ∘L Q) (q : Y) (d : ℕ → ℝ) (μ : ℂ) :
    ∃! u, WeakSchedule K d u ∧ u 0 = (Q†) q ∧
      ∃ (w : ℕ → zeroMean N) (m : ℂ), Schedule A d w ∧
        values width (w 0) m = samples N ε (fun x ↦ a.field ((Q†) q) x + μ) ∧
        ∀ n : ℕ,
          errorSq ε (values width (w n) m) (fun x ↦ a.field (u n) x + μ) (ε / 2) ≤
            (spatial ε c η (∑ j ∈ Finset.range n, |d j|) * ‖q‖) ^ 2 := by
  obtain ⟨u, ⟨hu, init⟩, unique⟩ :=
    WeakSchedule.existsUnique a.positive.isSymmetric a.injective d ((Q†) q)
  refine ⟨u, ⟨hu, init, ?_⟩, fun v hv ↦ unique v ⟨hv.1, hv.2.1⟩⟩
  have initial := hasEnergy_adjoint gram q (le_refl ‖q‖)
  rw [← init] at initial ⊢
  exact a.midpoint_schedule lift graph hu (norm_nonneg _) initial μ

end Mhd.LayerCertificate.Moments.Readout
