import Mhd.Bridges.HallLayer.MomentPairing
import Mathlib.Analysis.InnerProductSpace.Basic

/-! Complex inverse work on one measured periodic chain. -/

namespace Mhd.LayerCertificate.Moments

open Aeneas Aeneas.Std Result Finset
open Mhd.Generated.HallResistance Mhd.HallLayer.Chain
open Mhd.LayerCertificate.Resistance Mhd.HallLayer.DualFlux
open Mhd.HallLayer.Resistance (Solution)

variable {y : Slice Link} {ε : ℝ}
  {N : ℕ} {r f u v p q : ℕ → ℝ}

noncomputable def work (N : ℕ) (ε : ℝ) (f u : ℕ → ℝ) : ℝ :=
  ∑ i ∈ range N, ε * f i * u i

/-- Cross-testing removes the potential gauge. -/
theorem work_eq (hu : Solution N r (fun i ↦ ε * f i) u q)
    (hv : Solution N r (fun i ↦ ε * f i) v p) :
    work N ε f u = work N ε f v := by
  have h := Mhd.HallLayer.Resistance.inverse_bilinear_eq hu hv
  simp only [sum_sub_distrib, sub_self, zero_mul, sum_const_zero, sub_eq_zero] at h
  exact (sum_congr rfl fun i _ ↦ mul_comm _ (u i)).trans h

abbrev Response (hn : 3 ≤ y.length) (start : ℕ) (scale ε : ℝ) (read : Link → U32)
    (f u q : ℕ → ℝ) :=
  Solution (count y.length) (decode hn start scale read) (fun i ↦ ε * f i) u q

/-- Complex densities in the zero-mean mass space. -/
structure DensityFrame (N : ℕ) (ε : ℝ) (E : Type*) [NormedAddCommGroup E]
    [InnerProductSpace ℂ E] where
  density : ℕ → E →ₗ[ℂ] ℂ
  zero : ∀ z, ∑ i ∈ range N, density i z = 0
  mass : ∀ z, ε * ∑ i ∈ range N, ‖density i z‖ ^ 2 = ‖z‖ ^ 2

end Mhd.LayerCertificate.Moments
