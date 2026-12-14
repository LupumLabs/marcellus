import Mhd.Bridges.HallLayer.ChainFlux
import Mhd.Hall.Layer.AffineCoercivity

/-! Graph and affine inverse operators in the same zero-mean mass frame. -/

noncomputable section

namespace Mhd.LayerCertificate.Moments

open Aeneas Aeneas.Std Result Finset
open Mhd.Generated.HallResistance Mhd.HallLayer.Chain
open Mhd.LayerCertificate.Resistance Mhd.HallLayer.DualFlux

variable {x : Slice HatMoments} {y : Slice Link} {hn : 3 ≤ y.length} {start : ℕ}
  {ε scale a : ℝ} {ρ : ℕ → ℝ → ℝ}
  {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
  [FiniteDimensional ℂ E]

namespace DensityFrame

/-- The affine inverse subtracts the exact cell bubble from the corrected graph work. -/
def affineInverse {N : ℕ} (d : DensityFrame N ε E) (r : ℕ → ℝ) (ρ : ℕ → ℝ → ℝ) :
    E →ₗ[ℂ] E :=
  d.graphInverse r - gram N (fun i ↦ ε ^ 2 * gamma ε ρ i) d.density

variable (d : DensityFrame (count y.length) ε E)

theorem affine_eq (built : Assembled x y) (reg : Registered built.extent start scale ε ρ)
    (hr : ∀ i < count y.length, 0 < decode hn start scale Link.discrete i)
    (z : E) {u q v p : ℕ → ℝ}
    (hu : Response hn start scale ε Link.discrete (fun i ↦ (d.density i z).re) u q)
    (hv : Response hn start scale ε Link.discrete (fun i ↦ (d.density i z).im) v p) :
    (inner ℂ z (d.affineInverse (decode hn start scale Link.discrete) ρ z)).re =
      pairing (count y.length) ε ρ q q + pairing (count y.length) ε ρ p p := by
  rw [affineInverse, LinearMap.sub_apply, inner_sub_right, Complex.sub_re, gram_inner,
    Complex.ofReal_re, d.graph_eq hr z hu hv, sub_eq_iff_eq_add, add_comm (pairing _ _ _ _ _ + _),
    ← sub_eq_iff_eq_add, add_sub_add_comm]
  unfold work
  simp only [mul_comm _ (u _), mul_comm _ (v _)]
  rw [corrected_pairing built reg hu hu, corrected_pairing built reg hv hv, ← sum_add_distrib]
  refine sum_congr rfl fun i _ ↦ ?_
  rw [Complex.sq_norm, Complex.normSq_apply]
  ring

theorem affine_positive (built : Assembled x y) (reg : Registered built.extent start scale ε ρ)
    (hr : ∀ i < count y.length, 0 < decode hn start scale Link.discrete i)
    (ha : 0 < a) (lower : ∀ i < count y.length, ∀ s ∈ Set.Ioo (0 : ℝ) 1, a ≤ ρ i s) :
    let A := d.affineInverse (decode hn start scale Link.discrete) ρ
    A.IsPositive ∧ A.ker = ⊥ := by
  refine positive_of_strict ((gram_symmetric _ _).sub (gram_symmetric _ _)) ?_
  intro z hz
  obtain ⟨u, hu⟩ := d.projected_solution hr z Complex.reLm
  obtain ⟨v, hv⟩ := d.projected_solution hr z Complex.imLm
  rw [d.affine_eq built reg hr z hu hv]
  have hint := built.length.symm ▸ reg.integrable
  have hε := reg.width
  refine lt_of_lt_of_le ?_ (add_le_add (pairing_lower hε.le ha.le hint lower)
    (pairing_lower hε.le ha.le hint lower))
  rw [← mul_add, ← sum_add_distrib]
  apply mul_pos (by positivity)
  refine lt_of_lt_of_eq (show 0 < ε * ‖z‖ ^ 2 by positivity) ?_
  rw [← d.mass, mul_sum, mul_sum]
  refine sum_congr rfl fun i hi ↦ ?_
  rw [hu.divergence i (mem_range.mp hi), hv.divergence i (mem_range.mp hi),
    Complex.sq_norm, Complex.normSq_apply]
  change _ = (ε * (d.density i z).re) ^ 2 + (ε * (d.density i z).im) ^ 2
  ring

/-- Only the bubble term remains between the corrected and affine inverses. -/
theorem corrected_energy (built : Assembled x y) (reg : Registered built.extent start scale ε ρ)
    {c : ℝ} (hc : 0 < c)
    (bounds : ∀ i < count y.length, ∀ s ∈ Set.Ioo (0 : ℝ) 1, 0 ≤ ρ i s ∧ ρ i s ≤ 1 / c)
    (r : ℕ → ℝ) (z : E) :
    |(inner ℂ z ((d.graphInverse r - d.affineInverse r ρ) z)).re| ≤
      ε ^ 2 / (4 * c) * ‖z‖ ^ 2 := by
  have hγ (i : ℕ) (hi : i ∈ range (count y.length)) :=
    gamma_bounds reg.width.le hc (reg.integrable i (by rw [← built.length]; exact mem_range.mp hi))
      (bounds i (mem_range.mp hi))
  rw [affineInverse, sub_sub_cancel, gram_inner, Complex.ofReal_re, ← d.mass,
    ← mul_assoc, mul_sum]
  rw [abs_of_nonneg (sum_nonneg fun i hi ↦
    mul_nonneg (mul_nonneg (sq_nonneg _) (hγ i hi).1) (sq_nonneg _))]
  refine sum_le_sum fun i hi ↦ mul_le_mul_of_nonneg_right ?_ (sq_nonneg _)
  exact (mul_le_mul_of_nonneg_left (hγ i hi).2 (sq_nonneg _)).trans_eq (by ring)

end DensityFrame

end Mhd.LayerCertificate.Moments
