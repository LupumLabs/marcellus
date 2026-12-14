import Mhd.Bridges.HallLayer.MassFrame
import Mhd.Hall.Layer.Reconstruction
import Mhd.Hall.Layer.CellTransfer

/-! Physical representatives, the cell mass norm and the sampled constant mode. -/

noncomputable section

namespace Mhd.LayerCertificate.Moments

open Mhd.HallLayer Mhd.HallLayer.Cell Finset
open CellFilter (HasEnergy)

variable {N : ℕ} {ε c e : ℝ} {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
  {width : 0 < ε} {J : zeroMean N →ₗᵢ[ℂ] H} {P : H →ₗ[ℂ] zeroMean N} {K : H →L[ℂ] H}

/-- The scalar m holds the actual sampled mean. -/
def values (width : 0 < ε) (z : zeroMean N) (m : ℂ) (i : Fin N) : ℂ :=
  (massFrame N width).density i.val z + m

theorem split_samples (width : 0 < ε) (a : Fin N → ℂ) :
    ∃ (z : zeroMean N) (m : ℂ), values width z m = a := by
  let m := (∑ i, a i) / N
  have h : ∑ i, (a i - m) = 0 := by
    rw [sum_sub_distrib, sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul]
    by_cases hn : N = 0
    · subst N; simp
    rw [show (N : ℂ) * m = ∑ i, a i from mul_div_cancel₀ _ (by exact_mod_cast hn), sub_self]
  obtain ⟨z, hz⟩ := massFrame_surjective width _ h
  exact ⟨z, m, funext fun i ↦ by rw [values, hz, sub_add_cancel]⟩

theorem values_mass (width : 0 < ε) (z y : zeroMean N) (m : ℂ) :
    ε * ∑ i, ‖values width z m i - values width y 0 i‖ ^ 2 =
      ‖z - y‖ ^ 2 + ε * N * ‖m‖ ^ 2 := by
  let d := massFrame N width
  have zero := d.zero (z - y)
  have mass := d.mass (z - y)
  rw [← Fin.sum_univ_eq_sum_range] at zero mass
  have h (i : Fin N) : values width z m i - values width y 0 i = d.density i.val (z - y) + m := by
    rw [values, values, add_zero, add_sub_right_comm, map_sub]
  simp only [h, norm_add_sq (𝕜 := ℂ), sum_add_distrib, ← mul_sum, RCLike.re_to_complex, ← Complex.re_sum,
    ← sum_inner, zero, inner_zero_left, Complex.zero_re, mul_zero, add_zero, sum_const,
    card_univ, Fintype.card_fin, nsmul_eq_mul]
  rw [mul_add, mass, mul_assoc]

/-- The continuum realization fixes representatives of finite-energy states.
Only the derivative estimate uses the ellipticity constant. -/
structure Readout (width : 0 < ε) (c : ℝ) (J : zeroMean N →ₗᵢ[ℂ] H)
    (P : H →ₗ[ℂ] zeroMean N) (K : H →L[ℂ] H) where
  field : H → ℝ → ℂ
  velocity : H → ℝ → ℂ
  elliptic : 0 < c
  positive : K.toLinearMap.IsPositive
  injective : Function.Injective K
  adjoint : ∀ z x, inner ℂ (J z) x = inner ℂ z (P x)
  mass : ∀ x, (∫ s in (0 : ℝ)..N * ε, ‖field x s‖ ^ 2) = ‖x‖ ^ 2
  average : ∀ x, averages N ε (field x) = values width (P x) 0
  regular : ∀ x e, 0 ≤ e → HasEnergy K x e →
    PeriodicH1 (N * ε) (field x) (velocity x) ∧
      (∫ s in (0 : ℝ)..N * ε, ‖velocity x s‖ ^ 2) ≤ (e / √c) ^ 2

namespace Readout

variable (a : Readout width c J P K)

/-- Exact isometry of the edge reconstruction error, including unresolved energy. -/
theorem edge_eq {x : H} (hf : Continuous (a.field x)) (z : zeroMean N) :
    errorSq ε (values width z 0) (a.field x) 0 = ‖x - J z‖ ^ 2 := by
  have proj := projection_error (N := N) width hf
  rw [a.mass, a.average] at proj
  have mass := values_mass width (P x) 0 0
  simp only [values, map_zero, add_zero, sub_zero, norm_zero, zero_pow (by decide : 2 ≠ 0),
    mul_zero] at mass
  simp only [values, add_zero] at proj
  rw [mass] at proj
  rw [edge_error width hf, a.average, values_mass, norm_zero, zero_pow (by decide : 2 ≠ 0),
    mul_zero, add_zero, norm_sub_sq (𝕜 := ℂ), norm_sub_sq (𝕜 := ℂ),
    J.norm_map, inner_re_symm (𝕜 := ℂ) x, a.adjoint]
  linarith only [proj]

include a in
/-- Cauchy-Schwarz on each cell gives a usable Poincaré constant without
any smoothness of the material. -/
theorem projection {x : H} (he : 0 ≤ e) (hx : HasEnergy K x e) :
    ‖x - J (P x)‖ ≤ ε / √(2 * c) * e := by
  have hc := a.elliptic
  obtain ⟨hf, hv⟩ := a.regular x e he hx
  apply (sq_le_sq₀ (norm_nonneg _) (by positivity)).mp
  rw [← a.edge_eq hf.continuous, ← a.average]
  simp only [errorSq, sub_zero]
  refine (hf.projection_le width).trans
    ((mul_le_mul_of_nonneg_left hv (by positivity : 0 ≤ ε ^ 2 / 2)).trans_eq ?_)
  rw [mul_pow, div_pow, div_pow, Real.sq_sqrt hc.le, Real.sq_sqrt (by positivity)]
  ring

end Readout

end Mhd.LayerCertificate.Moments
