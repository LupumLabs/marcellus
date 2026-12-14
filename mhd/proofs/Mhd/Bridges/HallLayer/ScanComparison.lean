import Mhd.Bridges.HallLayer.ChainFlux
import Mhd.Hall.Layer.InverseTransfer
import Mathlib.Algebra.Order.Chebyshev

/-! From an arbitrary successful two-column scan to a graph evolution comparison. -/

namespace Mhd.LayerCertificate.Moments

open Aeneas Aeneas.Std Result Finset
open Mhd.Generated.HallResistance Mhd.HallLayer.Chain
open Mhd.LayerCertificate.Resistance Mhd.HallLayer.SpectralCut

variable {y : Slice Link} {start : ℕ} {ε scale : ℝ} {report : Chains} {b : Discrepancy}
  {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [FiniteDimensional ℂ E]

private theorem scan_work (run : Mhd.Generated.HallResistance.compare y = ok (.Ok report))
    (sel : selected report start b) (hn : 3 ≤ y.length) (hs : 0 < scale)
    {f u q v p : ℕ → ℝ} (hu : Response hn start scale ε Link.discrete f u q)
    (hv : Response hn start scale ε Link.reference f v p) :
    |work (count y.length) ε f v - work (count y.length) ε f u| ≤
      (count y.length * ε) * (scale * (|(b.total.val : ℝ)| + 2 * b.peak.val)) *
        (ε * ∑ i ∈ range (count y.length), f i ^ 2) := by
  have gap := inverse_pairing run sel hn hs hu hv
  rw [sum_sub_distrib, mul_assoc (scale * _), ← sq] at gap
  simp only [mul_comm (u _)] at gap
  rw [abs_sub_comm]
  have h := sq_sum_le_card_mul_sum_sq (s := range (count y.length)) (f := fun i ↦ |ε * f i|)
  simp only [card_range, sq_abs, mul_pow, ← mul_sum] at h
  exact gap.trans ((mul_le_mul_of_nonneg_left h (by positivity)).trans_eq (by ring))

/-- The discrete column supplies the reference energy. Retain the terminal drift
until the two circuit totals are proved equal. -/
theorem scan_comparison (run : Mhd.Generated.HallResistance.compare y = ok (.Ok report))
    (sel : selected report start b) (hn : 3 ≤ y.length) (hs : 0 < scale) (hε : 0 < ε)
    (d : DensityFrame (count y.length) ε E) :
    ∃ S R : E →ₗ[ℂ] E, ∃ h : Comparison S R
      ((count y.length * ε) * (scale * (|(b.total.val : ℝ)| + 2 * b.peak.val))),
      S.ker = ⊥ ∧ inverse h.reference = d.graphInverse (decode hn start scale Link.discrete) ∧
        inverse h.target = d.graphInverse (decode hn start scale Link.reference) := by
  obtain ⟨_, m⟩ := measured_of_compare run sel
  have hd (i : ℕ) (hi : i < count y.length) : 0 < decode hn start scale Link.discrete i :=
    mul_pos hs (by exact_mod_cast (m.valid i hi).1)
  have hr (i : ℕ) (hi : i < count y.length) : 0 < decode hn start scale Link.reference i :=
    mul_pos hs (by exact_mod_cast (m.valid i hi).2)
  obtain ⟨gd, kd⟩ := d.graph_positive hε hd
  obtain ⟨gr, kr⟩ := d.graph_positive hε hr
  obtain ⟨S, hS, kS, iS⟩ := generator gd kd
  obtain ⟨R, hR, kR, iR⟩ := generator gr kr
  refine ⟨S, R, Comparison.of_quadratic hS hR (kS.trans kR.symm) (by positivity) ?_, kS, iS, iR⟩
  intro z
  obtain ⟨_, du⟩ := d.projected_solution hd z Complex.reLm
  obtain ⟨_, dv⟩ := d.projected_solution hd z Complex.imLm
  obtain ⟨_, ru⟩ := d.projected_solution hr z Complex.reLm
  obtain ⟨_, rv⟩ := d.projected_solution hr z Complex.imLm
  rw [iR, iS, LinearMap.sub_apply, inner_sub_right, Complex.sub_re,
    d.graph_eq hr z ru rv, d.graph_eq hd z du dv, add_sub_add_comm, ← d.mass z]
  simp only [Complex.sq_norm, Complex.normSq_apply, ← sq, sum_add_distrib]
  rw [mul_add ε, mul_add _ (ε * _) (ε * _)]
  exact (abs_add_le ..).trans (add_le_add (scan_work run sel hn hs du ru)
    (scan_work run sel hn hs dv rv))

end Mhd.LayerCertificate.Moments
