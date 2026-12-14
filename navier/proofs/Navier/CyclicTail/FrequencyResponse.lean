import Navier.Analysis.MetricInverse
import Navier.CyclicTail.RelaxationFive
import Mathlib.Analysis.InnerProductSpace.ProdL2

/-! Frequency response of the bounded relaxation. Two real quadratures suffice.
The imaginary shift couples them skew-symmetrically in the common metric. -/

namespace Navier.CyclicTail.Lattice.Relaxation

open scoped InnerProductSpace
open ContinuousLinearMap Navier.Analysis

set_option autoImplicit false
noncomputable section

abbrev Quadratures := WithLp 2 (Lattice × Lattice)

local notation "Op" => Lattice →L[ℝ] Lattice
local notation "PairOp" => Quadratures →L[ℝ] Quadratures

/-- Real and imaginary parts of (Hₐ + s + iω)(x + iy). -/
def frequencyOperator (a s ω : ℝ) : PairOp :=
  let x := WithLp.fstL 2 ℝ Lattice Lattice
  let y := WithLp.sndL 2 ℝ Lattice Lattice
  let H := atAmplitude a
  (WithLp.prodContinuousLinearEquiv 2 ℝ Lattice Lattice).symm.toContinuousLinearMap.comp
    ((H.comp x + s • x - ω • y).prod (H.comp y + s • y + ω • x))

theorem frequencyOperator_apply (a s ω : ℝ) (z : Quadratures) :
    frequencyOperator a s ω z =
      WithLp.toLp 2 (atAmplitude a z.fst + s • z.fst - ω • z.snd,
        atAmplitude a z.snd + s • z.snd + ω • z.fst) := rfl

private def pairMetric (M : Op) : PairOp :=
  (WithLp.prodContinuousLinearEquiv 2 ℝ Lattice Lattice).symm.toContinuousLinearMap.comp
    ((M.comp (WithLp.fstL 2 ℝ Lattice Lattice)).prod (M.comp (WithLp.sndL 2 ℝ Lattice Lattice)))

variable {M : Op} {m b ρ a s ω : ℝ}

private theorem pair_symm (h : CommonMetric M m b ρ) (z w : Quadratures) :
    ⟪pairMetric M z, w⟫_ℝ = ⟪z, pairMetric M w⟫_ℝ :=
  congrArg₂ (· + ·) (h.symm z.fst w.fst) (h.symm z.snd w.snd)

private theorem pair_scale (h : CommonMetric M m b ρ) (z : Quadratures) :
    m * ‖z‖ ^ 2 ≤ ⟪pairMetric M z, z⟫_ℝ ∧ ⟪pairMetric M z, z⟫_ℝ ≤ b * ‖z‖ ^ 2 := by
  rw [WithLp.prod_norm_sq_eq_of_L2, mul_add, mul_add]
  exact ⟨add_le_add (h.scale z.fst).1 (h.scale z.snd).1,
    add_le_add (h.scale z.fst).2 (h.scale z.snd).2⟩

/-- The common metric gives a linear rate envelope even beyond amplitude twenty. -/
def rateAt (ρ a : ℝ) : ℝ := 1 - (1 - ρ) * |a| / 20

theorem CommonMetric.envelope (h : CommonMetric M m b ρ) (a : ℝ) (x : Lattice) :
    rateAt ρ a * ⟪M x, x⟫_ℝ ≤ ⟪M x, atAmplitude a x⟫_ℝ := by
  have endpoint (u : ℝ) (hu : |u| ≤ 20) := h.dissipation u hu x
  simp only [slack, atAmplitude, add_apply, id_apply, smul_apply, inner_add_right,
    inner_sub_right, real_inner_smul_right, rateAt] at endpoint ⊢
  rcases le_total 0 a with ha | ha
  · rw [abs_of_nonneg ha]
    linarith only [mul_nonneg ha (endpoint 20 (by norm_num))]
  · rw [abs_of_nonpos ha]
    linarith only [mul_nonneg (neg_nonneg.mpr ha) (endpoint (-20) (by norm_num))]

private theorem pair_energy (h : CommonMetric M m b ρ) (a s ω : ℝ) (z : Quadratures) :
    (rateAt ρ a + s) * ⟪pairMetric M z, z⟫_ℝ ≤
      ⟪pairMetric M z, frequencyOperator a s ω z⟫_ℝ := by
  change _ * (⟪M z.fst, z.fst⟫_ℝ + ⟪M z.snd, z.snd⟫_ℝ) ≤
    ⟪M z.fst, atAmplitude a z.fst + s • z.fst - ω • z.snd⟫_ℝ +
    ⟪M z.snd, atAmplitude a z.snd + s • z.snd + ω • z.fst⟫_ℝ
  simp only [inner_sub_right, inner_add_right, real_inner_smul_right]
  rw [h.symm z.fst z.snd, real_inner_comm z.fst (M z.snd)]
  linarith only [h.envelope a z.fst, h.envelope a z.snd]

/-- A posteriori error for any proposed pair. No frequency grid is needed. -/
theorem CommonMetric.frequency_error (h : CommonMetric M m b ρ) (ω : ℝ)
    (hd : 0 < rateAt ρ a + s) (z w : Quadratures) :
    (rateAt ρ a + s) * metricCosine m b * ‖z - w‖ ≤
      ‖frequencyOperator a s ω z - frequencyOperator a s ω w‖ := by
  rw [← map_sub]
  exact metric_minimum h.positive h.ordered hd (pair_symm h) (pair_scale h)
    (pair_energy h a s ω) _

/-- Uniform in ω for fixed a and s. The cap diverges at the edge of the half-plane. -/
theorem CommonMetric.frequency_inverse (h : CommonMetric M m b ρ) (ω : ℝ)
    (hd : 0 < rateAt ρ a + s) :
    ∃ H : Quadratures ≃L[ℝ] Quadratures, H.toContinuousLinearMap = frequencyOperator a s ω ∧
      ‖H.symm.toContinuousLinearMap‖ ≤ ((rateAt ρ a + s) * metricCosine m b)⁻¹ :=
  metric_inverse h.positive h.ordered hd (pair_symm h) (pair_scale h) (pair_energy h a s ω)

/-- A perturbation can mix the two phases and need not preserve any symmetry. -/
theorem CommonMetric.frequency_robust (h : CommonMetric M m b ρ) (ω : ℝ)
    (hd : 0 < rateAt ρ a + s) (E : PairOp)
    (small : ‖E‖ < (rateAt ρ a + s) * metricCosine m b) :
    ∃ H : Quadratures ≃L[ℝ] Quadratures, H.toContinuousLinearMap = frequencyOperator a s ω + E ∧
      ‖H.symm.toContinuousLinearMap‖ ≤ ((rateAt ρ a + s) * metricCosine m b - ‖E‖)⁻¹ := by
  apply (robust_inverse_iff (frequencyOperator a s ω) (sub_pos.mpr small) (norm_nonneg E)).mpr
    _ E le_rfl
  obtain ⟨H, heq, _⟩ := h.frequency_inverse ω hd
  rw [sub_add_cancel]
  exact ⟨isUnit_iff_bijective.mpr (by rw [← heq]; exact H.bijective),
    metric_minimum h.positive h.ordered hd (pair_symm h) (pair_scale h) (pair_energy h a s ω)⟩

end
end Navier.CyclicTail.Lattice.Relaxation

/-- info: 'Navier.CyclicTail.Lattice.Relaxation.CommonMetric.envelope' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.CyclicTail.Lattice.Relaxation.CommonMetric.envelope

/-- info: 'Navier.CyclicTail.Lattice.Relaxation.CommonMetric.frequency_error' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.CyclicTail.Lattice.Relaxation.CommonMetric.frequency_error

/-- info: 'Navier.CyclicTail.Lattice.Relaxation.CommonMetric.frequency_inverse' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.CyclicTail.Lattice.Relaxation.CommonMetric.frequency_inverse

/-- info: 'Navier.CyclicTail.Lattice.Relaxation.CommonMetric.frequency_robust' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.CyclicTail.Lattice.Relaxation.CommonMetric.frequency_robust
