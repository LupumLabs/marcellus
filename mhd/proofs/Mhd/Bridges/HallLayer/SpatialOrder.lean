import Mhd.Bridges.HallLayer.CellBudget
import Mhd.Hall.Layer.CircuitBudget

/-! A common inverse defect and total time bound suffice for all circuits. -/

namespace Mhd.LayerCertificate.Moments

open Mhd.HallLayer.Cell Finset

variable {ε c η τ : ℝ}

private theorem spatial_nonneg (hε : 0 ≤ ε) (hτ : 0 ≤ τ) : 0 ≤ spatial ε c η τ := by
  unfold spatial
  dsimp
  positivity

theorem spatial_mono {δ t : ℝ} (hτ : 0 ≤ τ) (hδ : δ ≤ η) (htτ : t ≤ τ) :
    spatial ε c δ t ≤ spatial ε c η τ := by
  unfold spatial
  dsimp only
  gcongr

/-- Use uniform upper bounds for the inverse defects and absolute times,
while keeping the actual error budgets of each circuit. -/
theorem physical_spatial_budget {ι : Type*} [Fintype ι] {N n : ℕ}
    {a : ι → Fin N → ℂ} {f : ι → ℝ → ℂ} {δ t e b o : ι → ℝ} {r : ℕ → ι → ℝ}
    (hε : 0 ≤ ε) (hτ : 0 ≤ τ) (hδ : ∀ i, δ i ≤ η) (ht : ∀ i, 0 ≤ t i ∧ t i ≤ τ)
    (he : ∀ i, 0 ≤ e i) (hb : ∀ i, 0 ≤ b i) (hr : ∀ j < n, ∀ i, 0 ≤ r j i)
    (ho : ∀ i, 0 ≤ o i)
    (bound : ∀ i, errorSq ε (a i) (f i) (ε / 2) ≤
      (spatial ε c (δ i) (t i) * e i + b i + (∑ j ∈ range n, r j i) + o i) ^ 2) :
    physicalSq ε a f ≤
      (spatial ε c η τ * circuitNorm e + circuitNorm b +
        (∑ j ∈ range n, circuitNorm (r j)) + circuitNorm o) ^ 2 := by
  apply physical_budget (spatial_nonneg hε hτ)
  intro i
  have hs : 0 ≤ spatial ε c (δ i) (t i) := spatial_nonneg hε (ht i).1
  have hsum := sum_nonneg (s := range n) fun j hj ↦ hr j (mem_range.mp hj) i
  refine (bound i).trans (pow_le_pow_left₀
    (add_nonneg (add_nonneg (add_nonneg (mul_nonneg hs (he i)) (hb i)) hsum) (ho i)) ?_ 2)
  gcongr
  · exact he i
  · exact spatial_mono hτ (hδ i) (ht i).2

end Mhd.LayerCertificate.Moments
