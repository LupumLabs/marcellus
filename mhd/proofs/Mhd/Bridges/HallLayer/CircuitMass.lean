import Mhd.Bridges.HallLayer.Inexact
import Mhd.Hall.Layer.Chain
import Mhd.Hall.Layer.CircuitBudget

/-! The circuit mass reduction equals a single sum over physical grid sites. -/

namespace Mhd.LayerCertificate.Moments.Inexact

open Mhd.HallLayer Mhd.HallLayer.Chain Mhd.HallLayer.Cell

variable {n : ℕ} (hn : 3 ≤ n)

private theorem sum_nodes (g : Fin n → ℝ) :
    (∑ s : Fin (if n % 2 = 0 then 2 else 1), ∑ i : Fin (count n), g (node hn s.val i.val)) =
      ∑ j, g j := by
  let site (p : Fin (if n % 2 = 0 then 2 else 1) × Fin (count n)) := node hn p.1.val p.2.val
  have valid (s : ℕ) : Chain.Valid n s ↔ s < if n % 2 = 0 then 2 else 1 := by
    unfold Chain.Valid
    split <;> omega
  have bij : Function.Bijective site := by
    refine (Function.bijective_iff_existsUnique _).mpr fun j ↦ ?_
    obtain ⟨⟨s, i⟩, ⟨hs, hi, h⟩, unique⟩ := node_coverage hn j
    refine ⟨(⟨s, (valid s).mp hs⟩, ⟨i, hi⟩), h, fun p hp ↦ ?_⟩
    have eq := unique (p.1.val, p.2.val) ⟨(valid _).mpr p.1.isLt, p.2.isLt, hp⟩
    exact Prod.ext (Fin.ext (congrArg Prod.fst eq)) (Fin.ext (congrArg Prod.snd eq))
  simpa only [Fintype.sum_prod_type, site] using
    Fintype.sum_bijective site bij (fun p ↦ g (site p)) g (fun _ ↦ rfl)

/-- The physical half weight cancels the doubled cell width on either grid parity. -/
theorem circuit_mass {dx : ℝ} (hdx : 0 < dx) (f : Fin n → ℂ) :
    circuitNorm (fun s : Fin (if n % 2 = 0 then 2 else 1) ↦
      mass (2 * dx) (fun i : Fin (count n) ↦ f (node hn s.val i.val))) =
      √(dx * ∑ j : Fin n, ‖f j‖ ^ 2) := by
  simp only [circuitNorm, mass_sq (by positivity : 0 < 2 * dx), ← Finset.mul_sum]
  rw [sum_nodes hn (fun j ↦ ‖f j‖ ^ 2), mul_assoc, mul_div_cancel_left₀ _ two_ne_zero]

end Mhd.LayerCertificate.Moments.Inexact
