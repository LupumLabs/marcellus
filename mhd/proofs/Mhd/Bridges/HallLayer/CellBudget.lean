import Mhd.Bridges.HallLayer.CellReadout
import Mhd.Hall.Layer.CutoffRate

/-! Combine ideal transfer, finite evolution, sampling and centered registration. -/

noncomputable section

namespace Mhd.LayerCertificate.Moments

open Mhd.HallLayer Mhd.HallLayer.Cell Mhd.HallLayer.SpectralCut
open CellFilter (HasEnergy)

/-- The graph discrepancy η is in inverse operator units. The other terms
come from the physical cell width and the lower coefficient bound c. -/
def spatial (ε c η τ : ℝ) : ℝ :=
  let δ := ε / √(2 * c)
  (6 + τ) * √δ + 2 * δ + (2 + τ + 2 * √η) * √(√η) + δ + ε / (2 * √c)

variable {N : ℕ} {ε c e η τ : ℝ}

/-- For corrected links even the strong, centered error has half-power scaling. -/
theorem corrected_spatial (hε : 0 < ε) (hc : 0 < c) (ht : 0 ≤ τ) (small : ε / √(2 * c) ≤ 1) :
    spatial ε c (ε ^ 2 / (4 * c)) τ ≤ (14 + 2 * τ) * √(ε / √(2 * c)) := by
  let δ := ε / √(2 * c)
  have hd : 0 < δ := by unfold δ; positivity
  have h₁ : δ ≤ √δ := by
    exact (Real.le_sqrt hd.le hd.le).mpr (by rw [sq]; exact mul_le_of_le_one_right hd.le small)
  have h₂ : √(ε ^ 2 / (4 * c)) ≤ δ := by
    rw [Real.sqrt_div (sq_nonneg _), Real.sqrt_sq hε.le]
    exact div_le_div_of_nonneg_left hε.le (by positivity) (Real.sqrt_le_sqrt (by linarith))
  have h₃ : ε / (2 * √c) ≤ δ := by
    apply div_le_div_of_nonneg_left hε.le (by positivity)
    rw [Real.sqrt_mul (by norm_num : (0 : ℝ) ≤ 2)]
    gcongr
    exact Real.sqrt_le_iff.mpr (by norm_num)
  have h₄ : (2 + τ + 2 * √(ε ^ 2 / (4 * c))) * √(√(ε ^ 2 / (4 * c))) ≤
      (2 + τ + 2 * 1) * √δ :=
    mul_le_mul (by gcongr; exact h₂.trans small) (Real.sqrt_le_sqrt h₂)
      (by positivity) (by positivity)
  unfold spatial
  dsimp only
  change (6 + τ) * √δ + 2 * δ + _ + δ + _ ≤ (14 + 2 * τ) * √δ
  linarith only [h₁, h₃, h₄]

namespace Readout

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
  {width : 0 < ε} {J : zeroMean N →ₗᵢ[ℂ] H} {P : H →ₗ[ℂ] zeroMean N} {K : H →L[ℂ] H}
  (a : Readout width c J P K)

/-- Transfer the numerical discrepancy without removing its constant component. -/
theorem register {x y : H} {s z w : zeroMean N} {m : ℂ} {A : ℝ}
    (he : 0 ≤ e) (hx : HasEnergy K x e) (hy : HasEnergy K y e)
    (init : values width s m = samples N ε (a.field x))
    (keep : ‖w - z‖ = ‖s - P x‖)
    (err : ‖y - J z‖ ≤ A) :
    errorSq ε (values width w m) (a.field y) (ε / 2) ≤
      (A + ε / √(2 * c) * e + ε / 2 * (e / √c)) ^ 2 := by
  have hc := a.elliptic
  obtain ⟨fx, vx⟩ := a.regular x e he hx
  obtain ⟨fy, vy⟩ := a.regular y e he hy
  have ha := (norm_nonneg _).trans err
  apply centered width fy (by positivity) (by positivity) _ vy
  apply change_data (a := values width z 0) width fy.continuous ha (by positivity)
  · rw [a.edge_eq fy.continuous]
    exact pow_le_pow_left₀ (norm_nonneg _) err 2
  rw [values_mass, keep, ← values_mass width, init, ← a.average]
  refine (fx.samples_le width).trans
    ((mul_le_mul_of_nonneg_left vx (by positivity : 0 ≤ ε ^ 2 / 2)).trans_eq ?_)
  rw [mul_pow, div_pow, div_pow, Real.sq_sqrt hc.le, Real.sq_sqrt (by positivity)]
  ring

theorem combine {x y : H} {s z w v : zeroMean N} {m : ℂ} {b : ℝ}
    (he : 0 ≤ e) (hx : HasEnergy K x e) (hy : HasEnergy K y e)
    (init : values width s m = samples N ε (a.field x)) (keep : ‖w - z‖ = ‖s - P x‖)
    (ht : 0 ≤ τ) (hη : 0 ≤ η) (hb : 0 ≤ b) (initial : b ≤ e)
    (ideal : ‖y - J v‖ ≤ ((6 + τ) * √(ε / √(2 * c)) + 2 * (ε / √(2 * c))) * e)
    (graph : ‖v - z‖ ≤ envelope η τ * b) :
    errorSq ε (values width w m) (a.field y) (ε / 2) ≤ (spatial ε c η τ * e) ^ 2 := by
  have diff := graph.trans (mul_le_mul (quarter_power hη ht) initial hb (by positivity))
  have h := norm_sub_le_norm_sub_add_norm_sub y (J v) (J z)
  rw [← map_sub, J.norm_map] at h
  refine (a.register he hx hy init keep (h.trans (add_le_add ideal diff))).trans_eq ?_
  unfold spatial
  ring

end Readout

end Mhd.LayerCertificate.Moments
