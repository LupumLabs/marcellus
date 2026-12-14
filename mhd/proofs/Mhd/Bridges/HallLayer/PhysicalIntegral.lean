import Mhd.Bridges.HallLayer.Link
import Mathlib.Tactic.FieldSimp

/-! From tick coordinates to the physical resistance on a two-cell link. -/

namespace Mhd.LayerCertificate.Primitive

/-- Reciprocal material in physical coordinates. Each grid spacing advances
`m * c` ticks, and `scale` is the number of numerator units per physical unit. -/
noncomputable def physical (H : ℝ → ℝ) (dx scale : ℝ) (m c phase : ℕ) (x : ℝ) : ℝ :=
  H (x / dx * m * c + phase) / scale

/-- The change of variables from position to ticks turns the physical
resistance into the link length times its decoded reciprocal average. -/
theorem physical_link {H : ℝ → ℝ} {dx scale : ℝ} {m c : ℕ}
    (hdx : 0 < dx) (hs : 0 < scale) (hm : 0 < m) (hc : 0 < c) (phase j : ℕ) :
    (∫ x in (j : ℝ) * dx..((j + 2 : ℕ) : ℝ) * dx, physical H dx scale m c phase x) =
      2 * dx / scale * average H (j * m * c + phase) (2 * m * c) := by
  have hm' : (0 : ℝ) < m := Nat.cast_pos.mpr hm
  have hc' : (0 : ℝ) < c := Nat.cast_pos.mpr hc
  unfold physical average
  rw [intervalIntegral.integral_div,
    intervalIntegral.integral_comp_div (fun x : ℝ ↦ H (x * m * c + phase)) hdx.ne',
    mul_div_cancel_right₀ _ hdx.ne', mul_div_cancel_right₀ _ hdx.ne',
    intervalIntegral.integral_comp_mul_right (fun x : ℝ ↦ H (x * c + phase)) hm'.ne',
    intervalIntegral.integral_comp_mul_right (fun x : ℝ ↦ H (x + phase)) hc'.ne',
    intervalIntegral.integral_comp_add_right H]
  simp only [Nat.cast_add, Nat.cast_mul, Nat.cast_ofNat, smul_eq_mul]
  rw [add_mul, add_mul, add_right_comm _ _ (phase : ℝ)]
  field_simp

end Mhd.LayerCertificate.Primitive
